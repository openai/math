module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rough
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportTail
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsMicro
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.TransportRicSeed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPathDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs

/-!
# Linking the Riccati models to wave generators

Action of the Riccati models on wave state pairs. Exact entrywise
left-symbol calculations. For para, build a smooth representative
acting exactly as the para operator. In smooth raw mode the left symbol
already acts as desired.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Model

set_option autoImplicit false

open scoped Accelerate FastAdditive FastMat

@[expose] public section
noncomputable section

open Torus Ray PDO HF
open scoped Matrix.Norms.Elementwise

/-! ## The representation relation -/

/-- A left symbol and an operator represented by a common smooth-in-the-Calculus
left symbol. In smooth exact mode (`exactly`), the representative is unchanged. -/
def Row (r : ℕ) (exactly : Prop) (m : ℝ) (a : ℋ (Symb 3)) (f : ℋ (D 3 → D 3)) : Prop :=
  ∃ b : ℋ (Symb 3), bridge.Rep r m 1 a b ∧ (exactly → ∀ [Cur], b = a) ∧
    ∀ s : ℝ, Ev (∀ u, (tor 3).Has s u → op 0 b u = f u)

namespace Row
variable {r : ℕ} {ex : Prop} {m n : ℝ}
  {a a' : ℋ (Symb 3)} {f f' : ℋ (D 3 → D 3)}

theorem freq {h : ℋ (X 3 → ℂ)} (hh : bridge.raw.S m 1 (fun z => h z.2)) :
    Row r ex m (fun z => h z.2) (fun u k => h (lat k) * u k) :=
  ⟨_, .refl hh, fun _ => rfl, fun _ => Ev.all fun _ _ => op_freq _ _ _⟩

theorem zero : Row r ex m (fun _ => 0) (fun _ => 0) := by
  simpa only [zero_mul] using!
    (freq (r := r) (ex := ex) (m := m) (h := fun _ => 0) .zero)

theorem order (h : Row r ex m a f) (hle : m ≤ n) : Row r ex n a f := by
  obtain ⟨_, hb, he⟩ := h
  exact ⟨_, hb.order hle, he⟩

private theorem floor {s : ℝ} {u : ℋ (D 3)} (h : Ev ((tor 3).Has s u)) :
    Ev ((torR 3 (bridge (d := 3)).R).Has s u) := by
  change Ev ((torR 3 1).Has s u)
  rw [torR_one]
  exact h

theorem add (h : Row r ex m a f) (h' : Row r ex m a' f') :
    Row r ex m (fun z => a z + a' z) (fun u => f u + f' u) := by
  obtain ⟨_, b, e, o⟩ := h
  obtain ⟨_, b', e', o'⟩ := h'
  refine ⟨_, b.add b', fun x _ => by rw [e x, e' x]; rfl, fun s => ?_⟩
  refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
  evt [b.smooth.op_add_left b'.smooth 0 (floor hu), o s, o' s, hu] with he h h' hu
  rw [he, h _ hu, h' _ hu]

theorem sum {ι : Type} (z : Finset ι)
    {a : ℋ (ι → Symb 3)} {f : ℋ (ι → D 3 → D 3)}
    (h : ∀ i ∈ z, Row r ex m (a i) (f i)) :
    Row r ex m (fun x => ∑ i ∈ z, a i x) (fun u => ∑ i ∈ z, f i u) := by
  rw [← sum_fn₂, ← sum_fn₂]
  exact sum_induction₂ _ Row.add zero h

def xi (i : Fin 3) (ξ : X 3) : ℂ := Complex.I * ξ i

theorem spatial (h : Row r ex m a f) (i) :
    Row r ex (m+1) (fun z => a z * xi i z.2) (fun u => f (dp i u)) := by
  obtain ⟨b, h, e, o⟩ := h
  let g : Symb 3 := fun z => xi i z.2
  have hg : bridge.Rep r 1 1 g g := .refl
    ((bridge.raw.s_coord i).map (Complex.I • Complex.ofRealCLM))
  have hb := h.mul hg
  simp only [mul_one] at hb
  refine ⟨_, hb, fun x _ => by rw [e x]; rfl, fun s => ?_⟩
  refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
  evt [h.smooth.comp_freq, h.smooth.op_comp hg.smooth 0 (floor hu), o (s-1), hu] with hc ho he hu
  have hm : comp 0 b g = b * g := hc _
  have hd : op 0 g u = dp i u := by
    rw [show g = (fun z => xi i z.2) from rfl, op_freq]
    funext k
    simp [xi, dp, lat]
  rw [hm, hd] at ho
  exact ho.trans (he _ (hu.dp _))

theorem double (h : Row r ex m a f) :
    Row r ex m (fun z => 2 * a z) (fun u => (2:ℂ) • f u) := by
  simpa only [two_mul, two_smul] using h.add h

theorem diag (h : Row r ex n a f) (P : Prop) [Decidable P] :
    Row r ex n (fun z => if P then a z else 0) (fun u => if P then f u else 0) := by
  by_cases hp : P
  · simpa only [ite_eq_left hp] using h
  · simp only [ite_eq_right hp]; exact zero

end Row

variable {ι : Type}

/-! ## Inputs -/

/-- Input for the exact model generator identity: an entrywise left-symbol
action with sharp representatives. -/
def Input (r : ℕ) (ex : Prop) (L : ℋ (LinearEq ι)) (m : ℋ Mode) (t : ℋ ℝ) : Prop :=
  ∀ F : Coeff ι →L[ℝ] ℝ,
    Row r ex 0 (fun z => F (slice L t z.1)) (m.mul (fcr fun x => F (slice L t x)))

variable {r : ℕ} {ex : Prop} {L : ℋ (LinearEq ι)} {t : ℋ ℝ} {m : ℋ Mode}

section
variable [Fintype ι]

theorem input_raw {L : LinearEq ι} (h : L.Backdrop ⊤ Set.univ) (t : ℝ) :
    Input r True L .raw t := by
  intro F
  have hs := s_space bridge.raw ((h.per t trivial).comp fun y => (F y : ℂ)) (by
    intro x _
    have h : CAt ⊤ L (X.cons t x) := h.reg _ trivial
    exact (Complex.ofRealCLM.comp F).contDiff.contDiffAt.comp x
      (ContDiffAt.comp x h (show CAt ⊤ (fun y => X.cons t y) x by clear h; unfold CAt; fun_prop)))
  exact ⟨_, .refl hs, fun _ => rfl, fun _ => Ev.all fun _ _ => op_space 0 (fun x => F (slice L t x)) _⟩

theorem input_para (c : ℋ (ConeCover 3)) (b : ℋ ℕ)
    (hc : ∀ n, ordinary.Dom (c.cost n) 1) (hb : ordinary.Dom ((2:ℝ)^b) 1)
    (hp : Ev (Per (slice L t)))
    (hs : ∀ x : ℋ (X 3), ordinary.Sym r (slice L t) x (fun _ => 1) 1) :
    Input r False L (.para c b) t := by
  intro F
  let f : ℋ (X 3 → ℂ) := fun x => F (slice L t x)
  have h := rep_paraSym bridge .refl (fun _ => le_rfl)
    (show (0.1:ℝ) ≤ 0.8 by norm_num) c hc b hb r f 1
    (hp.mono fun h => h.comp fun y => (F y : ℂ))
    (fun x => ((hs x).clm F).clm Complex.ofRealCLM)
  exact ⟨_, h, False.elim, fun _ => Ev.all fun _ hu =>
    op_paraSym _ _ (slow_fc _) hu.slow⟩

end

/-! ## Assembly

`mAction`, `nAction` write out the actual acceleration operator (with mass correction)
entrywise, on displacement and velocity respectively. In parallel, `entry_m`, `entry_n`
describe the desired left symbols. Putting these together in the representation
relation: `Input.n`, `Input.ml`, `represent`.
-/

section
open ContinuousLinearMap

private def c (i j : Fin 3) : Coeff ι →L[ℝ] ℝ := proj j ∘L proj i ∘L fst .. ∘L fst ..

private def d (i : Fin 3) : Coeff ι →L[ℝ] ℝ := proj i ∘L snd .. ∘L fst ..

private def lo (k : Option (Fin 4)) (i j : ι) : Coeff ι →L[ℝ] ℝ :=
  proj j ∘L proj i ∘L proj k ∘L snd ..

end

def massOp (R : ℝ) (u : D 3) : D 3 := fun k => mass R (lat k) • u k

private theorem row_mass {R : ℝ} (hR : 0 < R) (k : ℝ) :
    Row r ex k (fun z => -(mass R z.2 : ℂ)) (fun u => -massOp R u) := by
  rw [show (fun u => -massOp R u) = (fun u k => -(mass R (lat k) : ℂ) * u k)
    from by funext u k; simp [massOp]]
  exact Row.freq (h := fun ξ => -(mass R ξ : ℂ)) (((mass_fixed hR sharp k).map Complex.ofRealCLM).neg)

private abbrev mult (L : LinearEq ι) (m : Mode) (t : ℝ) (F : Coeff ι →L[ℝ] ℝ) :=
  m.mul (fcr fun x => F (slice L t x))

variable [DecidableEq ι]

private def mAction (R : ℝ) (L : LinearEq ι) (m : Mode) (t : ℝ) (i j : ι) (u : D 3) :=
  (if i = j then
    (∑ k, ∑ l, mult L m t (c k l) (dp k (dp l u))) + -massOp R u else 0) +
    (∑ k, mult L m t (lo (some k.succ) i j) (dp k u)) + mult L m t (lo none i j) u

private def nAction (L : LinearEq ι) (m : Mode) (t : ℝ) (i j : ι) (u : D 3) :=
  (if i = j then (2 : ℂ) • (∑ k, mult L m t (d k) (dp k u)) else 0) +
    mult L m t (lo (some 0) i j) u

open Row (xi)
private abbrev coeff (F : Coeff ι →L[ℝ] ℝ) (q : Coeff ι) : ℂ := F q

section
variable (R : ℝ) (l : LinearEq ι) (s : ℝ) (i j : ι) (z : Phase 3)

private theorem entry_m :
    entry (mLeft R l s) i j z = let q := slice l s z.1
      (if i = j then
        (∑ k, ∑ u, coeff (c k u) q * xi k z.2 * xi u z.2) + -(mass R z.2 : ℂ) else 0) +
      (∑ k : Fin 3, coeff (lo (some k.succ) i j) q * xi k z.2) + coeff (lo none i j) q := by
  have h (q : Coeff ι) (k u : Fin 3) :
      coeff (c k u) q * xi k z.2 * xi u z.2 =
        -((q.p.c k u : ℂ) * z.2 k * z.2 u) := by
    unfold xi
    change (q.p.c k u : ℂ) * _ * _ = _
    rw [mul_assoc, mul_mul_mul_comm, Complex.I_mul_I]
    ring
  simp only [entry, mLeft, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.one_apply, mul_ite, mul_zero, Complex.real_smul, smul_eq_mul, mul_one,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul,
    h, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [mul_comm (Complex.I * _)]
  rfl

private theorem entry_n :
    entry (nLeft l s) i j z = let q := slice l s z.1
      (if i = j then 2 * (∑ k, coeff (d k) q * xi k z.2) else 0) +
      coeff (lo (some 0) i j) q := by
  simp only [entry, nLeft, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    mul_ite, mul_zero, smul_eq_mul, mul_one, shiftDot, dotProduct,
    Complex.ofReal_sum, Complex.ofReal_mul]
  rw [mul_assoc, Finset.mul_sum]
  simp_rw [mul_left_comm Complex.I]
  rfl

end

private theorem Input.n (h : Input r ex L m t) (i j) :
    Row r ex 1 (entry (nLeft L t) i j) (nAction L m t i j) := by
  change Row r ex 1 (fun z => entry (nLeft L t) i j z) (fun u => nAction L m t i j u)
  simp only [entry_n, nAction]
  refine Row.add (.diag (.double (.sum _ fun k _ => ?_)) _) ?_
  · simpa only [zero_add] using! (h (d k)).spatial k
  · exact (h (lo _ i j)).order zero_le_one

private theorem Input.ml (h : Input r ex L m t) {R : ℝ} (hR : 0 < R) (i j) :
    Row r ex 2 (entry (mLeft R L t) i j) (mAction R L m t i j) := by
  change Row r ex 2 (fun z => entry (mLeft R L t) i j z) (fun u => mAction R L m t i j u)
  simp only [entry_m, mAction]
  refine Row.add (.add (.diag (.add ?_ (row_mass hR 2)) _) ?_) ?_
  · exact Row.sum _ fun k _ => .sum _ fun u _ =>
      (((h (c k u)).spatial k).spatial u).order (by norm_num)
  · exact Row.sum _ fun k _ => ((h (lo _ i j)).spatial k).order (by norm_num)
  · exact (h (lo _ i j)).order (by norm_num)

variable [Fintype ι]

private theorem eq (R : ℝ) (l : LinearEq ι) (m : Mode) (t) (u : State ι) (i) :
    (l.gen m t u).2 i =
      (∑ j, mAction R l m t i j (u.1 j)) + (∑ j, nAction l m t i j (u.2 j)) + massOp R (u.1 i) := by
  simp only [LinearEq.gen, Mode.acc, Fintype.sum_option, mAction, nAction, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Fin.sum_univ_succ (n := 3)]
  simp only [State.jet, Fin.cases_zero, Fin.cases_succ]
  conv_lhs => rhs; rhs; rhs; rw [Finset.sum_comm]
  have commute (C D V B J M : Torus.D 3) : C+D+(V+(B+J)) = C + -M + J + V + (D+B) + M := by abel
  exact commute ..

omit [DecidableEq ι] in
private theorem matrix {k : ℝ} {a : ℋ (SymbM ι)} {f : ℋ (ι → ι → D 3 → D 3)}
    (h : ∀ i j : ι, Row r ex k (entry a i j) (f i j)) :
    ∃ b : ℋ (SymbM ι), bridge.Rep r k 1 a b ∧ (ex → ∀ [Cur], b = a) ∧
      ∀ s : ℝ, Ev (∀ u, (∀ i : ι, (tor 3).Has s (u i)) →
        ∀ i, opM (1/2) (rebaseM (-(1/2)) b) u i = ∑ j, f i j (u j)) := by
  choose c hc he ho using h
  let b : ℋ (SymbM ι) := fun z => Matrix.of fun i j => c i j z
  have hb : bridge.Rep r k 1 a b := .of_entry (fun i j => hc i j)
  refine ⟨_, hb, fun x _ => ?_, fun s => ?_⟩
  · ext z i j
    exact congrFun (he i j x) z
  · have out : Ev (∀ i j u, (tor 3).Has s u → op 0 (entry b i j) u = f i j u) :=
      Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr fun j => ho i j s
    have hreb := hb.smooth.opM_rebaseM 0 (1/2)
    simp only [zero_sub] at hreb
    evt [out, hreb]
    intro u hu i
    rw [hreb]
    exact Finset.sum_congr rfl fun j _ => out i j _ (hu _)

/-- Left symbols whose operators give the acceleration (with mass modification);
here we rebase them to Weyl. -/
theorem represent {R : ℝ} (hR : 0 < R) (h : Input r ex L m t) :
    ∃ a : ℋ (SymbM ι), ∃ b : ℋ (SymbM ι),
      bridge.Rep r 2 1 (mLeft R L t) a ∧ bridge.Rep r 1 1 (nLeft L t) b ∧
      (ex → ∀ [Cur], a = mLeft R L t ∧ b = nLeft L t) ∧
      ∀ s : ℝ, Ev (∀ u, (Y ι).Has s u →
        (L.gen m t u).2 =
          opM (1/2) (rebaseM (-(1/2)) a) u.1 + opM (1/2) (rebaseM (-(1/2)) b) u.2 +
          (fun i => massOp R (u.1 i))) := by
  obtain ⟨_, ha, ea, oa⟩ := matrix (h.ml hR)
  obtain ⟨_, hb, eb, ob⟩ := matrix h.n
  refine ⟨_, _, ha, hb, fun x => ⟨ea x, eb x⟩, fun s => ?_⟩
  evt [oa s, ob (s-1)] with a b
  intro u hu
  funext i
  simp only [Pi.add_apply, a _ hu.y1, b _ hu.y2]
  exact eq ..

/-- Smooth raw waves: exact representation, allowing arbitrary (standard) mass radius. -/
theorem exact_raw {L : LinearEq ι} (hL : L.Backdrop ⊤ Set.univ) {R : ℝ} (hR : 0 < R)
    (t : ℝ) {u : State ι} {s : ℝ} (hu : (Y ι).Has s u) :
    (L.gen .raw t u).2 =
      opM (1/2) (mSmooth R L t) u.1 + opM (1/2) (nSmooth L t) u.2 +
      (fun i => massOp R (u.1 i)) := by
  obtain ⟨_, _, _, _, he, ho⟩ := represent hR (input_raw (r := 0) hL t)
  obtain ⟨_, e⟩ := (ho s).exists
  rw [e _ hu, (he trivial).1, (he trivial).2]; rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Model
