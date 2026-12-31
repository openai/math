module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Joint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportRicCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.TransportRicRaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Model -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportRicFormula
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportSignDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPathDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs

/-!
# Semiclassical all-orders Riccati symbols

Used in the tile codec. `graphs`: sign coefficients `A` and a two-sided inverse to
`A₊−A₋`, residuals smoothing to all fixed orders.

Internal `bud` uses tighter costs (`d = k^.00001`) in the same calculus,
so up to a hundred factors still fit in `cost`. Its `Ok` judgments give
all-depth strong bounds; `cash` spends these factors at the public cost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive Wave.FastMat

@[expose] public section
noncomputable section

section
namespace PDO.Plan

open Torus

abbrev finePhase {d : ℕ} (c ρ : ℝ) : Letter d → ℝ :=
  Sum.elim (fun _ => c) (fun _ => c / ρ)

-- begin internal

private theorem fine_prod {n : ℕ} (D r : ℝ) (w : List (Letter n)) :
    (w.map (finePhase D r)).prod = D ^ w.length / r ^ vcount w := by
  unfold vcount
  induction w with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ']
    cases i with
    | inl => rw [List.countP_cons_of_neg (by simp)]; exact mul_div_assoc .. |>.symm
    | inr => rw [List.countP_cons_of_pos rfl, pow_succ']; exact div_mul_div_comm ..

-- end internal

/-- Joint-symbol criterion for fully strong time-dependent symbols. -/
theorem tStrong_of_sym {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Plan d} {T : Clock} {m : ℝ} {D s : ℋ ℝ} {a : ℋ (ℝ → Symb d E)}
    (hper : Ev (∀ t ∈ T.dom, ∀ ξ, Per fun x => a t (x, ξ)))
    (hcost : ∀ (ξ : ℋ (X d)) (i : Letter d),
      P.g.Dom (finePhase D (P.L ξ) i) (P.cap ξ i))
    (hsym : ∀ t : ℋ ℝ, Ev (t ∈ T.dom) → ∀ z : ℋ (X d × X d),
      P.g.Sym ⊤ (Function.uncurry a) (t, z)
        (Sum.elim (fun _ => T.scale * P.L z.2 ^ T.cost) (finePhase D (P.L z.2)))
        (s * P.L z.2 ^ m)) :
    P.TStrong T D ⊤ ⊤ m s a := /-impl-/ by
  have h : P.TS T ⊤ m s a := by
    refine Plan.TS.of_sym hper fun t ht z => (hsym t ht z).cost ?_
    rintro (_ | i)
    · exact .refl
    · exact hcost _ _
  refine ⟨h, fun j _ t ht w _ => ?_⟩
  refine ⟨(((h.dts j (q' := 0) le_top).eval t ht).pds w).per, fun z => ?_⟩
  refine (((sym_dts (hsym t ht z) j (k := ⊤) le_top).pds w le_top).cost (hcost _)).mono ?_
  simp only [fine_prod]
  refine .of_le ?_
  evt [P.L_pos z.2] with hl
  rw [Real.rpow_sub hl, Real.rpow_add hl, mul_comm (j:ℝ), Real.rpow_mul_natCast hl.le,
    Real.rpow_natCast]
  rw [Real.norm_eq_abs, mul_pow]
  exact le_of_eq (congrArg abs (by ring))

end PDO.Plan
end

namespace Wave

namespace Semi
open scoped Dominance

open Ric PDO Ray Torus
open scoped Matrix.Norms.Elementwise

variable (K : Scale) {ι : Type} [Fintype ι]

/-! ## Quiet coefficients -/

def δ : ℝ := 1 / 10^7

/-- Smooth, slowly varying wave coefficients. -/
structure Quiet (L : ℋ (LinearEq ι)) : Prop where
  reg : Ev (L.Backdrop ⊤ Set.univ)
  derivatives (w : List (Fin 4)) (x : ℋ (X 4)) : K.Bd (δ * (w.length + 1 : ℝ)) (pds w L x)
  gap (x : ℋ (X 4)) (ξ : ℋ (X 3)) :
    K.g.Dom (‖ξ‖^2) (K.val ^ δ * (L.prin x).quad ξ)

def R [Cur] : ℝ := K.val ^ (10000000 : ℝ)
def cost [Cur] : ℝ := K.val ^ (0.001 : ℝ)
def rates : Rates 3 := .iso 0.99 0.01 (by norm_num) (by norm_num) (by norm_num)
def plan : Plan 3 where
  toRates := rates
  g := K.g
  R := R K
  one_le_R := Ev.all (Real.one_le_rpow K.one_lt.le (by norm_num))

def clock : Clock where
  dom := Set.univ
  isOpen := Ev.all isOpen_univ
  scale := cost K

abbrev Strong {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℝ) (s : ℋ ℝ)
    (a : ℋ (ℝ → Symb 3 E)) : Prop :=
  (plan K).TStrong (clock K) (cost K) ⊤ ⊤ m s a

variable {K} {L : ℋ (LinearEq ι)} (h : Quiet K L)
include h

/-- Costs for joint derivatives; take ρ the frequency size
(with or without the floor). -/
def fineCap (c ρ : ℝ) : Unit ⊕ Letter 3 → ℝ :=
  Sum.elim (fun _ => c) (Sum.elim (fun _ => c) (fun _ => c / ρ))

-- begin internal

private abbrev b (K : Scale) [Cur] := K.val ^ δ
private abbrev d (K : Scale) [Cur] := K.val ^ (0.00001 : ℝ)

omit h in
private theorem d_cost (K : Scale) : K.g.Dom (d K) (cost K) := by
  unfold d cost
  dominance only

private theorem Quiet.anyRadius {r : ℋ ℝ} (hr : Ev (0 < r)) :
    Calm K.g ⊤ (b K) (d K) r L Set.univ := by
  refine ⟨hr, Ev.all isOpen_univ,
    h.reg.mono (fun h => ⟨fun x hx => (h.reg x hx).lower le_top, h.per, h.good⟩),
    Ev.all (Real.one_le_rpow K.one_lt.le (by norm_num [δ])),
    by unfold b d δ; dominance only,
    fun x _ => ⟨?_, ?_⟩, fun x _ => h.gap x⟩
  · intro n _
    exact h.reg.mono fun he => (he.reg _ trivial).lower le_top
  · intro w _ _
    have e := h.derivatives w x
    simp only [List.map_const', List.prod_replicate, b]
    dominance +defeq only [e]

private theorem Quiet.calm :
    Calm K.g ⊤ (b K) (d K) (R K) L Set.univ :=
  h.anyRadius ((plan K).one_le_R.mono fun h => one_pos.trans_le h)

-- Use radius smaller than frequency, so we also get homogeneous symbol estimates.

private theorem Quiet.homog [DecidableEq ι] (e : Bool) (t : ℋ ℝ) (z : ℋ (Phase 3))
    (hz : Ev (z.2 ≠ 0)) :
    K.g.Sym ⊤ (Function.uncurry (Wave.ham L.prin e)) (t, z)
      (fineCap (cost K) (freq z)) (cost K * freq z) ∧
    K.g.Sym ⊤ (Function.uncurry (bmat L e)) (t, z)
      (fineCap (cost K) (freq z)) (cost K) := by
  let r : ℋ ℝ := freq z / 4
  have hpos : Ev (0 < freq z) := hz.mono fun h => freq_pos.mpr h
  have hr : Ev (0 < r) := hpos.mono fun h => div_pos h (by norm_num)
  have lo : Ev (freq z ≤ brR r z.2) := Ev.all (len_le_brR ..)
  have hi : K.g.Dom (brR r z.2) (freq z) := dom_br (by unfold r; dominance only) .refl
  have hd := d_cost K
  have cheaper := joint_cost' (n := 3) (r := brR r z.2) (s := freq z) hd
    (by dominance only [lo, hd, hpos])
  have high : Ev (∀ᶠ y : ℝ × Phase 3 in nhds (t, z), 2 * r < freq y.2) := by
    evt [hpos] with hp
    have hc : Continuous (fun y : ℝ × Phase 3 => freq y.2) :=
      continuous_len.comp (continuous_snd.comp continuous_snd)
    exact hc.continuousAt.eventually (lt_mem_nhds (by dsimp [r]; linarith only [hp]))
  have c := h.anyRadius hr
  have ht : Ev (t ∈ Set.univ) := Ev.all trivial
  constructor
  · refine (((c.p_sym ht z e).cost cheaper).mono (hd.mul hi)).congr ?_
    evt [hr, high] with hp hz
    exact hz.mono fun _ hy => (p_high hp hy).symm
  · refine (((c.B_sym ht z e le_top).cost cheaper).mono ?_).congr ?_
    · unfold d cost; dominance only
    evt [hr, high, c.backdrop1] with hp hz hl
    exact hz.mono fun _ hy => (B_high (hl.reg _ trivial).fst (hl.good _ trivial) hp hy).symm

-- end internal

theorem Quiet.ham_sym (e : Bool) (t : ℋ ℝ) (z : ℋ (Phase 3)) (hz : Ev (z.2 ≠ 0)) :
    K.g.Sym ⊤ (Function.uncurry (Wave.ham L.prin e)) (t, z)
      (fineCap (cost K) (freq z)) (cost K * freq z) := /-impl-/ by
  classical
  exact (h.homog e t z hz).1

theorem Quiet.gap_sym (t : ℋ ℝ) (z : ℋ (Phase 3)) :
    K.g.Sym ⊤ (Function.uncurry (Ric.gap (R K) L)) (t, z)
      (fineCap (cost K) ((plan K).L z.2))
      (cost K * (plan K).L z.2) := /-impl-/ by
  have hd := d_cost K
  exact ((h.calm.gaps (t := t) (.all trivial) z).1.cost (Ric.joint_cost hd)).mono
    (hd.mul .refl)

theorem Quiet.bmat_sym [DecidableEq ι] (e : Bool) (t : ℋ ℝ) (z : ℋ (Phase 3)) (hz : Ev (z.2 ≠ 0)) :
    K.g.Sym ⊤ (Function.uncurry (bmat L e)) (t, z)
      (fineCap (cost K) (freq z)) (cost K) := /-impl-/ by
  exact (h.homog e t z hz).2

/-! ## The raw seed at the semiclassical budget -/

-- begin internal

section
omit h

private def bud (K : Scale) : Budget where
  plan := plan K
  time := { clock K with scale := d K }
  cost := rfl
  one := Ev.all (Real.one_le_rpow K.one_lt.le (by norm_num))
  trade := by
    evt []
    change d K ^ 256 ≤ R K ^ (1/2 : ℝ)
    have k := (zero_lt_one.trans K.one_lt).le
    unfold d R
    rw [← Real.rpow_mul k, ← Real.rpow_mul_natCast k]
    exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by norm_num)
  allDepth := true

private theorem fine_cost (K : Scale) (ξ : ℋ (X 3)) (i : Letter 3) :
    K.g.Dom (fine (d K) ((plan K).L ξ) i) ((plan K).cap ξ i) := by
  have lo : Ev (K.val ^ (10000000:ℝ) ≤ (plan K).L ξ) := Ev.all (le_brR ..)
  cases i with
  | inl =>
    change K.g.Dom (d K) ((plan K).L ξ ^ (0.01 : ℝ))
    unfold d; dominance only [lo]
  | inr =>
    change K.g.Dom (d K / (plan K).L ξ) ((plan K).L ξ ^ (-0.99 : ℝ))
    unfold d; dominance only [lo]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℋ (ℝ → Symb 3 E)}

private theorem ok {m : ℝ} (ha : Est K.g ⊤ (d K) (R K) Set.univ m a)
    {n : ℤ} (he : m = n/2 := by norm_num) :
    (bud K).Ok 20 n 1 a := by
  subst m
  simp only [Budget.Ok, pow_one]
  refine Plan.tStrong_of_sym ha.per (fine_cost K) fun t ht z => ?_
  simp only [(bud K).cost, Real.rpow_zero, mul_one]
  exact ha.sym t ht z

private theorem spent {m : ℤ} {k e : ℕ} (ha : (bud K).Ok k m e a) :
    Strong K ((m:ℝ)/2) (d K ^ e) a :=
  (ha.st.cost (d_cost K)).clock (.all id) (fun _ => (d_cost K).mul .refl)

private theorem cash {m : ℤ} {k e : ℕ} (ha : (bud K).Ok k m e a)
    {n : ℝ} (he : e ≤ 100 := by decide) (hm : (m:ℝ)/2 ≤ n := by norm_num) :
    Strong K n (cost K) a := by
  refine (spent (ha.mono le_rfl le_rfl he)).mono hm ?_
  change K.g.Dom (d K ^ 100) (cost K)
  unfold d cost; dominance only

end

private theorem Quiet.sound [DecidableEq ι] : Sound (bud K) (seed (R K) L) := by
  have c := h.calm
  refine ⟨ok c.g, ok c.inv, ?_, ok c.shift, ok c.μ, ok c.ν, ok c.low⟩
  exact PDO.Plan.TStrong.zero.congr (c.invErr.mono fun h => h.symm)

-- end internal

theorem Quiet.p_strong (e : Bool) : Strong K 1 (cost K) (p (R K) L e) := /-impl-/ by
  classical
  exact cash (h.sound.root e)

theorem Quiet.gap_strong : Strong K 1 (cost K) (Ric.gap (R K) L) := /-impl-/ by
  classical
  exact cash h.sound.gap

theorem Quiet.gap_inv_strong :
    Strong K (-1) (cost K) (fun t z => (Ric.gap (R K) L t z)⁻¹) := /-impl-/ by
  classical
  exact cash h.sound.inv

variable [DecidableEq ι]

-- begin internal

private theorem Quiet.weyl : Ev ((seed (R K) L).m = mSmooth (R K) L ∧ (seed (R K) L).n = nSmooth L) := by
  evt [h.calm.left] with h
  exact ⟨congrArg toWeyl (funext (fun _ => h.1 trivial)), congrArg toWeyl (funext (fun _ => h.2 trivial))⟩

-- end internal

theorem Quiet.m_strong : Strong K 2 (cost K) (mSmooth (R K) L) := /-impl-/
  (cash h.sound.m).congr (h.weyl.mono fun h _ _ => congrFun h.1 _)

theorem Quiet.n_strong : Strong K 1 (cost K) (nSmooth L) := /-impl-/
  (cash h.sound.n).congr (h.weyl.mono fun h _ _ => congrFun h.2 _)

/-! ## Sobolev shifts and the formula for beta

`aShift`, `gShift`: given the close-to-initial-approximation property of
a graph, verify the expansions required by `Graphs` below. The more precise
one (`gShift`, for the generator) uses `strong_error` – conjugation corrects
the subprincipal symbol by `rate`, the scalar log-rate term.
-/

-- begin internal

omit h in
private theorem wt (K : Scale) (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℝ) :
    (bud K).plan.Strong (bud K).D ⊤ j 1 (HF.weightM ι (R K) j) :=
  ((bud K).plan.strong_weightM ι j).cost (by
    refine .of_le ?_
    evt [(bud K).one] with h
    simpa using h.trans (le_abs_self _))

omit h in
private theorem shift {k : ℕ} {m : ℤ} {e : ℕ} {a : ℋ (TM ι)}
    (ha : (bud K).Ok k m e a) (j : ℝ) :
    (bud K).Ok k (m-2) (e+2) (fun t => HF.shiftM (R K) j (a t) - a t) := by
  have h := Plan.TStrong.shift_sub (wt K ι j) (wt K ι (-j)) ha.st (l := ⊤) le_top
  simp only [Budget.Ok, pow_add, Int.cast_sub, Int.cast_ofNat]
  exact h.order (by linarith only)

private def rate (R : ℝ) (l : LinearEq ι) (e : Bool) (j : ℝ) : TM ι :=
  fun t => HF.rateM R j (p R l e t)

private theorem Quiet.strong_error (e j) :
    (bud K).Ok 20 (-2) 5 (fun t => HF.shiftM (R K) j ((seed (R K) L).C e t) -
      (seed (R K) L).C e t - rate (R K) L e j t) := by
  have u := Plan.TStrong.shift_skew (wt K ι j) (wt K ι (-j))
    (h.sound.root e).st (l := ⊤) le_top
  simp only [← pow_add] at u
  exact u.order (by push_cast; linarith only)

private theorem Quiet.strong_rate (e j) :
    (bud K).Ok 20 0 5 (rate (R K) L e j) :=
  ((shift (h.sound.C e) j).sub (h.strong_error e j)).cong (by intro; funext t; exact sub_sub_cancel _ _)

omit h in
private theorem beta_cplx (r) (l : LinearEq ι) (e) (j) :
    (fun t => cplx (beta r l j e t)) =
      (seed r l).ν - (seed r l).B (!e) + rate r l e j := by
  rw [seed_B]
  funext t z
  change embed (beta r l j e t z) = _
  rw [beta, map_add, map_sub, map_smul, embed_one]
  rfl

private theorem Quiet.aShift {A : ℋ (TM ι)} {e : Bool}
    (ha : (bud K).Ok 12 (-2) 16 (A - (seed (R K) L).A0 e)) (j : ℝ) :
    (bud K).Ok 12 0 18 (fun t => HF.shiftM (R K) j (A t) - (seed (R K) L).C e t) := by
  refine ((shift (h.sound.graph ha) j).add (h.sound.graph_lead ha)).cong ?_
  intro; funext t; exact sub_add_sub_cancel ..

private theorem Quiet.gShift {A : ℋ (TM ι)} {e : Bool}
    (ha : (bud K).Ok 12 (-2) 16 (A - (seed (R K) L).A0 (!e))) (j : ℝ) :
    (bud K).Ok 12 (-2) 18
      (fun t => HF.shiftM (R K) j ((seed (R K) L).n t - A t) -
        (seed (R K) L).C e t - cplx (beta (R K) L j e t)) := by
  have d := h.sound
  let x : ℋ (TM ι) := (seed (R K) L).n - A - (seed (R K) L).C e
  have hx : (bud K).Ok 12 0 16 x := by
    simpa only [Bool.not_not] using! d.swap (d.graph_lead ha)
  -- Shift of x+C. Three remainders: x minus its leading symbol,
  -- change in x by shifting, and "strong_error" for C.
  refine (((d.nError.sub ha).add (shift hx j)).add (h.strong_error e j)).change fun t ht => ?_
  evt [(hx.val ht).shift_add ((d.C e).val ht) (wt K ι j).sy (wt K ι (-j)).sy] with h
  have hb := congrFun (beta_cplx (R K) L e j) t
  unfold x at *
  simp only [Pi.add_apply, Pi.sub_apply, sub_add_cancel] at h hb ⊢
  rw [show (bud K).plan.R = R K from rfl] at h
  rw [Seed.sum _ e, Seed.A0, hb, h]
  simp only [Pi.add_apply]
  abel

-- end internal

theorem Quiet.beta_strong (e : Bool) (j : ℝ) : Strong K 0 (cost K) (beta (R K) L j e) := /-impl-/ by
  have u : Strong K 0 (cost K) (fun t => cplx (beta (R K) L j e t)) := by
    refine (cash ((h.sound.ν.sub (h.sound.B (!e))).add (h.strong_rate e j))).congr ?_
    evt []
    intro t _
    exact congrFun (beta_cplx (R K) L e j).symm t
  exact u.map Ric.realPart

/-! ## Simultaneous solution by saturation -/

/-- The two approximate Riccati graphs and the parametrix. The weighted
sign in applications is `Λʲ(v − A∓ u)`. -/
structure Graphs (K : Scale) (L : ℋ (LinearEq ι))
    (A : ℋ (Bool → ℝ → SymbM ι)) (T : ℋ (ℝ → SymbM ι)) : Prop where
  strong (e : Bool) : Strong K 1 (cost K) (A e)
  param : Strong K (-1) (cost K) T
  residual (e : Bool) (m : ℝ) : Strong K m 1 (res (mSmooth (R K) L) (nSmooth L) (A e))
  left (m : ℝ) :
    Strong K m 1 (fun t => compM (1/2) (T t) (A true t - A false t) - 1)
  right (m : ℝ) :
    Strong K m 1 (fun t => compM (1/2) (A true t - A false t) (T t) - 1)
  shift (e : Bool) (j : ℝ) : Strong K 0 K.val
    (fun t => HF.shiftM (R K) j (A e t) - HF.skew (p (R K) L e t))
  generator (e : Bool) (j : ℝ) : Strong K (-1) K.val
    (fun t => HF.shiftM (R K) j (nSmooth L t - A (!e) t) -
      HF.skew (p (R K) L e t) - cplx (beta (R K) L j e t))

-- begin internal

section
open scoped Sat.Tactic
omit h

private abbrev Pair (ι : Type) := (Bool → TM ι) × TM ι

open scoped WeylNotation

-- n counts half-orders of improvement in all three errors.

private structure Stage (K : Scale) (L : ℋ (LinearEq ι)) (n : ℕ) (x : ℋ (Pair ι)) : Prop where
  close (e : Bool) : (bud K).Ok 12 (-2) 16 (x.1 e - (seed (R K) L).A0 e)
  error (e : Bool) : (bud K).Ok 12 (-n) 14 ((seed (R K) L).R (x.1 e))
  param : (bud K).Ok 11 (-2) 2 x.2
  left : (bud K).Ok 11 (-n) 20 (1 - x.2 ⋆ₜ (x.1 true - x.1 false))
  right : (bud K).Ok 11 (-n) 20 (1 - (x.1 true - x.1 false) ⋆ₜ x.2)

private theorem sat_d {X : ℋ (Type)} {E : Type} [Norm E]
    {f : (ℋ X) → ℋ E} {g : (ℋ X) → ℋ ℝ}
    (hf : Ptwise f) (hg : Ptwise g) :
    Sat (fun x : ℋ X => (bud K).plan.g.Dom (f x) (g x)) := by
  change Sat (fun x : ℋ X => K.g.Dom (f x) (g x))
  sati

attribute [local sat_rule] sat_d

omit [DecidableEq ι] in
private theorem sat_ok {X : ℋ (Type)} {f : (ℋ X) → ℋ (TM ι)} (k m e) (hf : Ptwise f) :
    Sat (fun x : ℋ X => (bud K).Ok k m e (f x)) := by
  sati

attribute [local sat_rule] sat_ok

private theorem stage_sat (n : ℕ) : Sat (Stage K L n) := by
  sati

include h

private theorem Quiet.stages : ∃ x, ∀ n, Stage K L n x := by
  apply Sat.compact_nat stage_sat
  intro n
  choose a ha he using fun e => h.sound.arbitrary e rfl n
  let A : ℋ (Bool → TM ι) := fun e => a e
  obtain ⟨t, ht, hl, hr⟩ := h.sound.param (A := A) ha true n
  exact ⟨(A, t), fun i hi => ⟨ha, fun e => (he e).relax, ht, hl.relax, hr.relax⟩⟩

end

omit h [DecidableEq ι] in
private theorem all_orders {a : ℋ (TM ι)} {k e : ℕ}
    (ha : ∀ n : ℕ, (bud K).Ok k (-n) e a)
    (m : ℝ) (he : e ≤ 256 := by decide) :
    Strong K m 1 a := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-2*m)
  have h : (bud K).Ok k (-n) 0 a := (ha (n+1)).save
  simpa only [pow_zero] using! (spent h).order (n := m) (by push_cast; linarith only [hn])

-- end internal

/-- Diagonalization at simultaneous all-order precision. -/
theorem Quiet.graphs :
    ∃ A : ℋ (Bool → ℝ → SymbM ι), ∃ T : ℋ (ℝ → SymbM ι), Graphs K L A T := /-impl-/ by
  obtain ⟨x, hx⟩ := h.stages
  have a := (hx 0).close
  have hd : (plan K).g.Dom (cost K) K.val := by
    change K.g.Dom (cost K) K.val
    unfold cost
    dominance only
  refine ⟨x.1, x.2, fun e => cash (h.sound.graph (a e)), cash (hx 0).param,
    fun e m => ?_, fun m => ?_, fun m => ?_, fun e j => ?_, fun e j => ?_⟩
  · refine (all_orders (fun n => (hx n).error e) m).congr ?_
    evt [h.weyl] with h
    unfold Seed.R
    rw [h.1, h.2]; exact fun _ _ => rfl
  · simpa only [neg_sub] using! (all_orders (fun n => (hx n).left) m).neg
  · simpa only [neg_sub] using! (all_orders (fun n => (hx n).right) m).neg
  · exact (cash (h.aShift (a e) j)).amp hd
  · refine ((cash (h.gShift (a (!e)) j)).amp hd).congr ?_
    evt [h.weyl] with h
    rw [h.2]
    exact fun _ _ => rfl

end Semi

/-! ## Compatibility for using this with actual waves -/

namespace Ric

open PDO Torus
open scoped Matrix.Norms.Elementwise

theorem gen_raw_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : LinearEq ι} (hL : L.Backdrop ⊤ Set.univ) {R : ℝ} (hR : 0 < R)
    (t : ℝ) {u : State ι} {j : ℝ} (hu : (Y ι).Has j u) :
    (L.gen .raw t u).2 =
      opM (1/2) (mSmooth R L t) u.1 + opM (1/2) (nSmooth L t) u.2 +
      (fun i k => mass R (lat k) • u.1 i k) := /-impl-/
  Model.exact_raw hL hR t hu

theorem strong_mass (P : Plan 3) :
    P.Strong 1 ⊤ 2 1 (fun z => mass P.R z.2) := /-impl-/
  Plan.strong_of_sharp (mass_S _)

end Ric
end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
