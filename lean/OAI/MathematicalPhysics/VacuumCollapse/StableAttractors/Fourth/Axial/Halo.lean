module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Closed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Smooth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Gal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.RadBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.ProofFrame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Localized signal estimates

The zone about a point (`Zone`) is a hyperreal neighborhood of
power-small radii, with a thinner radius in the U direction.
We establish that for signals in the frequency band, primitive
operations respect local estimates there. In particular the
longitudinal solver still gains an inverse frequency factor.

We also establish some closure results on signals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Torus

variable {S : Strip} {c : ℝ} {M : ℋ Medium}

/-! ## Closure -/

-- begin internal

lemma pd_dop {f : ℋ Signal} (hf : S.Band f) :
    Ev (∀ i, pd i f = Dop i f) := by
  evt [hf.reg.contDiff 1] with h
  exact fun i => (funext fun _ => Dop_eq i (h.differentiable (by simp)).differentiableAt).symm

lemma bd_inv_contact (S : Strip) :
    S.K.Bd (-S.m) ((Complex.I * S.τ)⁻¹) := by
  refine S.hτ.inv.bd.mono_left ?_
  evt []; simp

lemma Medium.Ok.beta (h : Medium.Ok S c M) (i) : Factor S c (M.beta i) := by
  obtain ⟨_, hg, hb⟩ := h.gal
  exact ⟨hb.mult _, fun x => (hb.sup i x).mono (by linarith only [S.mq, hg.q, h.pos])⟩

lemma Medium.Ok.potential (h : Medium.Ok S c M) {n} (A : DMat n) :
    Gal.Potential S (M.potential A) where
  mult _ _ := (h.coef _).mult
  sup i j := h.small (A.good i j)

lemma long_eq {n} (A : DMat n) {f : ℋ (Fin n → Signal)}
    (hf : ∀ i, S.Band (f i)) :
    Ev (M.ops.long A f = Gal.op M.beta (M.potential A) f) := by
  have he : Ev (∀ i j, pd j (f i) = Dop j (f i)) := Ev.forall_finite.mpr fun i => pd_dop (hf i)
  evt [he]
  funext i
  simp only [Ops.long, Medium.D, Gal.op, transport, he]
  rfl

lemma Stable.long {P} (h : Stable M P) {n} (A : DMat n)
    {f : ℋ (Fin n → Signal)} (hf : ∀ i, P (f i)) (i) : P (M.ops.long A f i) :=
  h.sub (h.der _ (hf i)) (h.sum _ fun j => h.mul _ (hf j))

lemma Factor.times {a} (ha : Factor S c a) : Times S.Band a :=
  fun _ hf => ha.mult.mul hf

-- end internal

public theorem Link.linked {ι : Type} {A : ℋ (Wave.LinearEq ι)} (ha : Link S c A) :
    Linked S.Band A := /-impl-/
  fun z => (ha z).times

public theorem Medium.Ok.closed (h : Medium.Ok S c M) : Closed M S.Band := /-impl-/ by
  obtain ⟨_, hg, hb⟩ := h.gal
  exact {
    zero := Strip.In.zero
    add := Strip.In.add
    neg := Strip.In.neg
    dop := fun i _ hf => (hf.pd i).congr ((pd_dop hf).mono fun he => he i)
    coef := fun z => (h.coef z).times
    invJ := fun i j => (h.reg i j).times
    beta := fun i => (h.beta i).times
    l := fun i => (h.l i).times
    e := fun a b => (h.e a b).times
    sol := fun A => hg.sol_band hb (h.potential A)
  }

namespace Medium.Ok

/-- Prove a property of solver outputs via the Galerkin solver's
closure characterization. Everything stated just for the axial
operations. In the step we know a uniform bound for the small parameter,
and don't need its actual value. -/
public theorem sol_induction (h : Medium.Ok S c M) {n : ℕ}
    (A : DMat n) {f : ℋ (Fin n → Signal)} (hf : ∀ i, S.Band (f i))
    (P : (ℋ Signal) → Prop) (zero : P 0)
    (step : ∀ y : ℋ (Fin n → Signal), (∀ i, S.Band (y i)) → (∀ i, P (y i)) →
      ∀ z : ℋ ℂ, S.K.Bd (-S.m) z → ∀ i, P (y i + z • (f i - M.ops.long A y i)))
    (limit : ∀ v : ℋ Signal, S.Band v →
      (∀ a : ℝ, ∃ w : ℋ Signal, S.Band w ∧ P w ∧ S.K.SupT a (v - w)) → P v)
    (i) : P (M.ops.sol A f i) := /-impl-/ by
  have congr {v w : ℋ Signal} (hb : S.Band v) (hp : P v) (he : Ev (v = w)) : P w := by
    refine limit _ (hb.congr he) fun _ => ⟨_, hb, hp, fun x => Scale.Bd.zero.congr ?_⟩
    evt [he]; simp [he]
  obtain ⟨_, hg, hd⟩ := h.gal
  apply limit _ (h.closed.sol A hf i)
  intro a
  refine hg.sol_closure hd (h.potential A) hf P zero ?_ a i
  intro y hb hp i
  have hz := bd_inv_contact S
  refine congr ((hb i).add (((hf i).sub (h.closed.long A hb i)).smul hz.modt))
    (step _ hb hp _ hz i) ?_
  evt [long_eq (M := M) A hb] with he; rw [he]

public theorem closed_of (h : Medium.Ok S c M) {P}
    (hs : Stable M P) (hc : CompleteIn P S) : Closed M P := /-impl-/ by
  refine ⟨hs, ?_⟩
  intro n A f hf i
  refine h.sol_induction A (fun i => hc.band (hf i)) P hs.zero ?_ ?_ i
  · exact fun y _ hy z hz i =>
      hs.add (hy i) (hc.smul hz.modt (hs.sub (hf i) (hs.long A hy i)))
  · intro v hv hl
    apply hc.limit hv
    intro a
    obtain ⟨w, _, hp, he⟩ := hl a
    exact ⟨w, hp, he⟩

public theorem right (h : Medium.Ok S c M) {n : ℕ}
    (A : DMat n) {f : ℋ (Fin n → Signal)} (hf : ∀ i, S.Band (f i)) (i) :
    S.K.VanishT (M.ops.long A (M.ops.sol A f) i - f i) := /-impl-/ by
  obtain ⟨_, hg, hb⟩ := h.gal
  intro x
  refine (hg.op_sol hb (h.potential A) hf i x).congr ?_
  evt [long_eq (M := M) A (h.closed.sol A hf)] with he
  rw [he]; rfl

public theorem left (h : Medium.Ok S c M) {n : ℕ}
    (A : DMat n) {f : ℋ (Fin n → Signal)} (hf : ∀ i, S.Band (f i)) (i) :
    S.K.VanishT (M.ops.sol A (M.ops.long A f) i - f i) := /-impl-/ by
  obtain ⟨_, hg, hb⟩ := h.gal
  intro x
  refine (hg.sol_op hb (h.potential A) hf i x).congr ?_
  evt [long_eq (M := M) A hf] with he
  rw [he]; rfl

end Medium.Ok

-- begin internal

lemma smooth_times {a : ℋ (X 4 → ℝ)} {U : ℋ (Set (X 4))} (h : Ev (COn ⊤ a U)) :
    Times (fun f => Ev (COn ⊤ f U)) a := by
  intro f hf
  evt [h, hf]
  intro x hx
  have ha : CAt ⊤ (cx a) x :=
    CAt.chain (f := a) (g := Complex.ofRealCLM) Complex.ofRealCLM.contDiff.contDiffAt (h x hx)
  exact ha.mul (hf x hx)

lemma Medium.Agrees.smooth {M : Medium} {B U} (h : M.Agrees B U)
    {f g : X 4 → ℝ} (he : Set.EqOn f g U) (hg : COn ⊤ g B.dom) :
    COn ⊤ f U := fun _ hx =>
  (hg _ (h.sub hx)).congr (he.eventuallyEq_of_mem (h.isOpen.mem_nhds hx))

-- end internal

public theorem linked_smooth {ι : Type} [Fintype ι] {A : ℋ (Wave.LinearEq ι)}
    {U : ℋ (Set (X 4))} (h : Ev (COn ⊤ A U)) :
    Linked (fun f => Ev (COn ⊤ f U)) A := /-impl-/
  fun z => smooth_times (h.mono fun h x hx => (h x hx).clm z.toContinuousLinearMap)

public theorem Medium.closed_smooth {B : ℋ Box} {U : ℋ (Set (X 4))} (h : Ev (M.Agrees B U)) :
    Closed M (fun f => Ev (COn ⊤ f U)) := /-impl-/ by
  exact {
    zero := Ev.all (fun _ _ => contDiffAt_const)
    add := by
      intro f g hf hg
      evt [hf, hg]
      exact fun _ hx => (hf _ hx).add (hg _ hx)
    neg := by
      intro f hf
      evt [hf]
      exact fun _ hx => (hf _ hx).neg
    dop := by
      intro i f hf
      evt [hf, h]
      intro x hx
      apply ((hf x hx).pd i le_top).congr
      filter_upwards [h.isOpen.mem_nhds hx] with y hy
      exact Dop_eq i ((hf y hy).diff le_top)
    coef := fun z => smooth_times (by
      evt [h]
      exact h.smooth (h.coef z) (z.smooth h.valid))
    invJ := fun i j => smooth_times (by
      evt [h]
      exact h.smooth (h.reg i j) fun _ hx => (ChartCalc.jac_inv h.valid hx).entry j i)
    beta := fun a => smooth_times (by
      evt [h]
      exact h.smooth (h.beta a) fun _ hx => ChartCalc.frame h.valid hx 0 _)
    l := fun i => smooth_times (by
      evt [h]
      exact h.smooth (h.l i) fun _ hx => ChartCalc.frame h.valid hx 1 _)
    e := fun a b => smooth_times (by
      evt [h]
      exact h.smooth (h.e a b) fun _ hx => ChartCalc.frame h.valid hx (screen a) _)
    sol := fun {_} _ {_} _ i => Ev.all (fun _ _ => (Gal.test_sol _ _ _ _ i).2.contDiffAt)
  }

/-! ## Local estimates -/

variable {x y z : ℋ (X 4)}

public theorem Zone.refl (S c x) : Zone S c x x := /-impl-/
  ⟨.sub_diag, .sub_diag⟩

public theorem Zone.trans (h : Zone S c x y) (g : Zone S c y z) : Zone S c x z := /-impl-/
  ⟨g.1.sub_tri h.1, g.2.sub_tri h.2⟩

public theorem Zone.symm (h : Zone S c x y) : Zone S c y x := /-impl-/
  ⟨h.1.sub_flip, h.2.sub_flip⟩

variable {a b : ℝ} {f g : ℋ Signal}
namespace Local

public theorem center (h : Local S c x a f) : S.K.Bd a (f x) := h _ (.refl ..)

public theorem of_sup (h : S.K.SupT a f) : Local S c x a f := fun _ _ => h _

public theorem mono (h : Local S c x a f) (le : a ≤ b) : Local S c x b f := /-impl-/
  fun _ hy => (h _ hy).mono le

public theorem add (h : Local S c x a f) (k : Local S c x a g) : Local S c x a (f+g) := /-impl-/
  fun _ hy => (h _ hy).add (k _ hy)

public theorem neg (h : Local S c x a f) : Local S c x a (-f) := /-impl-/
  fun _ hy => (h _ hy).neg

public theorem sub (h : Local S c x a f) (k : Local S c x a g) : Local S c x a (f-g) := /-impl-/
  fun _ hy => (h _ hy).sub (k _ hy)

public theorem mul (h : Local S c x a f) (k : Local S c x b g) : Local S c x (a+b) (f*g) := /-impl-/
  fun _ hy => (h _ hy).mul (k _ hy)

-- begin internal

lemma congr (h : Local S c x a f) (he : Ev (f = g)) : Local S c x a g :=
  fun _ hy => (h _ hy).congr (he.mono fun he => congrFun he _)

lemma zero : Local S c x a 0 := fun _ _ => Scale.Bd.zero

lemma smul {z : ℋ ℂ} (h : Local S c x a f) (hz : S.K.Bd b z) :
    Local S c x (b+a) (z • f) :=
  fun _ hy => hz.smul (h _ hy)

lemma sum {ι : Type} (s : Finset ι) {f : ℋ (ι → Signal)}
    (h : ∀ i, Local S c x a (f i)) : Local S c x a (∑ i ∈ s, f i) := by
  intro y hy
  simp only [Finset.sum_apply]
  exact .sum _ fun i _ => h i y hy

/-! Upgrade value bounds on the zone to symbol bounds by
anisotropic interpolation. -/

def fee (S : Strip) (c : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then S.m + 6*c else S.cost S.m i

lemma fee_range (i : Fin 4) (hw : S.w ≤ S.m + c) :
    S.m ≤ S.cost S.m i ∧ S.cost S.m i ≤ fee S c i ∧ fee S c i ≤ S.m + 6*c := by
  unfold fee Strip.cost
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith only [S.mq, S.qw, hw]

lemma box_zone (hw : S.w ≤ S.m + c)
    (h : S.K.g.Box (fun i => S.K.val ^ fee S c i) (y-x) 1) : Zone S c x y := by
  have hb (i) : S.K.Bd (-fee S c i) (y i - x i) := by
    have hq : S.K.Bd 0 (S.K.val ^ fee S c i * (y i - x i)) :=
      .of_dom ((h i).congr_right (by evt []; rw [Real.rpow_zero]))
    have hr := (S.K.pow_mag (fee S c i)).inv.bd.mul hq
    rw [add_zero] at hr
    exact hr.congr (by evt []; rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos S.K.pos _).ne'])
  refine ⟨.of_dom (.pi fun i => ((hb i).mono ?_).dom), hb 0⟩
  obtain ⟨h1, h2, _⟩ := fee_range i hw
  linarith only [h1, h2, S.dpos]

lemma anisotropic (h : Local S c x a f) (hw : S.w ≤ S.m + c) (hf : S.Band f)
    (hy : Zone S c x y) :
    S.K.g.Sym ⊤ f y (fun i => S.K.val ^ fee S c i) (S.K.val ^ a) := by
  apply Gauge.renew_box (fun _ => Ev.all (Real.rpow_pos_of_pos S.K.pos _).ne')
  · obtain ⟨b, hb⟩ := hf.reg.exists_sup
    refine ⟨b-a, fun z _ => ?_⟩
    have eq [Cur] : S.K.val ^ a * S.K.val ^ (b-a) = S.K.val ^ b := by
      rw [← Real.rpow_add S.K.pos, add_sub_cancel]
    simp only [eq]
    refine (hf.sym S.hτ.bd hb z).cost fun i => ?_
    exact ((S.K.pow_mag _).bd.mono (fee_range i hw).2.1).dom
  · exact fun z hz => (h z (hy.trans (box_zone hw hz))).dom

lemma dop (h : Local S c x a f) (hw : S.w ≤ S.m + c) (hf : S.Band f)
    (i : Fin 4) : Local S c x (a + fee S c i) (Dop i f) := by
  refine congr ?_ ((pd_dop hf).mono fun he => he i)
  intro y hy
  exact .of_dom ((h.anisotropic hw hf hy |>.pd i (l := ⊤) le_top).val.congr_right
    (Ev.all (Real.rpow_add S.K.pos _ _).symm))

-- end internal

public theorem sym (h : Local S c x a f) (hw : S.w ≤ S.m + c) (hf : S.Band f)
    (hy : Zone S c x y) :
    S.K.g.Sym ⊤ f y (fun _ => S.K.val ^ (S.m + 6*c)) (S.K.val ^ a) := /-impl-/
  (h.anisotropic hw hf hy).cost fun i =>
    ((S.K.pow_mag _).bd.mono (fee_range i hw).2.2).dom

-- begin internal

lemma dop_t (h : Local S c x a f) (hw : S.w ≤ S.m + c) (hf : S.Band f) :
    Local S c x (a+S.m) (Dop 1 f) :=
  h.dop hw hf 1

lemma dop_y (h : Local S c x a f) (hw : S.w ≤ S.m + c) (hf : S.Band f) (i) :
    Local S c x (a+S.q) (Dop (screen i) f) :=
  (h.dop hw hf (screen i)).mono (by fin_cases i <;> exact le_rfl)

lemma D (h : Local S c x a f) (m : Medium.Ok S c M) (hf : S.Band f) :
    Local S c x (a+S.m) (M.ops.D f) := by
  obtain ⟨b, hg, hb⟩ := m.gal
  simp only [Medium.D]
  exact (h.dop_t m.width hf).add (sum _ fun i =>
    ((of_sup (hb.sup i)).mul (h.dop_y m.width hf i)).mono (by linarith only [hg.q]))

lemma long (m : Medium.Ok S c M) {n} (A : DMat n)
    {f : ℋ (Fin n → Signal)} (hf : ∀ i, S.Band (f i))
    (h : ∀ i, Local S c x a (f i)) (i) :
    Local S c x (a+S.m) (M.ops.long A f i) :=
  ((h i).D m (hf i)).sub (sum _ fun j =>
    ((of_sup (m.small (A.good i j))).mul (h j)).mono (by linarith only [S.m_pos]))

-- end internal

end Local

namespace Medium.Ok

/-! The geometric-series closure principle for the longitudinal
solver can now be applied with a local value bound as invariant:
the derivative cost along D fits the gain. -/

public theorem local_sol (h : Medium.Ok S c M) {n : ℕ}
    (A : DMat n) {f : ℋ (Fin n → Signal)} (hf : ∀ i, S.Band (f i))
    (hb : ∀ i, Local S c x a (f i)) (i) :
    Local S c x (a - S.m) (M.ops.sol A f i) := /-impl-/ by
  refine h.sol_induction A hf _ Local.zero ?_ ?_ i
  · intro y hy hp z hz i
    have hl := Local.long h A hy hp i
    rw [sub_add_cancel] at hl
    exact (hp i).add ((((hb i).sub hl).smul hz).mono (by linarith only))
  · intro v _ hr
    obtain ⟨w, _, hw, he⟩ := hr (a-S.m)
    simpa only [sub_add_cancel] using (Local.of_sup he).add hw

end Medium.Ok

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
