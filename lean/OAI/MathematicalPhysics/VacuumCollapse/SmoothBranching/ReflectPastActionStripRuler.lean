module

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Measuring a conormal pulse

The `box` at `x` parametrizes displacements of scale `l` but with one
(distinguished) coordinate, `q`, varying only at scale `w ≤ l`.
In the strip estimates `q` will measure distance from the pulse front.
We give a flexible calculus of jets at these scales.

Two main outputs:
* `BoxOK.tight_iff`: a bound in terms of just a continuous quantity
  at each center (a jet norm) controls *all* test paths at the two
  scales; we call the latter property `Tight`. See also
  `Hit.continuous_jnorm_box`, `BoxOK.derivative`.
* Ray estimates `Line.save` and `Line.tipCost`: retarded integrals
  gain the thinner scale. There is a logarithmic cost, here absorbed
  by the budget. For more singular inputs in differentiated form
  we exhibit the cancellation needed.

Sketch: change variable to the value of `q` on the trajectory.
The implicit function theorem, also used to build the boxes,
controls the inverse map uniformly. In these variables we can
differentiate under an integral at essentially fixed distance
from the singularity: see `Line.paid`. For differentiated inputs
we peel off a total derivative before applying this estimate.

All results here are local and require no geometry of `q`
beyond transversality and regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ADS.Action.Strip.Ruler
open scoped Ultra.Auction

open Filter Set Ultra
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Straightening a scalar function -/

/-- Travel time `τ` from varying points `y` to varying levels of `q`,
along the vector `v`, near a given trajectory (from `y` to `y+t•v`). -/
structure Hit (q : E → ℝ) (v : E) (τ : E × ℝ → ℝ) (y : E) (t : ℝ) : Prop where
  cd : ContDiffAt ℝ ∞ τ (y, q (y + t • v))
  arrive : ∀ᶠ p in 𝓝 (y, q (y + t • v)), q (p.1 + τ p • v) = p.2
  recover : ∀ᶠ p in 𝓝 (y, t), τ (p.1, q (p.1 + p.2 • v)) = p.2

section
variable {q : E → ℝ} {v y : E} {τ : E × ℝ → ℝ} {t : ℝ}

lemma Hit.time (h : Hit q v τ y t) : τ (y, q (y + t • v)) = t :=
  h.recover.self_of_nhds

lemma flight_hasDerivAt (h : DifferentiableAt ℝ q (y + t • v)) :
    HasDerivAt (fun t : ℝ => q (y + t • v)) (fderiv ℝ q (y + t • v) v) t := by
  have hd : HasDerivAt (fun t : ℝ => y + t • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add y)
  exact h.hasFDerivAt.comp_hasDerivAt _ hd

lemma flight_inj {S : Set E} (hc : Convex ℝ S)
    (hq : ∀ x ∈ S, DifferentiableAt ℝ q x ∧ 0 < fderiv ℝ q x v) :
    InjOn (fun t : ℝ => q (y + t • v)) {t | y + t • v ∈ S} := by
  apply StrictMonoOn.injOn
  apply strictMonoOn_of_deriv_pos
  · intro t ht s hs a b ha hb he
    have hm := hc (show y + t • v ∈ S from ht) (show y + s • v ∈ S from hs) ha hb he
    simp only [smul_add, add_add_add_comm (a • y) _ (b • y), ← add_smul, he,
      smul_smul, one_smul] at hm
    exact hm
  · exact fun t ht => (flight_hasDerivAt (hq _ ht).1).continuousAt.continuousWithinAt
  · intro t ht
    have hm := interior_subset ht
    obtain ⟨h, h'⟩ := hq _ hm
    rwa [(flight_hasDerivAt h).deriv]

private def residual (q : E → ℝ) (v : E) (p : (E × ℝ) × ℝ) : ℝ :=
  q (p.1.1 + p.2 • v) - p.1.2

private lemma scalar_invert {L : ℝ →L[ℝ] ℝ} {a : ℝ}
    (he : L 1 = a) (ha : a ≠ 0) :
    L.IsInvertible ∧ ‖L.inverse‖ ≤ |a⁻¹| := by
  have hi : L.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha), ?_⟩
    ext
    simp [he]
  refine ⟨hi, L.inverse.opNorm_le_bound (abs_nonneg _) fun x => ?_⟩
  have hx : L.inverse x = (a⁻¹ * x) • 1 := by
    rw [hi.inverse_apply_eq, map_smul, he, smul_eq_mul, mul_comm a⁻¹,
      mul_assoc, inv_mul_cancel₀ ha, mul_one]
  rw [hx, smul_eq_mul, mul_one, norm_mul, Real.norm_eq_abs]

private lemma smooth_res {s : ℝ} (h : ContDiffAt ℝ ∞ q (y + t • v)) :
    ContDiffAt ℝ ∞ (residual q v) ((y, s), t) := by
  unfold residual
  fun_prop

private lemma slope_res {s : ℝ} (h : ContDiffAt ℝ ∞ q (y + t • v)) :
    (fderiv ℝ (residual q v) ((y, s), t) ∘L .inr ℝ _ _) 1 =
      fderiv ℝ q (y + t • v) v := by
  have hu : HasDerivAt (fun t => ((y, s), t)) (0, (1 : ℝ)) t :=
    ((hasFDerivAt_const (y, s) t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)).hasDerivAt
  have hr := (smooth_res (s := s) h).differentiableAt (by simp)
  exact (hr.hasFDerivAt.comp_hasDerivAt _ hu).unique
    ((flight_hasDerivAt (h.differentiableAt (by simp))).sub_const s)

open Metric

/-- One travel-time function works over an entire convex region of
transversality. -/
theorem exists_hit [CompleteSpace E] {K : Set E}
    (hK : IsCompact K) (hc : Convex ℝ K)
    (hq : ∀ x ∈ K, ContDiffAt ℝ ∞ q x ∧ 0 < fderiv ℝ q x v) :
    ∃ τ, ∀ y t, y + t • v ∈ K → Hit q v τ y t := by
  let D := {x | DifferentiableAt ℝ q x ∧ 0 < fderiv ℝ q x v}
  have hD : K ⊆ interior D := by
    intro x hx
    obtain ⟨hd, hp⟩ := hq x hx
    have h1 : ContDiffAt ℝ 1 q x := hd.of_le (by simp)
    have hh := (hd.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := v))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h1.eventually (by simp), hh.eventually (lt_mem_nhds hp)] with y h1 hp
    exact ⟨h1.differentiableAt (by simp), hp⟩
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open isOpen_interior hD
  let S := thickening δ K
  let τ (p : E × ℝ) := Classical.epsilon fun t : ℝ =>
    p.1 + t • v ∈ S ∧ q (p.1 + t • v) = p.2
  have he {p : E × ℝ} {t : ℝ} (hm : p.1 + t • v ∈ S) (h : q (p.1 + t • v) = p.2) :
      τ p = t := by
    obtain ⟨hm', h'⟩ : p.1 + τ p • v ∈ S ∧ q (p.1 + τ p • v) = p.2 :=
      Classical.epsilon_spec (show ∃ t : ℝ, p.1 + t • v ∈ S ∧ q (p.1 + t • v) = p.2 from
        ⟨t, hm, h⟩)
    exact flight_inj (hc.thickening δ) (fun x hx => show x ∈ D from interior_subset (hsub hx))
      hm' hm (h'.trans h.symm)
  refine ⟨τ, fun y t hx => ?_⟩
  obtain ⟨hd, hp⟩ := hq _ hx
  have hm : S ∈ 𝓝 (y + t • v) :=
    isOpen_thickening.mem_nhds (self_subset_thickening hδ K hx)
  let s := q (y + t • v)
  have cd := smooth_res (s := s) hd
  have hi := (scalar_invert (slope_res (s := s) hd) hp.ne').1
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let g := cd.implicitFunction hn hi
  have cg : ContDiffAt ℝ ∞ g (y, s) := cd.contDiffAt_implicitFunction hn hi
  have gm : ∀ᶠ p in 𝓝 (y, s), p.1 + g p • v ∈ S := by
    apply (continuousAt_fst.add (cg.continuousAt.smul continuousAt_const)).eventually
    simpa [g, cd.implicitFunction_apply_self hn hi]
  have eqn : ∀ᶠ p in 𝓝 (y, s), q (p.1 + g p • v) = p.2 := by
    filter_upwards [cd.eventually_apply_implicitFunction hn hi] with p h
    apply sub_eq_zero.mp
    exact h.trans (sub_self _)
  have eq : τ =ᶠ[𝓝 (y, s)] g := gm.mp (eqn.mono fun _ a b => he b a)
  refine ⟨cg.congr_of_eventuallyEq eq, ?_, ?_⟩
  · filter_upwards [eq, eqn] with p h h' using h ▸ h'
  · have hm' : ∀ᶠ p in 𝓝 (y, t), p.1 + p.2 • v ∈ S :=
      (continuousAt_fst.add (continuousAt_snd.smul continuousAt_const)).eventually hm
    exact hm'.mono fun _ h => he h rfl

end

/-! ### The boxes -/

def foot (q : E → ℝ) (l w : ℝ) (x : E) (p : E × ℝ) : E × ℝ :=
  (x + l • p.1, q x + w * p.2)

/-- Measurement box parametrized with one redundant dimension. -/
def box (q : E → ℝ) (v : E) (τ : E × ℝ → ℝ)
    (l w : ℝ) (x : E) (p : E × ℝ) : E :=
  (foot q l w x p).1 + τ (foot q l w x p) • v

/-- Canonical parameter realizing a given point in the box. -/
private def slot (q : E → ℝ) (l w : ℝ) (x y : E) : E × ℝ :=
  (l⁻¹ • (y - x), w⁻¹ * (q y - q x))

variable {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section
variable {q : E → ℝ} {v x : E} {τ : E × ℝ → ℝ} {l w : ℝ}

lemma Hit.box_zero (h : Hit q v τ x 0) : box q v τ l w x 0 = x := by
  have ht := h.time
  simp only [zero_smul, add_zero] at ht
  simp [box, foot, ht]

lemma Hit.box_q (h : Hit q v τ x 0) (l w : ℝ) :
    ∀ᶠ p in 𝓝 0, q (box q v τ l w x p) = q x + w * p.2 := by
  have hf : Tendsto (foot q l w x) (𝓝 0) (𝓝 (x, q (x + (0 : ℝ) • v))) := by
    simpa [foot] using (show ContinuousAt (foot q l w x) 0 by unfold foot; fun_prop).tendsto
  exact hf.eventually h.arrive

private lemma Hit.box_slot (h : Hit q v τ x 0) (hl : l ≠ 0) (hw : w ≠ 0) :
    ∀ᶠ y in 𝓝 x, box q v τ l w x (slot q l w x y) = y := by
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.recover] with y hy
  simp only [id_eq, zero_smul, add_zero] at hy
  simp [box, foot, slot, smul_smul, hl, mul_inv_cancel_left₀ hw, hy]

private lemma continuous_jnorm {f : G → E → F} {a : G} {p : E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (a, p)) (k : ℕ) :
    ContinuousAt (fun a => jnorm k (f a) p) a := by
  induction k generalizing F
  all_goals
    have hw : ContinuousAt (fun a => ‖f a p‖) a :=
      (h.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).norm
  case zero => simp only [jnorm_zero]; exact hw
  case succ k ih _ _ =>
    have hd : ContDiffAt ℝ ∞ (Function.uncurry (fun s : G × E => f s.1)) ((a, p), p) :=
      h.comp ((a, p), p) (f := fun s : (G × E) × E => (s.1.1, s.2)) (by fun_prop)
    simp only [jnorm_succ']
    exact hw.max (ih (hd.fderiv (g := Prod.snd) (by fun_prop) (by simp)))

lemma Hit.continuous_jnorm_box (h : Hit q v τ x 0)
    (hq : ContDiffAt ℝ ∞ q x) {f : E → F} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ContinuousAt (fun p => jnorm k (f ∘ box q v τ l p.2 p.1) 0) (x, w) := by
  refine continuous_jnorm ?_ _
  let c (p : (E × ℝ) × (E × ℝ)) := foot q l p.1.2 p.1.1 p.2
  have hc : ContDiffAt ℝ ∞ c ((x, w), 0) := by unfold c foot; fun_prop
  have ht : ContDiffAt ℝ ∞ τ (c ((x, w), 0)) := by simpa [c, foot] using h.cd
  have hb := hc.fst.add ((ht.comp _ hc).smul (contDiffAt_const (c := v)))
  have hf' : ContDiffAt ℝ ∞ f (box q v τ l w x 0) := by rwa [h.box_zero]
  exact hf'.comp ((x, w), 0) (f := fun p : (E × ℝ) × (E × ℝ) =>
    box q v τ l p.1.2 p.1.1 p.2) hb

end

/-! ### Jets and small displacements -/

variable {b : Budget} {k : ℕ} {A B : Hy ℝ}

section
variable {f : Hy (E → F)} {g : Hy (F → G)} {p : Hy E} {y : Hy F}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.ruMap
    (hf : JetAt b k 1 f p) (hg : JetAt b k A g y) (he : Ev (f p = y)) :
    JetAt b k A (fun z => g (f z)) p :=
  hf.comp_left (hg.congr_point (he.mono Eq.symm)) (.const ..)

/-- Feed a tiny displacement into a function with bounded jets. -/
theorem jitter (hf : JetAt b k A (fun z => f z - y) p) (hg : JetAt b k 1 g y)
    (he : Ev (f p = y)) (ha : A ≲[b] 1) :
    JetAt b k A (fun z => g (f z) - g y) p := by
  refine (PairAt.comp_sub y y (g := fun _ => y) (q := g) (r := g) ?_ ?_).sub_jet
  · exact (PairAt.refl hg).congr_point (he.mono Eq.symm) (.of_forall rfl)
  · refine .mk_same (hf.mono ha) ?_ ?_
    · simpa only [sub_self] using (JetAt.zero (x := p) (F := F))
    · simpa

end

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.ruTimes {s : Hy ℝ} {p : Hy E} {f : Hy (E → F)}
    (hf : JetAt b k A f p) (hs : s * A ≲[b] B) :
    JetAt b k B (fun z => s • f z) p :=
  (hf.const_smul .rfl).mono hs

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.ruVector {v : Hy F} {p : Hy E} {f : Hy (E → ℝ)}
    (hf : JetAt b k A f p) (hv : ‖v‖ ≲[b] 1) :
    JetAt b k A (fun z => f z • v) p :=
  (hf.smul (.const hv) (.const ..)).mono (by aprice [])

theorem uncenter {f : Hy (E → F)} {y : Hy F} {p : Hy E}
    (hf : JetAt b k A (fun z => f z - y) p)
    (hy : ‖y‖ ≲[b] B) (ha : A ≲[b] B) :
    JetAt b k B f p := by
  simpa using (hf.mono ha).add (.const hy)

/-! ### Quantitative straightening -/

/-- Budget for the phase function at one point. -/
structure Regular (b : Budget) (q : Hy (E → ℝ)) (v x : Hy E) : Prop where
  smooth : Ev (ContDiffAt ℝ ∞ q x)
  phase : AllJetAt b 1 q x
  pos : Ev (0 < fderiv ℝ q x v)
  slope : (fderiv ℝ q x v)⁻¹ ≲[b] 1
  speed : ‖v‖ ≲[b] 1
  center : ‖x‖ ≲[b] 1

variable {q : Hy (E → ℝ)} {v x : Hy E} {τ : Hy (E × ℝ → ℝ)}

section
variable {y : Hy E} {s t : Hy ℝ}

private lemma Regular.unitOn (h : Regular b q v x) (hx : Ev (y + t • v = x))
    (s : Hy ℝ) : UnitOn b
      (fderiv ℝ (residual q v) ((y, s), t) ∘L .inr ℝ _ _) := by
  let L : Hy (ℝ →L[ℝ] ℝ) := fderiv ℝ (residual q v) ((y, s), t) ∘L .inr ℝ _ _
  have hp : Ev (L.IsInvertible ∧ ‖L.inverse‖ ≤ |(fderiv ℝ q x v)⁻¹|) := by
    filter_upwards [hx, h.smooth, h.pos] with i hx hd hp
    rw [← hx] at hd hp ⊢
    exact scalar_invert (slope_res hd) hp.ne'
  refine ⟨hp.left, show ‖L.inverse‖ ≲[b] 1 from ?_⟩
  aprice [hp.right, h.slope]

lemma Regular.travel [CompleteSpace E] (h : Regular b q v x)
    (hit : Ev (Hit q v τ y t)) (hx : Ev (y + t • v = x)) (hs : Ev (q x = s))
    (hy : ‖y‖ ≲[b] 1) (ht : t ≲[b] 1) :
    AllJetAt b 1 τ (y, s) := by
  have he : Ev (τ (y, s) = t ∧ ContinuousAt τ (y, s) ∧
      ∀ᶠ z in 𝓝 (y, s), residual q v (z, τ z) = 0) := by
    filter_upwards [hit, hx, hs] with i hh hx hs
    rw [← hs, ← hx]
    exact ⟨hh.time, hh.cd.continuousAt, hh.arrive.mono fun _ e => sub_eq_zero.mpr e⟩
  have hx' : Ev (y + τ (y, s) • v = x) := by
    filter_upwards [he.left, hx] with i e hx; rwa [e]
  have ht' : ‖τ (y, s)‖ ≲[b] 1 := by aprice [he.left, ht]
  intro k
  have hi : JetAt b (k+1) 1 (fun z => z) ((y, s), τ (y, s)) := by
    apply JetAt.id
    simp only [Prod.norm_def]
    aprice [hy, ht', hs, h.phase.val]
  have hj := (hi.fst.fst.add (hi.snd.ruVector h.speed)).ruMap (h.phase _) hx'
  have hj' : JetAt b (k+1) 1 (residual q v) ((y, s), τ (y, s)) := hj.sub hi.fst.snd
  have jm := hj'.implicit (by omega) (h.unitOn hx' _) he.right.left he.right.right
  exact (uncenter jm ht' .rfl).of_le (.of_forall (Nat.le_succ k))

end

/-! ### The conormal budget -/

/-- test path through the center, displacement `l`, optical displacement `w` -/
structure Probe (b : Budget) (k : ℕ) (q : Hy (E → ℝ)) (l w : Hy ℝ) (x : Hy E)
    (X : Hy (G → E)) : Prop where
  through : Ev (X 0 = x)
  mov : JetAt b k l (fun z => X z - x) 0
  shift : JetAt b k w (fun z => q (X z) - q x) 0

/-- conormal bound: all test paths are allowed -/
def Tight (b : Budget) (k : ℕ) (q : Hy (E → ℝ)) (l w : Hy ℝ) (x : Hy E)
    (A : Hy ℝ) (f : Hy (E → F)) : Prop :=
  ∀ ⦃G : Type⦄ [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X : Hy (G → E)}, Probe b k q l w x X → JetAt b k A (f ∘ X) 0

/-- scales and box chosen for measurement -/
structure BoxOK (b : Budget) (q : Hy (E → ℝ)) (v : Hy E) (τ : Hy (E × ℝ → ℝ))
    (l w : Hy ℝ) (x : Hy E) : Prop extends Regular b q v x where
  hit : Ev (Hit q v τ x 0)
  scales : Ev (0 < l ∧ 0 < w)
  thin : w ≲[b] l
  small : l ≲[b] 1

variable {l w : Hy ℝ} {X : Hy (G → E)} {f : Hy (E → F)}

namespace BoxOK

lemma probe [CompleteSpace E] (h : BoxOK b q v τ l w x) (k : ℕ) :
    Probe b k q l w x (box q v τ l w x) := by

  have hj : JetAt b k 1 (fun p : E × ℝ => p) 0 := by
    apply JetAt.id; simp only [norm_zero]; aprice []
  have hv : JetAt b k w (fun p : E × ℝ => w * p.2) 0 :=
    hj.snd.ruTimes (by aprice [])
  have hu : JetAt b k l (fun p : E × ℝ => l • p.1) 0 :=
    hj.fst.ruTimes (by aprice [])
  refine ⟨h.hit.mono fun hh => hh.box_zero, ?_, ?_⟩
  · have hd : JetAt b k l (fun p => foot q l w x p - (x, q x)) 0 := by
      apply (hu.prodMk (hv.mono h.thin)).congr
      exact .of_forall (Eventually.of_forall fun p => by simp [foot])
    have ht := h.travel h.hit (.of_forall (by simp)) (.of_forall rfl) h.center (by aprice []) k
    have hg := jitter hd ht (.of_forall (by simp [foot])) h.small
    apply (hu.add (hg.ruVector h.speed)).congr
    filter_upwards [h.hit] with i hi
    have hi' : τ (x, q x) = 0 := by simpa using hi.time
    exact Eventually.of_forall fun p => by simp [box, foot, hi', add_assoc]
  · exact hv.congr (h.hit.mono fun hh =>
      (hh.box_q l w).mono fun _ he => by simp [he])

lemma path (h : BoxOK b q v τ l w x) (hp : Probe b k q l w x X) :
    JetAt b k 1 X 0 :=
  uncenter hp.mov h.center h.small

private lemma enters (hp : Probe b k q l w x X) :
    JetAt b k 1 (slot q l w x ∘ X) 0 := by
  exact (hp.mov.ruTimes (by aprice [])).prodMk (hp.shift.ruTimes (by aprice []))

/-- To test a conormal bound it suffices to measure in one box. -/
lemma tight_iff [CompleteSpace E] (h : BoxOK b q v τ l w x) :
    Tight b k q l w x A f ↔ JetAt b k A (f ∘ box q v τ l w x) 0 := by
  refine ⟨fun ht => ht (h.probe k), ?_⟩
  intro hj G _ _ X hp
  have he : Ev (slot q l w x (X 0) = 0) :=
    hp.through.mono fun hx => by simp [slot, hx]
  apply ((enters hp).ruMap hj he).congr
  filter_upwards [h.hit, h.scales, hp.through, (h.path hp).cd] with i hi hs hx hc
  have ht : Tendsto X (𝓝 0) (𝓝 x) := hx ▸ hc.continuousAt
  exact (ht.eventually (hi.box_slot hs.1.ne' hs.2.ne')).mono fun _ eq => congrArg f eq.symm

end BoxOK

/-! ### Derivatives -/

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.ruChain
    {p : Hy G} {m : Hy (G → H →L[ℝ] E)} {n : Hy (G → E →L[ℝ] F)}
    (hn : JetAt b k A n p) (hm : JetAt b k B m p) :
    JetAt b k (A * B) (fun z => n z ∘L m z) p :=
  hn.bilinear (ContinuousLinearMap.compL ℝ _ _ _) hm (.const ..)

namespace BoxOK

variable [CompleteSpace E]

/-- Differentiate at the measurement scales. Applied to directions tangent
to the front, the cost only sees `l`, not the thinner scale `w`. -/
lemma derivative (h : BoxOK b q v τ l w x)
    (hf : Tight b (k+1) q l w x A f)
    (hp : Probe b k q l w x X)
    {M : Hy (G → H →L[ℝ] E)}
    (hm : JetAt b k (B * l) M 0)
    (hs : JetAt b k (B * w) (fun z => fderiv ℝ q (X z) ∘L M z) 0) :
    JetAt b k (A * B) (fun z => fderiv ℝ f (X z) ∘L M z) 0 := by
  have hj := h.tight_iff.mp hf
  have hx : Ev ((slot q l w x ∘ X) 0 = 0) :=
    hp.through.mono fun hz => by simp [slot, hz]
  have hg := (enters hp).ruMap hj.fderiv hx

  have hd : JetAt b k B (fun z => (l⁻¹ • M z).prod
      (w⁻¹ • (fderiv ℝ q (X z) ∘L M z))) 0 :=
    ((hm.ruTimes (by aprice [])).prodMk (hs.ruTimes (by aprice []))).map
      (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap
  apply (hg.ruChain hd).congr
  filter_upwards [h.hit, h.scales, hp.through, (h.path hp).cd, hx, (enters hp).cd,
    h.smooth, hj.cd] with i hi sc he hc hx he' hq hj
  have ht : Tendsto X (𝓝 0) (𝓝 x) := he ▸ hc.continuousAt
  have ht' : Tendsto (slot q l w x ∘ X) (𝓝 0) (𝓝 0) := by
    simpa only [hx] using he'.continuousAt.tendsto
  have hr := hi.box_slot sc.1.ne' sc.2.ne'
  have hq1 : ContDiffAt ℝ 1 q x := hq.of_le (by simp)
  filter_upwards [ht.eventually hr.eventually_nhds, ht.eventually (hq1.eventually (by simp)),
    ht'.eventually (hj.eventually (by simp))] with z hz hq' hf'
  have dq := (hq'.differentiableAt (by simp)).hasFDerivAt
  have ds : HasFDerivAt (slot q l w x)
      ((l⁻¹ • ContinuousLinearMap.id ℝ E).prod (w⁻¹ • fderiv ℝ q (X z))) (X z) :=
    (((hasFDerivAt_id _).sub_const x).const_smul _).prodMk ((dq.sub_const _).const_mul _)
  rw [Function.comp_apply] at hf'
  have df := (hf'.differentiableAt (by simp)).hasFDerivAt.comp _ ds
  have de := (df.congr_of_eventuallyEq (f₁ := f)
    (hz.mono fun _ e => congrArg f e.symm)).fderiv
  exact congrArg (fun a => a.comp (M z)) de

lemma diff (h : BoxOK b q v τ l w x) (hf : Tight b (k+1) q l w x A f) :
    Tight b k q l w x (A / w) (fderiv ℝ f) := by
  intro G _ _ X hp
  have hm : JetAt b k (w⁻¹ * l) (fun _ : G => ContinuousLinearMap.id ℝ E) 0 :=
    JetAt.const (by aprice [h.scales, h.thin])
  have hs : JetAt b k (w⁻¹ * w) (fun z => fderiv ℝ q (X z)) 0 :=
    ((h.path hp).ruMap (h.phase.fderiv k) hp.through).mono (by aprice [h.scales])
  exact (h.derivative hf hp hm hs).mono (by aprice [])

end BoxOK

namespace Probe
lemma lower {j : ℕ} (hp : Probe b k q l w x X) (hj : j ≤ k) :
    Probe b j q l w x X :=
  ⟨hp.through, hp.mov.of_le (.of_forall hj), hp.shift.of_le (.of_forall hj)⟩

lemma cd (hp : Probe b k q l w x X) :
    Ev (ContDiffAt ℝ k X 0) := by
  filter_upwards [hp.mov.cd] with i h
  simpa using h.add (contDiffAt_const (c := x))

lemma tends (hp : Probe b k q l w x X) : Ev (Tendsto X (𝓝 0) (𝓝 x)) := by
  filter_upwards [hp.through, hp.cd] with i he hd
  exact he ▸ hd.continuousAt

lemma diff (hp : Probe b (k+1) q l w x X) :
    JetAt b k l (fderiv ℝ X) 0 :=
  hp.mov.fderiv.congr (.of_forall (Eventually.of_forall fun _ => by
    simp only [fderiv_sub_const]))

end Probe

namespace Tight

lemma step (hd : Tight b k q l w x A (fderiv ℝ f))
    (hv : ‖f x‖ ≲[b] A * l)
    (hf : Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)) :
    Tight b (k+1) q l w x (A * l) f := by
  intro G _ _ X hp
  apply ((hd (hp.lower (Nat.le_succ k))).ruChain hp.diff).of_hasFDerivAt

  · exact .trans (.of_ev_eq (hp.through.mono fun he => congrArg (fun z => ‖f z‖) he)) hv
  · filter_upwards [hp.cd, hp.tends, hf] with i hx ht hf
    filter_upwards [hx.eventually (by simp), ht.eventually hf] with z hz h
    exact h.hasFDerivAt.comp z (hz.differentiableAt (by simp)).hasFDerivAt

end Tight

lemma Regular.boxOK [CompleteSpace E] (h : Regular b q v x) (hs : Ev (0 < l ∧ 0 < w))
    (hw : w ≲[b] l) (hl : l ≲[b] 1) :
    ∃ τ : Hy (E × ℝ → ℝ), BoxOK b q v τ l w x := by
  have he : Ev (∃ τ, Hit q v τ x 0) := by
    filter_upwards [h.smooth, h.pos] with i hd hp
    obtain ⟨τ, ht⟩ := exists_hit isCompact_singleton (convex_singleton x)
      (q := q) (v := v) (by simpa using And.intro hd hp)
    exact ⟨τ, ht x 0 (by simp)⟩
  obtain ⟨τ, ht⟩ := ev_exists.mp he
  exact ⟨τ, h, ht, hs, hw, hl⟩

lemma BoxOK.mono_budget {c : Budget} (h : BoxOK b q v τ l w x) (bc : b ≤ c) :
    BoxOK c q v τ l w x :=
  ⟨⟨h.smooth, h.phase.mono_budget bc, h.pos, h.slope.mono bc,
      h.speed.mono bc, h.center.mono bc⟩,
    h.hit, h.scales, h.thin.mono bc, h.small.mono bc⟩

lemma BoxOK.transfer [CompleteSpace E] {c : Budget} {j : ℕ}
    (h : BoxOK b q v τ l w x) (hf : Tight b k q l w x A f)
    (hj : j ≤ k) (bc : b ≤ c) :
    Tight c j q l w x A f :=
  (h.mono_budget bc).tight_iff.mpr
    (((h.tight_iff.mp hf).mono_budget bc).of_le (.of_forall hj))

/-! ### Integrating a variable bound -/

open MeasureTheory

lemma integrate {g : Hy (E × ℝ → F)} {r s : Hy ℝ} (hrs : Ev (r ≤ s))
    (W : Hy (ℝ → ℝ)) (hw : Ev (Continuous W ∧ ∀ t, 0 ≤ W t))
    (hi : (∫ t in r..s, W t) ≲[b] 1)
    (hg : ∀ t : Hy ℝ, Ev (t ∈ Icc r s) →
      Ev (ContDiffAt ℝ k g (x, t)) ∧ JetAt b k (A * W t) (fun y => g (y, t)) x) :
    JetAt b k A (fun y => ∫ t in r..s, g (y, t)) x := by
  obtain ⟨C, hc, _, hh⟩ := jetAt_uniform b (· ∈ Icc r s) (fun _ => k) (fun t => A * W t)
    (fun t y => g (y, t)) (fun _ => x) (fun t ht => (hg t ht).2)
  have hd : Ev (∀ t ∈ Icc r s, ContDiffAt ℝ k g (x,t)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (hg t ht).1
  apply JetAt.of_bound (show C * |A| * (∫ t in r..s, W t) ≲[b] A by aprice [hc, hi])
  filter_upwards [hrs, hw, hh, hd] with i hrs hw hh hd
  simp only [intervalIntegral.integral_of_le hrs, ← integral_Icc_eq_integral_Ioc]
  refine ⟨contDiffAt_setIntegral_compact isCompact_Icc hd (by simp), jnorm_le_iff.mpr fun j hj => ?_⟩
  rw [iteratedFDeriv_setIntegral_compact isCompact_Icc (fun t ht =>
    (hd _ ht).of_le (by exact_mod_cast hj)), ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hw.1.const_mul _).continuousOn.integrableOn_compact isCompact_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply (iteratedFDeriv_le_jnorm hj).trans
  simpa [abs_mul, abs_of_nonneg (hw.2 t), mul_assoc] using (hh t ht).2

/-- clipped width -/
def width (l m : ℝ) (s : ℝ) : ℝ := min l (m + |s|)

section
open intervalIntegral
variable {l m : ℝ}

lemma continuous_width : Continuous (width l m) := by unfold width; fun_prop

lemma width_pos (hl : 0 < l) (hm : 0 < m) (s : ℝ) : 0 < width l m s :=
  lt_min hl (by positivity)

lemma width_le (l m s : ℝ) : width l m s ≤ l := min_le_left _ _

private lemma inv_cost (hm : 0 < m) : ∀ s : ℝ,
    |∫ t in (0 : ℝ)..s, (m + |t|)⁻¹| ≤ m + |s| - Real.log m := by
  have hpos (s : ℝ) (hs : 0 ≤ s) :
      |∫ t in (0 : ℝ)..s, (m + |t|)⁻¹| ≤ m + s - Real.log m := by
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hs (fun _ _ => by positivity))]
    rw [integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (m + t))]
    · simp
      linarith [Real.log_le_sub_one_of_pos (show 0 < m + s by positivity)]
    · rw [uIcc_of_le hs]
      intro t ht
      have := ht.1
      rw [abs_of_nonneg this]
      simpa using ((hasDerivAt_id' t).const_add m).log (by positivity)
    · exact Continuous.intervalIntegrable (by fun_prop (disch := intro; positivity)) ..
  intro s
  rcases le_total 0 s with hs | hs
  · simpa [abs_of_nonneg hs] using hpos s hs
  · have he := integral_comp_neg (a := (0 : ℝ)) (b := s) (fun t => (m + |t|)⁻¹)
    simp only [abs_neg, neg_zero] at he
    rw [he, integral_symm, abs_neg, abs_of_nonpos hs]
    exact hpos _ (neg_nonneg.mpr hs)

private lemma width_cost (hl : 0 < l) (hm : 0 < m) {r s : ℝ} (hrs : r ≤ s) :
    |∫ t in r..s, (width l m t)⁻¹| ≤
      (s-r) * l⁻¹ + ((m + |r| - Real.log m) + (m + |s| - Real.log m)) := by
  have hw : Continuous (fun t => (width l m t)⁻¹) :=
    continuous_width.inv₀ (fun t => (width_pos hl hm t).ne')
  have hc : Continuous (fun t => (m + |t|)⁻¹) := by fun_prop (disch := intro; positivity)
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hrs
    (fun t _ => inv_nonneg.mpr (width_pos hl hm t).le))]
  apply (integral_mono_on hrs (hw.intervalIntegrable ..)
    ((continuous_const (y := l⁻¹)).add hc |>.intervalIntegrable ..) ?_).trans
  · simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable ..),
      intervalIntegral.integral_const, smul_eq_mul,
      ← integral_add_adjacent_intervals (hc.intervalIntegrable r 0) (hc.intervalIntegrable 0 s),
      integral_symm]
    exact add_le_add le_rfl (add_le_add ((neg_le_abs _).trans (inv_cost hm r))
      ((le_abs_self _).trans (inv_cost hm s)))
  · intro t _
    unfold width
    cases min_cases l (m + |t|) <;> rename_i h <;> rw [h.1] <;> simp <;> positivity

end

/-! ### Retarded rays

We integrate over parameters `t ∈ [d, 0]`, along `x + t • v`.
The amplitude has conormal bounds all along that segment, but
estimating the differentiated integral term-by-term could lose powers.
We expose the cancellation by changing variable to `s`, the level
of `q` along the segment.
-/

section
open intervalIntegral
omit [NormedSpace ℝ E]

private lemma cuff {r : E → ℝ} {P : E × ℝ → Prop} {x : E}
    (hr : ContinuousAt r x) (hp : ∀ᶠ p in 𝓝 (x, r x), P p) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ uIcc (r x) (r y), P (y, s) := by
  obtain ⟨U, hu, V, hv, hs⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨a, c, ha, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  filter_upwards [hu, hr.eventually (isOpen_Ioo.mem_nhds ha)] with y hy hy'
  intro s ht
  exact hs ⟨hy, hsub (ordConnected_Ioo.uIcc_subset ha hy' ht)⟩

private lemma freeze {x : E} {r z : E → ℝ} {g : E × ℝ → F}
    (hr : ContinuousAt r x) (hz : ContinuousAt z x)
    (hg : ∀ s ∈ uIcc (r x) (z x), ∀ᶠ p in 𝓝 (x, s), ContinuousAt g p)
    (he : g =ᶠ[𝓝 (x, r x)] 0) :
    ∀ᶠ y in 𝓝 x, (∫ s in r y..z y, g (y, s)) =
      (∫ s in r x..z x, g (y, s)) + ∫ s in z x..z y, g (y, s) := by
  filter_upwards [isCompact_uIcc.eventually_forall_of_forall_eventually
    (P := fun y s => ContinuousAt g (y, s)) hg, cuff hr he,
    cuff hr (hg _ left_mem_uIcc), cuff hz (hg _ right_mem_uIcc)] with y hm he hl hu
  rw [uIcc_comm] at he hl
  have h {a c : ℝ} (hc : ∀ s ∈ uIcc a c, ContinuousAt g (y, s)) :
      IntervalIntegrable (fun s => g (y, s)) volume a c :=
    ContinuousOn.intervalIntegrable (fun s hs =>
      ((hc s hs).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
  have h0 : (∫ s in r y..r x, g (y, s)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) he]
    simp
  rw [integral_add_adjacent_intervals (h hm) (h hu),
      ← integral_add_adjacent_intervals (h hl) ((h hm).trans (h hu)), h0, zero_add]

end

private def jac (q : E → ℝ) (v z : E) : ℝ := (fderiv ℝ q z v)⁻¹

private def density (q : E → ℝ) (v : E) (τ : E × ℝ → ℝ)
    (g : E × ℝ → F) (p : E × ℝ) : F :=
  jac q v (p.1 + τ p • v) • g (p.1, τ p)

structure Ray (q : E → ℝ) (v x : E) (d : ℝ) (τ : E × ℝ → ℝ) : Prop where
  range : d ≤ 0
  cd (t : ℝ) : t ∈ Icc d 0 → ContDiffAt ℝ ∞ q (x + t • v)
  pos (t : ℝ) : t ∈ Icc d 0 → 0 < fderiv ℝ q (x + t • v) v
  hit (t : ℝ) : t ∈ Icc d 0 → Hit q v τ x t

namespace Ray
open intervalIntegral
variable {q : E → ℝ} {v x : E} {d : ℝ} {τ : E × ℝ → ℝ} (h : Ray q v x d τ)
include h

private lemma deriv (t : ℝ) (ht : t ∈ Icc d 0) :
    HasDerivAt (fun t : ℝ => q (x + t • v)) (fderiv ℝ q (x + t • v) v) t :=
  flight_hasDerivAt ((h.cd t ht).differentiableAt (by simp))

private lemma cont : ContinuousOn (fun t : ℝ => q (x + t • v)) (Icc d 0) :=
  fun t ht => (h.deriv t ht).continuousAt.continuousWithinAt

private lemma order : q (x + d • v) ≤ q x := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc d (0:ℝ)) h.cont (fun t ht => by
    have hm := interior_subset ht
    rw [(h.deriv t hm).deriv]; exact h.pos t hm)
  simpa using hm.monotoneOn (left_mem_Icc.mpr h.range) (right_mem_Icc.mpr h.range) h.range

private lemma span : Icc (q (x + d • v)) (q x) ⊆ (fun t : ℝ => q (x+t • v)) '' Icc d 0 := by
  simpa using intermediate_value_Icc h.range h.cont

variable {g : E × ℝ → F} (hg : ∀ t ∈ Icc d 0, ContDiffAt ℝ ∞ g (x, t))
include hg

private lemma cd_density (t : ℝ) (ht : t ∈ Icc d 0) :
    ContDiffAt ℝ ∞ (density q v τ g) (x, q (x + t • v)) := by
  have ht' := h.hit t ht
  have hd : ContDiffAt ℝ ∞ (jac q v) (x + t • v) :=
    (((h.cd t ht).fderiv_right (by simp)).clm_apply contDiffAt_const).inv (h.pos t ht).ne'
  apply ContDiffAt.smul
  · exact ContDiffAt.comp _ (g := jac q v) (by simpa [ht'.time] using hd)
      (contDiffAt_fst.add (ht'.cd.smul contDiffAt_const))
  · exact ContDiffAt.comp _ (g := g) (by simpa [ht'.time] using hg t ht)
      (contDiffAt_fst.prodMk ht'.cd)

private lemma retime :
    ∀ᶠ y in 𝓝 x, (∫ t in d..0, g (y, t)) =
      ∫ s in q (y + d • v)..q y, density q v τ g (y, s) := by
  let P (y : E) (t : ℝ) :=
    ContDiffAt ℝ 1 q (y + t • v) ∧
    ContinuousAt (density q v τ g) (y, q (y + t • v)) ∧
    fderiv ℝ q (y + t • v) v ≠ 0 ∧
    τ (y, q (y + t • v)) = t
  have hu : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc d 0, P y t := by
    rw [uIcc_of_le h.range]
    refine isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht => ?_)
    have cp : ContinuousAt (fun p : E × ℝ => p.1 + p.2 • v) (x, t) := by fun_prop
    have cq : ContDiffAt ℝ 1 q (x + t • v) := (h.cd t ht).of_le (by simp)
    have cd := (cq.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := v))
    have cs := continuousAt_fst.prodMk (cq.continuousAt.comp (f := fun p : E × ℝ => p.1 + p.2 • v) cp)
    filter_upwards [cp.eventually (cq.eventually (by simp)),
      cs.eventually (((h.cd_density hg t ht).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)),
      cp.eventually (cd.eventually_ne (h.pos t ht).ne'), (h.hit t ht).recover] with z a b c d
    exact ⟨a, b.continuousAt, c, d⟩
  filter_upwards [hu] with y hy
  have he := integral_deriv_smul_comp' (g := fun s => density q v τ g (y, s))
    (fun t ht => flight_hasDerivAt ((hy t ht).1.differentiableAt (by simp)))
    (fun t ht => ((((hy t ht).1.continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).comp (f := fun t : ℝ => y + t • v) (by fun_prop)).continuousWithinAt)
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact ((hy t ht).2.1.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
  simp only [zero_smul, add_zero] at he
  rw [← he]
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp [density, jac, (hy t ht).2.2.2, smul_smul, (hy t ht).2.2.1]

private lemma split (he : g =ᶠ[𝓝 (x, d)] 0) :
    ∀ᶠ y in 𝓝 x, (∫ t in d..0, g (y, t)) =
      (∫ s in q (x + d • v)..q x, density q v τ g (y, s)) +
        (q y - q x) • ∫ u in (0:ℝ)..1, density q v τ g (y, (q y - q x) * u + q x) := by
  have hr := left_mem_Icc.mpr h.range
  have hz : ContinuousAt q x := by simpa using (h.cd _ (right_mem_Icc.mpr h.range)).continuousAt
  have ht := h.hit d hr
  have hd : Tendsto (fun p => (p.1, τ p)) (𝓝 (x, q (x + d • v))) (𝓝 (x, d)) := by
    simpa only [ht.time] using (continuousAt_fst.prodMk ht.cd.continuousAt).tendsto
  have hfreeze := freeze (g := density q v τ g)
    ((h.cd d hr).continuousAt.comp (f := fun y => y + d • v) (by fun_prop)) hz
    (by
      rw [Function.comp_apply, uIcc_of_le h.order]
      intro s hs
      obtain ⟨t, ht, rfl⟩ := h.span hs
      have hc := (h.cd_density hg t ht).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)
      exact (hc.eventually (by simp)).mono fun _ h => h.continuousAt)
    ((hd.eventually he).mono fun _ e => by simp [density, e])
  filter_upwards [h.retime hg, hfreeze] with y e he
  rw [smul_integral_comp_mul_add (fun s => density q v τ g (y, s)), e]
  simpa using he

end Ray

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.ruInv {g : Hy (E → ℝ)} (hg : JetAt b k 1 g x)
    (hne : Ev (g x ≠ 0)) (hb : (g x)⁻¹ ≲[b] 1) :
    JetAt b k 1 (fun z => (g z)⁻¹) x := by
  have h : JetAt b k 1 (fun z => (g x)⁻¹ * g z) x := hg.ruTimes (by aprice [hb])
  have hi : JetAt b k 1 (fun u : ℝ => u⁻¹) 1 :=
    JetAt.of_compact (isCompact_singleton (x := (1 : ℝ)))
      (by rintro _ rfl; fun_prop (disch := simp)) (.of_forall rfl)
  apply ((h.ruMap hi (hne.mono inv_mul_cancel₀)).ruTimes (s := (g x)⁻¹)
    (by aprice [hb])).congr
  exact hne.mono fun hn => Eventually.of_forall fun z => by
    simp only [smul_eq_mul, mul_inv, inv_inv, inv_mul_cancel_left₀ hn]

private lemma Regular.turn (h : Regular b q v x) (k : ℕ) :
    JetAt b k 1 (fun z => fderiv ℝ q z v) x :=
  ((h.phase.fderiv k).clm_apply (.const h.speed) (.const ..)).mono (by aprice [])

private lemma Regular.jacobian (h : Regular b q v x) (k : ℕ) :
    JetAt b k 1 (jac q v) x :=
  (h.turn k).ruInv (h.pos.mono fun hp => hp.ne') h.slope

/-- scales with affordable width integral -/
structure Trim (b : Budget) (l m : Hy ℝ) : Prop where
  both : Ev (0 < m ∧ m ≤ l)
  small : l ≲[b] 1
  log : Real.log m ≲[b] 1

structure Line (b : Budget) (q : Hy (E → ℝ)) (v x : Hy E)
    (l m d : Hy ℝ) : Prop extends Trim b l m where
  neg : Ev (d < 0)
  len : d ≲[b] l
  reg (t : Hy ℝ) : Ev (t ∈ Icc d 0) → Regular b q v (x + t • v)

variable {m d : Hy ℝ}

namespace Trim
variable (h : Trim b l m)
include h

lemma pos : Ev (0 < l) := h.both.mono fun h => h.1.trans_le h.2

lemma bounds (s : Hy ℝ) : Ev (m ≤ width l m s ∧ width l m s ≤ l) :=
  h.both.mono fun h => ⟨le_min h.2 (le_add_of_nonneg_right (abs_nonneg _)), width_le ..⟩

lemma positive (s : Hy ℝ) : Ev (0 < width l m s) :=
  h.both.mono fun h => width_pos (h.1.trans_le h.2) h.1 s

lemma thin (s : Hy ℝ) : width l m s ≲[b] l := by aprice [h.positive s, h.bounds s]

end Trim

namespace Line
variable (h : Line b q v x l m d)
include h

lemma low : Ev (d ∈ Icc d 0) := h.neg.mono fun h => ⟨le_rfl, h.le⟩
lemma high : Ev ((0 : ℝ) ∈ Icc d 0) := h.neg.mono fun h => ⟨h.le, le_rfl⟩

lemma base : Regular b q v x := by simpa using h.reg 0 h.high

lemma age {t : Hy ℝ} (ht : Ev (t ∈ Icc d 0)) : t ≲[b] 1 := by
  have hu : Ev (|t| ≤ |d|) := ht.mono fun e => by
    simpa [abs_of_nonpos e.2, abs_of_nonpos (e.1.trans e.2)] using neg_le_neg e.1
  aprice [hu, h.len, h.small]

private lemma ray [CompleteSpace E] :
    ∃ τ : Hy (E × ℝ → ℝ), Ev (Ray q v x d τ) := by
  have hall : Ev (∀ t ∈ Icc d 0, ContDiffAt ℝ ∞ q (x+t • v) ∧
      0 < fderiv ℝ q (x+t • v) v) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      (h.reg t ht).smooth.and (h.reg t ht).pos
  apply ev_exists.mp
  filter_upwards [hall, h.neg] with i hall hd
  have hc : Convex ℝ ((fun t : ℝ => x + t • v) '' Icc d 0) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a c ha hc he
    refine ⟨_, convex_Icc _ _ hs ht ha hc he, ?_⟩
    simp only [smul_eq_mul, smul_add, add_add_add_comm (a • x) _ (c • x), ← add_smul, he,
      smul_smul, one_smul]
  obtain ⟨τ, hit⟩ := exists_hit (q := q) (v := v)
    (isCompact_Icc.image (by fun_prop)) hc (by rintro _ ⟨t, ht, rfl⟩; exact hall t ht)
  exact ⟨τ, hd.le, fun t ht => (hall t ht).1, fun t ht => (hall t ht).2,
    fun t ht => hit x t ⟨t, ht, rfl⟩⟩

private lemma cost (hr : Ev (Ray q v x d τ)) :
    (∫ s in q (x+d • v)..q x, (width l m s)⁻¹) ≲[b] 1 := by
  have hmvt : Ev (∃ t ∈ Icc d 0,
      q x - q (x+d • v) = fderiv ℝ q (x+t • v) v * (-d)) := by
    filter_upwards [hr, h.neg] with i hr hd
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ hd hr.cont
      (fun t ht => hr.deriv t (Ioo_subset_Icc_self ht))
    exact ⟨t, Ioo_subset_Icc_self ht, by simpa using
      ((eq_div_iff (sub_ne_zero.mpr hd.ne')).mp he).symm⟩
  obtain ⟨t, ht⟩ := ev_exists.mp hmvt
  have bound := (h.pos.and (h.both.and hr)).mono fun e =>
    width_cost e.1 e.2.1.1 e.2.2.order
  aprice [bound, ht.right, h.len, h.small, h.log, h.both,
    ((h.reg t ht.left).turn 0).val, h.base.phase.val, (h.reg d h.low).phase.val]

end Line

structure Pay (b : Budget) (k : ℕ) (q : Hy (E → ℝ)) (v x : Hy E)
    (l m d A : Hy ℝ) (g : Hy (E × ℝ → F)) : Prop where
  smooth : Ev (∀ t ∈ Icc d 0, ContDiffAt ℝ ∞ g (x,t))
  bottom : Ev (g =ᶠ[𝓝 (x, d)] 0)
  budget {t : Hy ℝ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Hy (G → E × ℝ)} (ht : Ev (t ∈ Icc d 0)) (hj : JetAt b k 1 P 0)
    (he : Ev (P 0 = (x,t)))
    (hp : Probe b k q l (width l m (q (x+t • v))) (x+t • v)
      (fun z => (P z).1 + (P z).2 • v)) :
    JetAt b k (A / width l m (q (x+t • v))) (g ∘ P) 0

section
variable [CompleteSpace E] {g : Hy (E × ℝ → F)}
    (h : Line b q v x l m d)
    (hg : Pay b k q v x l m d A g) (hr : Ev (Ray q v x d τ))
    (hp : Probe b k q l (width l m (q x)) x X)
include h hg hr hp

private lemma head {s : Hy ℝ} (hs : Ev (s ∈ Icc (q (x + d • v)) (q x)))
    {S : Hy (G → ℝ)} (he : Ev (S 0 = s))
    (hj : JetAt b k (width l m s) (fun z => S z - s) 0) :
    Ev (ContDiffAt ℝ k (density q v τ g) (x,s)) ∧
    JetAt b k (A / width l m s) (fun z => density q v τ g (X z, S z)) 0 := by
  obtain ⟨t, ht⟩ := ev_exists.mp (show Ev (∃ t ∈ Icc d 0, q (x+t • v) = s)
    from (hr.and hs).mono fun h => h.1.span h.2)
  constructor
  · filter_upwards [hr, hg.smooth, ht] with i hr hg ht
    rw [← ht.2]
    exact (hr.cd_density hg t ht.1).of_le (by exact_mod_cast le_top)
  have hu := h.reg t ht.left
  have hit : Ev (Hit q v τ x t) := (hr.and ht.left).mono fun h => h.1.hit t h.2
  have time : Ev (τ (x,s) = t) := by
    filter_upwards [hit, ht] with i hh ht; rw [← ht.2]; exact hh.time
  have travel := hu.travel hit (.of_forall rfl) ht.right h.base.center (h.age ht.left) k
  have hb : JetAt b k l (fun z => (X z, S z) - (x,s)) 0 :=
    hp.mov.prodMk (hj.mono (h.thin s))
  have root : Ev ((X 0, S 0) = (x,s)) :=
    (hp.through.and he).mono fun h => Prod.ext h.1 h.2
  let T : Hy (G → ℝ) := fun z => τ (X z, S z)
  have jT : JetAt b k l (fun z => T z - t) 0 := by
    apply (jitter hb travel root h.small).congr
    exact time.mono fun e => by rw [e]
  have jP := (uncenter hp.mov h.base.center h.small).prodMk
    (uncenter jT (show ‖t‖ ≲[b] 1 by aprice [h.age ht.left]) h.small)
  have eP : Ev ((X 0, T 0) = (x, t)) :=
    (root.and time).mono fun e => Prod.ext (by simpa using congrArg Prod.fst e.1) ((congrArg τ e.1).trans e.2)
  have wEq : Ev (width l m (q (x+t • v)) = width l m s) :=
    ht.right.mono fun e => congrArg _ e
  have pP : Probe b k q l (width l m (q (x+t • v))) (x+t • v)
      (fun z => X z + T z • v) := by
    refine ⟨eP.mono fun e => congrArg (fun p => p.1 + p.2 • v) e, ?_, ?_⟩
    · apply (hp.mov.add (jT.ruVector h.base.speed)).congr
      exact .of_forall (Eventually.of_forall fun z => by simp only [sub_smul]; abel)
    · apply (hj.mono (by aprice [wEq])).congr
      filter_upwards [hb.cd, hit, root, ht] with i hc hh er ht
      have htend : Tendsto (fun z => (X z, S z)) (𝓝 0) (𝓝 (x, q (x+t • v))) := by
        rw [ht.2]
        simpa only [sub_add_cancel, er] using (hc.continuousAt.tendsto.add
          (tendsto_const_nhds (x := (x,s))))
      exact (htend.eventually hh.arrive).mono fun _ e => congrArg₂ _ e ht.2
  have jG := hg.budget ht.left jP eP pP
  have jJ := (uncenter pP.mov hu.center h.small).ruMap (hu.jacobian k) pP.through
  exact (jJ.smul jG (.const ..)).mono (by aprice [wEq])

private lemma body :
    JetAt b k A (fun z =>
      ∫ s in q (x+d • v)..q x, density q v τ g (X z, s)) 0 := by
  refine integrate (hr.mono fun h => h.order) (fun s => (width l m s)⁻¹) ?_
    (h.cost hr) (g := fun p => density q v τ g (X p.1, p.2)) ?_
  · filter_upwards [h.pos, h.both.left] with i hl hm
    exact ⟨continuous_width.inv₀ (fun s => (width_pos hl hm s).ne'),
      fun s => inv_nonneg.mpr (width_pos hl hm s).le⟩
  · intro s hs
    obtain ⟨hd, j⟩ := head h hg hr hp hs (S := fun _ => s) (.of_forall rfl)
      (by simp only [sub_self]; exact .zero)
    refine ⟨?_, j.mono (by aprice [])⟩
    filter_upwards [hd, hp.cd, hp.through] with i hd hc he
    exact ContDiffAt.comp _ (g := density q v τ g) (f := fun p : G × ℝ => (X p.1, p.2))
      (by simpa [he]) (by fun_prop)

private lemma tip :
    JetAt b k (A / width l m (q x)) (fun z =>
      ∫ u in (0:ℝ)..1, density q v τ g (X z, (q (X z) - q x) * u + q x)) 0 := by
  let S : Hy (G × ℝ → ℝ) := fun p => (q (X p.1) - q x) * p.2 + q x
  refine integrate (.of_forall zero_le_one) (fun _ => 1)
    (.of_forall ⟨continuous_const, fun _ => zero_le_one⟩)
    (by simp; aprice []) (g := fun p => density q v τ g (X p.1, S p)) ?_
  intro u hu
  have hu' : Ev (0 ≤ u ∧ u ≤ 1) := hu
  have he : Ev (S (0, u) = q x) := hp.through.mono fun h => by simp [S, h]
  have jS : JetAt b k (width l m (q x)) (fun z => S (z,u) - q x) 0 := by
    simpa [S] using hp.shift.ruVector (show ‖u‖ ≲[b] 1 by aprice [hu'])
  obtain ⟨hd, j⟩ := head h hg hr hp (hr.mono fun h => right_mem_Icc.mpr h.order)
    (S := fun z => S (z,u)) he jS
  refine ⟨?_, j.mono (by aprice [])⟩
  filter_upwards [hd, hp.cd, hp.through, hp.shift.cd, he] with i hd hc hh hs he
  exact ContDiffAt.comp _ (g := density q v τ g) (f := fun p : G × ℝ => (X p.1, S p))
    (by simpa [hh, he]) ((hc.comp (0,u) (f := Prod.fst) contDiffAt_fst).prodMk
      (((hs.comp (0,u) (f := Prod.fst) contDiffAt_fst).mul contDiffAt_snd).add contDiffAt_const))

omit hr hp in
/-- Conormal estimate for a retarded ray. -/
lemma Line.paid :
    Tight b k q l (width l m (q x)) x A (fun y => ∫ t in d..0, g (y,t)) := by
  obtain ⟨τ, hr⟩ := h.ray
  intro G _ _ X hp
  have hj := hp.shift.smul (tip h hg hr hp) (.const ..)
  apply ((body h hg hr hp).add (hj.mono (by aprice []))).congr
  filter_upwards [hr, hg.smooth, hg.bottom, hp.tends] with i hr hg he ht
  exact ht.eventually (hr.split hg he)

end

/-! ### The endpoint and derivative cancellation

For inputs with a leading derivative, subtract a total derivative
before estimating. The singular endpoint it produces has the
conormal estimate required at the top of the ray.
-/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.ruApply {M : Hy (E → F →L[ℝ] G)}
    (hM : JetAt b k 1 M x) (hf : JetAt b k A f x) :
    JetAt b k A (fun z => M z (f z)) x :=
  (hM.clm_apply hf (.const ..)).mono (by aprice [])

lemma Tight.mono (hf : Tight b k q l w x A f) (hab : A ≲[b] B) :
    Tight b k q l w x B f := by
  intro G _ _ X hp
  exact (hf hp).mono hab

section

open ContinuousLinearMap (smulRightL)

private def normal (q : E → ℝ) (v y : E) : E →L[ℝ] ℝ :=
  jac q v y • fderiv ℝ q y

private def tan (q : E → ℝ) (v y : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - smulRightL ℝ E E (normal q v y) v

private lemma Regular.normalJet (h : Regular b q v x) (k : ℕ) :
    JetAt b k 1 (normal q v) x :=
  ((h.jacobian k).smul (h.phase.fderiv k) (.const ..)).mono (by aprice [])

private lemma normal_cd {q : E → ℝ} {v x : E}
    (hc : ContDiffAt ℝ ∞ q x) (hne : fderiv ℝ q x v ≠ 0) :
    ContDiffAt ℝ ∞ (normal q v) x := by
  have h := hc.fderiv_right (m := ∞) (by simp)
  exact ((h.clm_apply contDiffAt_const).inv hne).smul h

private lemma BoxOK.skew [CompleteSpace E] (h : BoxOK b q v τ l w x)
    (hf : Tight b (k+1) q l w x A f) (hp : Probe b k q l w x X) :
    JetAt b k (A * l⁻¹) (fun z => fderiv ℝ f (X z) ∘L tan q v (X z)) 0 := by
  apply h.derivative hf hp
  · have jt : JetAt b k 1 (tan q v) x :=
      (JetAt.const (by aprice [])).sub
        (((h.normalJet k).map (smulRightL ℝ E E)).ruApply (.const h.speed))
    exact ((h.path hp).ruMap jt hp.through).mono (by aprice [h.scales])
  · apply JetAt.zero.congr
    filter_upwards [hp.tends, h.smooth, h.pos] with i ht hc hpos
    have hd := (hc.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := v))
    filter_upwards [ht.eventually (hd.eventually_ne hpos.ne')] with z hn
    ext e
    simp [tan, normal, jac]
    field_simp
    ring

private lemma decomp {q : E → ℝ} {v x : E} (L : E →L[ℝ] F) :
    L ∘L tan q v x =
      L - smulRightL ℝ E F (normal q v x) (L v) := by
  ext e
  simp [tan]

end

section

def aim (v : E) (p : E × ℝ) : E := p.1 + p.2 • v

def load (v : E) (K : E × ℝ → F →L[ℝ] H) (f : E → F) (p : E × ℝ) : H :=
  K p (f (aim v p))

private def fee (v : E) (N : E × ℝ → G →L[ℝ] H) (g : E → G) (p : E × ℝ) : H :=
  fderiv ℝ N p (0,1) (g (aim v p)) + N p (fderiv ℝ g (aim v p) v)

variable {v x : E} {N : E × ℝ → G →L[ℝ] H} {g : E → G}

private lemma fee_deriv {t : ℝ}
    (hn : DifferentiableAt ℝ N (x,t))
    (hg : DifferentiableAt ℝ g (x + t • v)) :
    HasDerivAt (fun t => load v N g (x,t)) (fee v N g (x,t)) t := by
  have dn : HasDerivAt (fun t => (x,t)) (0,1) t := by
    exact ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)).hasDerivAt
  have dg : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact (hn.hasFDerivAt.comp_hasDerivAt _ dn).clm_apply
    (hg.hasFDerivAt.comp_hasDerivAt _ dg)

private lemma fee_cd {p : E × ℝ}
    (hn : ContDiffAt ℝ ∞ N p) (hg : ContDiffAt ℝ ∞ g (aim v p)) :
    ContDiffAt ℝ ∞ (fee v N g) p := by
  have ha : ContDiffAt ℝ ∞ (aim v) p := by unfold aim; fun_prop
  exact (((hn.fderiv_right (by simp)).clm_apply contDiffAt_const).clm_apply
    (hg.comp _ ha)).add (hn.clm_apply
      (((hg.fderiv_right (by simp)).comp _ ha).clm_apply contDiffAt_const))

private lemma fee_zero {d : ℝ} (he : g =ᶠ[𝓝 (x + d • v)] 0) :
    fee v N g =ᶠ[𝓝 (x,d)] 0 := by
  have ha : ContinuousAt (aim v) (x,d) := by unfold aim; fun_prop
  filter_upwards [ha.eventually he, ha.eventually (he.fderiv (𝕜 := ℝ))] with p h h'
  simp [fee, h, h']

private lemma ibp [CompleteSpace H] {d : ℝ} (hd : d ≤ 0)
    {J : E × ℝ → H} (hj : ∀ t ∈ Icc d 0, ContDiffAt ℝ ∞ J (x,t))
    (hn : ∀ t ∈ Icc d 0, ContDiffAt ℝ ∞ N (x,t))
    (hg : ∀ t ∈ Icc d 0, ContDiffAt ℝ ∞ g (aim v (x,t)))
    (he : g =ᶠ[𝓝 (x + d • v)] 0) :
    ∀ᶠ y in 𝓝 x, (∫ t in d..0, J (y,t)) =
      (∫ t in d..0, (J - fee v N g) (y,t)) + N (y,0) (g y) := by
  have hu : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc d 0, ContinuousAt J (y,t) ∧
      ContinuousAt (fee v N g) (y,t) ∧
      HasDerivAt (fun t => load v N g (y,t)) (fee v N g (y,t)) t := by
    rw [uIcc_of_le hd]
    refine isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht => ?_)
    have h1 : 1 ≤ (∞ : ℕ∞ω) := by simp
    have ha : ContinuousAt (aim v) (x,t) := by unfold aim; fun_prop
    filter_upwards [((hj _ ht).of_le h1).eventually (by simp),
      ((fee_cd (hn _ ht) (hg _ ht)).of_le h1).eventually (by simp),
      ((hn _ ht).of_le h1).eventually (by simp),
      ha.eventually (((hg _ ht).of_le h1).eventually (by simp))] with p c e n g
    exact ⟨c.continuousAt, e.continuousAt,
      fee_deriv (n.differentiableAt (by simp)) (g.differentiableAt (by simp))⟩
  filter_upwards [hu, (tendsto_id.add tendsto_const_nhds).eventually he] with y hy he
  have hi {f : E × ℝ → H} (hc : ∀ t ∈ uIcc d 0, ContinuousAt f (y,t)) :
      IntervalIntegrable (fun t => f (y,t)) volume d 0 :=
    ContinuousOn.intervalIntegrable (fun t ht =>
      ((hc _ ht).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
  have hi' := hi fun t ht => (hy _ ht).2.1
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hi fun t ht => (hy _ ht).1) hi',
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => (hy _ ht).2.2) hi']
  simp only [id_eq] at he
  simp [load, aim, he]

end

/-- qualitative hypotheses on lag field -/
structure Tail (v x : Hy E) (d : Hy ℝ) (f : Hy (E → F)) : Prop where
  smooth : Ev (∀ t ∈ Icc d 0, ContDiffAt ℝ ∞ f (x+t • v))
  bottom : Ev (f =ᶠ[𝓝 (x + d • v)] 0)

/-- price for a smooth coefficient -/
structure Coat (b : Budget) (k : ℕ) (f : Hy (E → F)) (x : Hy E) : Prop where
  smooth : Ev (ContDiffAt ℝ ∞ f x)
  jet : JetAt b k 1 f x

def Coated (b : Budget) (k : ℕ) (x : Hy E) (d : Hy ℝ) (K : Hy (E × ℝ → F)) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ Icc d 0) → Coat b k K (x,t)

lemma Coated.smooth {K : Hy (E × ℝ → F)} (h : Coated b k x d K) :
    Ev (∀ t ∈ Icc d 0, ContDiffAt ℝ ∞ K (x,t)) :=
  ev_forall.mpr fun t => ev_imp.mpr fun ht => (h t ht).smooth

def lag (v : E) (d : ℝ) (K : E × ℝ → F →L[ℝ] H) (f : E → F) (y : E) : H :=
  ∫ t in d..0, K (y,t) (f (y+t • v))

variable {K : Hy (E × ℝ → F →L[ℝ] H)}

private lemma Tail.load_smooth (hf : Tail v x d f) (hk : Coated b k x d K) :
    Ev (∀ t ∈ Icc d 0, ContDiffAt ℝ ∞ (load v K f) (x,t)) := by
  filter_upwards [hf.smooth, hk.smooth] with i hf hk
  intro t ht
  exact (hk t ht).clm_apply ((hf t ht).comp _ (f := aim v) (by unfold aim; fun_prop))

private lemma Tail.load_bottom (hf : Tail v x d f) :
    Ev (load v K f =ᶠ[𝓝 (x,d)] 0) := by
  filter_upwards [hf.bottom] with i hf
  have ha : ContinuousAt (aim v) (x,d) := by unfold aim; fun_prop
  filter_upwards [ha.eventually hf] with p h
  simp [load, h]

abbrev Low (b : Budget) (k : ℕ) (q : Hy (E → ℝ)) (l m : Hy ℝ)
    (x : Hy E) (A : Hy ℝ) (f : Hy (E → F)) : Prop :=
  Tight b k q l (width l m (q x)) x A f

abbrev Mid (b : Budget) (k : ℕ) (q : Hy (E → ℝ)) (l m : Hy ℝ)
    (x : Hy E) (A : Hy ℝ) (f : Hy (E → F)) : Prop :=
  Low b k q l m x (A / width l m (q x)) f

lemma Line.save [CompleteSpace E] (h : Line b q v x l m d)
    (hk : Coated b k x d K) (hf : Tail v x d f)
    (hj : ∀ t : Hy ℝ, Ev (t ∈ Icc d 0) → Mid b k q l m (x+t • v) A f) :
    Low b k q l m x A (lag v d K f) := by
  refine h.paid (g := load v K f) ⟨hf.load_smooth hk, hf.load_bottom, ?_⟩
  intro t G _ _ P ht jp e p
  exact (jp.ruMap (hk t ht).jet e).ruApply (hj t ht p)

/-- Input decomposition for a field whose most singular part is differentiated. -/
structure Spike (b : Budget) (k : ℕ) (q : Hy (E → ℝ)) (l m : Hy ℝ)
    (x : Hy E) (A : Hy ℝ) (f : Hy (E → F)) (g : Hy (E → G))
    (M : Hy (E → (E →L[ℝ] G) →L[ℝ] F)) : Prop where
  coat : Coat b (k+1) M x
  potential : Mid b (k+1) q l m x A g
  remainder : Mid b k q l m x (A/l) (fun y => f y - M y (fderiv ℝ g y))

lemma Trim.box [CompleteSpace E] (h : Trim b l m) (hr : Regular b q v x) :
    ∃ τ : Hy (E × ℝ → ℝ), BoxOK b q v τ l (width l m (q x)) x :=
  hr.boxOK (h.pos.and (h.positive _)) (h.thin _) h.small

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.ruDrop (hf : JetAt b (k+1) A f x) :
    JetAt b k A f x := hf.of_le (.of_forall (Nat.le_succ k))

lemma BoxOK.lower [CompleteSpace E] (h : BoxOK b q v τ l w x)
    (hf : Tight b (k+1) q l w x A f) : Tight b k q l w x A f :=
  h.transfer hf (Nat.le_succ k) le_rfl

variable {g : Hy (E → G)} {M : Hy (E → (E →L[ℝ] G) →L[ℝ] F)}

open ContinuousLinearMap (smulRightL)

private def edge (q : E → ℝ) (v : E) (K : E × ℝ → F →L[ℝ] H)
    (M : E → (E →L[ℝ] G) →L[ℝ] F) (p : E × ℝ) : G →L[ℝ] H :=
  K p ∘L M (aim v p) ∘L smulRightL ℝ E G (normal q v (aim v p))

section
variable (h : Line b q v x l m d)
    (hk : Coated b (k+1) x d K)
    (hs : ∀ t : Hy ℝ, Ev (t ∈ Icc d 0) → Spike b k q l m (x+t • v) A f g M)
include h hk hs

private lemma edge_ok : Coated b (k+1) x d (edge q v K M) := by
  intro t ht
  have hm := (hs t ht).coat
  have hr := h.reg t ht
  constructor
  · filter_upwards [hm.smooth, (hk t ht).smooth, hr.smooth, hr.pos] with i hm hk hc hp
    have ha : ContDiffAt ℝ ∞ (aim v) (x,t) := by unfold aim; fun_prop
    exact hk.clm_comp ((hm.comp (x,t) (f := aim v) ha).clm_comp
      ((smulRightL ℝ E G).contDiff.contDiffAt.comp _
        ((normal_cd hc hp.ne').comp (x,t) (f := aim v) ha)))
  have ji : JetAt b (k+1) 1 (fun z => z) (x,t) :=
    .id (by simp only [Prod.norm_def]; aprice [h.age ht, h.base.center])
  have ja : JetAt b (k+1) 1 (aim v) (x,t) := ji.fst.add (ji.snd.ruVector hr.speed)
  have jM := ja.ruMap hm.jet (.of_forall rfl)
  have jN := (ja.ruMap (hr.normalJet _) (.of_forall rfl)).map (smulRightL ℝ E G)
  exact ((hk t ht).jet.ruChain (jM.ruChain jN)).mono (by aprice [])

variable [CompleteSpace E] (hf : Tail v x d f) (hg : Tail v x d g)
include hf hg

private lemma pay_cut :
    Pay b k q v x l m d (A/l) (load v K f - fee v (edge q v K M) g) := by
  have hn := edge_ok h hk hs
  constructor
  · filter_upwards [hf.load_smooth hk, hn.smooth, hg.smooth] with i hj hn hg
    exact fun t ht => (hj t ht).sub (fee_cd (hn t ht) (hg t ht))
  · filter_upwards [hf.load_bottom (K := K), hg.bottom] with i hj he
    simpa using hj.sub (fee_zero (N := edge q v K M) he)
  intro t R _ _ P ht jp e p
  obtain ⟨τ, box⟩ := h.box (h.reg t ht)
  have s := hs t ht
  have jN := jp.ruMap (hn t ht).jet.fderiv e
  have jdt : JetAt b k 1 (fun _ : R => ((0:E),(1 : ℝ))) 0 :=
    .const (by aprice [])
  have jNg := (jN.ruApply jdt).ruApply (box.lower s.potential p)
  have jM := (box.path p).ruMap s.coat.jet.ruDrop p.through
  have jTan := jM.ruApply (box.skew s.potential p)
  have jK := jp.ruMap (hk t ht).jet.ruDrop e
  apply ((jK.ruApply ((s.remainder p).add (jTan.mono (by aprice [])))).sub
    (jNg.mono (by aprice [h.pos, h.small]))).congr
  refine .of_forall (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, Pi.sub_apply, load, fee, edge, aim, decomp, map_sub, map_add,
    ContinuousLinearMap.comp_apply]
  abel

/-- If the most singular part has derivative form, we still
get the right estimate after taking the ray integral. -/
lemma Line.tipCost [CompleteSpace H] :
    Mid b k q l m x A (lag v d K f) := by
  have hn := edge_ok h hk hs
  obtain ⟨τ, box⟩ := h.box h.base
  have s : Spike b k q l m x A f g M := by simpa using hs 0 h.high
  intro R _ _ X p
  have hj := h.paid (pay_cut h hk hs hf hg) p
  have jp : JetAt b k 1 (fun z => (X z,(0 : ℝ))) 0 := (box.path p).prodMk .zero
  have jN := jp.ruMap (hn 0 h.high).jet.ruDrop
    (p.through.mono fun e => congrArg (fun y => (y,0)) e)
  apply ((hj.mono (by aprice [h.thin (q x), h.positive (q x)])).add
    (jN.ruApply (box.lower s.potential p))).congr
  filter_upwards [h.neg, hf.load_smooth hk, hn.smooth, hg.smooth, hg.bottom, p.tends]
    with i hd hj hn hg he ht
  exact ht.eventually (ibp hd.le hj hn hg he)

end

/-! ### Recovering from a directional derivative -/

def along (v : E) (f : E → F) (y : E) : F := fderiv ℝ f y v

private lemma along_ftc [CompleteSpace F] {v x : E} {d : ℝ} (hd : d ≤ 0)
    {f : E → F} (hf : ∀ t ∈ Icc d 0, ContDiffAt ℝ ∞ f (x+t • v))
    (he : f =ᶠ[𝓝 (x+d • v)] 0) :
    ∀ᶠ y in 𝓝 x, f y = ∫ t in d..0, along v f (y+t • v) := by
  have hu : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc d 0, ContDiffAt ℝ 1 f (y+t • v) := by
    rw [uIcc_of_le hd]
    refine isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht => ?_)
    have ha : ContinuousAt (aim v) (x,t) := by unfold aim; fun_prop
    exact ha.eventually (((hf _ ht).of_le (by simp)).eventually (by simp))
  filter_upwards [hu, (tendsto_id.add tendsto_const_nhds).eventually he] with y hy he
  change f (y + d • v) = 0 at he
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (y+t • v))]
  · simp [he]
  · intro t ht
    apply ((hy _ ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => y + t • v)
    simpa using ((hasDerivAt_id' t).smul_const v).const_add y
  · exact ContinuousOn.intervalIntegrable (fun t ht =>
      ((((hy _ ht).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).comp
        (f := fun t : ℝ => y + t • v) (by fun_prop)).continuousWithinAt)

lemma Tail.along_tail (hf : Tail v x d f) : Tail v x d (along v f) := by
  constructor
  · filter_upwards [hf.smooth] with i hf
    exact fun t ht => ((hf _ ht).fderiv_right (by simp)).clm_apply contDiffAt_const
  · filter_upwards [hf.bottom] with i he
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y h
    simp [along, h]

lemma Tight.congr {g : Hy (E → F)} (hf : Tight b k q l w x A f)
    (he : Ev (g =ᶠ[𝓝 x] f)) : Tight b k q l w x A g := by
  intro G _ _ X hp
  exact (hf hp).congr ((hp.tends.and he).mono fun h => h.1.eventually h.2)

lemma Line.recover [CompleteSpace E] [CompleteSpace F] (h : Line b q v x l m d)
    (hf : Tail v x d f)
    (hj : ∀ t : Hy ℝ, Ev (t ∈ Icc d 0) →
      Mid b k q l m (x+t • v) A (along v f)) :
    Low b k q l m x A f := by
  have hk : Coated b k x d (fun _ => ContinuousLinearMap.id ℝ F) :=
    fun _ _ => ⟨.of_forall contDiffAt_const, .const (by aprice [])⟩
  apply Tight.congr (h.save hk hf.along_tail hj)
  filter_upwards [h.neg, hf.smooth, hf.bottom] with i hd hf he
  exact along_ftc hd.le hf he

/-! ### Superposition -/

lemma tight_integral [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {J : Hy (G → E → F)}
    {D : Set G} (hd : IsCompact D)
    (hj : ∀ r : Hy G, Ev (r ∈ D) →
      Ev (ContDiffAt ℝ ∞ (Function.uncurry J) (r,x)) ∧ Tight b k q l w x A (J r)) :
    Tight b k q l w x A (fun y => ∫ r in D, J r y ∂μ) := by
  intro H _ _ X hp
  apply JetAt.mono _ (show A * μ.real D ≲[b] A by aprice [])
  change JetAt _ _ _ (fun z => ∫ r in D, J r (X z) ∂μ) _
  refine JetAt.setIntegral_compact' (.of_forall (fun [_] => @hd)) ?_ (fun r hr => (hj r hr).2 hp)
  intro r hr
  filter_upwards [(hj r hr).1, hp.cd, hp.through] with i hj hc he
  rw [← he] at hj
  exact (hj.of_le (show (k : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).comp (0,r)
    (f := fun p : H × G => (p.2, X p.1)) (by fun_prop)

lemma lag_cd {d : ℝ} {V : G → E} {K : G → E × ℝ → F →L[ℝ] H}
    {f : E → F} {r : G} {x : E}
    (hd : d ≤ 0) (hv : ContDiffAt ℝ ∞ V r)
    (hk : ContDiff ℝ ∞ (Function.uncurry K))
    (hf : ∀ t ∈ Icc d 0, ContDiffAt ℝ ∞ f (x+t • V r)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun s => lag (V s) d (K s) f)) (r,x) := by
  change ContDiffAt ℝ ∞ (fun p => lag (V p.1) d (K p.1) f p.2) (r,x)
  simp only [lag, intervalIntegral.integral_of_le hd,
    ← integral_Icc_eq_integral_Ioc]
  refine contDiffAt_setIntegral_compact isCompact_Icc ?_ (by simp)
  intro t ht
  exact (hk.contDiffAt.comp ((r,x), t) (f := fun p => (p.1.1, p.1.2, p.2)) (by fun_prop)).clm_apply
    ((hf _ ht).comp _ (f := fun p : (G × E) × ℝ => p.1.2+p.2 • V p.1.1) (by fun_prop))

end ADS.Action.Strip.Ruler

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
