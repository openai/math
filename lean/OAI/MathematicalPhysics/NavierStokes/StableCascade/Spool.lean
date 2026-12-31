module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Space
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Definition
public import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import OAI.Analysis.VectorCalculus.PartialDerivatives
import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.DirectionalJets
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Parametrized families for the ambient velocity spaces

A joint space/parameter jet price gives `C¹` dependence on parameters,
in slightly narrower `SolG` spaces. We track the operator norm
of the derivative and the quadratic remainder.

* `SolX.of_joint` for the smooth dependence.
* `AmbientField.Spool`: from compact to periodic, retaining these estimates.
* `AmbientField.Knob`: joint pricing in sharp descent of linear families.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

open Function

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {s r A L : ℝ}

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace AmbientField

/-- Global Gevrey-2 jet bound. -/
def G2 (r : ℝ) (f : E → F) (A : ℝ) : Prop := ∀ k, JetBoundOn k 2 r f univ A

namespace G2

section
variable {f : E → F}

lemma mono (hf : G2 r f A) (hs : s ≤ r) {B} (hB : A ≤ B) : G2 s f B :=
  fun k => ((hf k).shrink hs).weaken hB

lemma nonneg (hf : G2 r f A) : 0 ≤ A := (hf 0).nonneg univ_nonempty

lemma smooth (hf : G2 r f A) : ContDiff ℝ ∞ f :=
  contDiff_infty.mpr fun k => (hf k).contDiff

lemma D (hf : G2 r f A) (hr : 0 < r) :
    G2 (r / 4) (fderiv ℝ f) (4 / r * A) := by
  intro k y _
  rw [div_mul_eq_mul_div]
  exact ((hf (k + 1)).everywhere y).fderiv_quarter hr

lemma DD (hf : G2 r f A) (hr : 0 < r) :
    G2 (r / 16) (fderiv ℝ (fderiv ℝ f)) (64 / r ^ 2 * A) := by
  convert (hf.D hr).D (by positivity) using 1 <;> ring

end

private lemma push (a : E) (k : ℕ) (hr : 0 ≤ r) {x : F} :
    jetSeminorm k 2 r (fun y => (a, y)) x ≤ r := by
  refine (jetSeminorm_prodMk contDiffAt_const contDiffAt_id).trans ?_
  rw [jetSeminorm_const, zero_add]
  exact jetSeminorm_id.trans (max_le hr le_rfl)

private lemma easy (a : E) {k : ℕ} {x : F} :
    ContDiffAt ℝ k (fun y => (a, y)) x :=
  contDiffAt_const.prodMk contDiffAt_id

private lemma diff (a b : E) {x : F} {k : ℕ} :
    jetNorm k 2 r (fun y => (b, y) - (a, y)) x ≤ ‖b - a‖ := by
  simp

variable {f : E × F → G}

lemma slice (hf : G2 r f A) (hr : 0 ≤ r) (a : E) : G2 r (fun x => f (a, x)) A :=
  fun k x _ => ((hf k).everywhere (a, x)).comp' (easy a) (push a k hr)

private lemma rem (hf : G2 r f A) (hr : 0 < r) (a b : E) :
    G2 (r / 16) (fun x => f (b, x) - f (a, x) - fderiv ℝ f (a, x) (b - a, 0))
      (64 / r ^ 2 * A * ‖b - a‖ ^ 2) := by
  intro k x _
  simpa only [Prod.mk_sub_mk, sub_self] using
    jetAt_comp_rem_of_deriv (x := x) (easy a) (easy b)
      (push a k (div_nonneg hr.le (by norm_num : (0 : ℝ) ≤ 16))) (push b k (by positivity))
      (fun _ _ => (hf _).contDiff.contDiffAt)
      (fun z _ => (hf.DD hr k).everywhere z) (diff a b)

private lemma jump (hf : G2 r f A) (hr : 0 < r) (a b : E) :
    G2 (r / 16) (fun x => fderiv ℝ f (b, x) - fderiv ℝ f (a, x)) (64 / r ^ 2 * A * ‖b - a‖) :=
  fun k _ _ => jetAt_comp_sub_of_deriv (easy a) (easy b)
    (push a k (by positivity)) (push b k (by positivity))
    (fun _ _ => (hf.D hr _).contDiff.contDiffAt)
    (fun z _ => (hf.DD hr k).everywhere z) (diff a b)

lemma eval {f : E → F →L[ℝ] G} (hf : G2 r f A) (v : F) :
    G2 r (fun x => f x v) (A * ‖v‖) :=
  fun k x _ => ((hf k).everywhere x).clm_apply (.const _)

end G2

/-- First and second order costs (latter for remainder). -/
structure Glides (f : E → F) (A B : ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  fee (x) : ‖fderiv ℝ f x‖ ≤ A
  quad (x y) : ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ B * ‖y - x‖ ^ 2

namespace Glides

variable {B : ℝ}

lemma mono {f : E → F} (h : Glides f A B) {C D} (hc : A ≤ C) (hd : B ≤ D) :
    Glides f C D :=
  ⟨h.smooth, fun x => (h.fee x).trans hc, fun x y => (h.quad x y).trans (by gcongr)⟩

lemma of_apply [FiniteDimensional ℝ F] {f : E → F →L[ℝ] G}
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ j, Glides (fun x => f x j) (A * ‖j‖) (B * ‖j‖)) :
    Glides f A B := by
  have hs : ContDiff ℝ 1 f := contDiff_clm_apply_iff.mpr fun j => (h j).smooth
  have df (x v j) : fderiv ℝ f x v j = fderiv ℝ (fun t => f t j) x v :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ G j).hasFDerivAt.comp x
      (hs.differentiable one_ne_zero x).hasFDerivAt).fderiv.symm v
  refine ⟨hs, ?_, ?_⟩
  · intro x
    refine ContinuousLinearMap.opNorm_le_bound _ ha fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j => ?_
    rw [df, mul_right_comm]
    exact ContinuousLinearMap.le_of_opNorm_le _ ((h j).fee x) v
  · intro x y
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j => ?_
    rw [sub_apply, sub_apply, df, mul_right_comm]
    exact (h j).quad x y

end Glides
end AmbientField

namespace SolX
open AmbientField

variable {f : E → SolG s L}

private abbrev total (f : E → SolG s L) := uncurry fun p => ⇑(f p)

private lemma dir (hf : G2 r (total f) A) (hs : 0 < s) (hr : s ≤ r / 16) (a : E) :
    ∃ D : E →L[ℝ] SolG s L, ‖D‖ ≤ 4 / r * A ∧
      ∀ v x, D v x = fderiv ℝ (total f) (a, x) (v, 0) := by
  have r0 : 0 < r := by linarith
  let d v x := fderiv ℝ (total f) (a, x) (v, 0)
  let line v (t : ℝ) := a + t • v
  have hd v x : HasDerivAt (fun t => f (line v t) x) (d v x) 0 := by
    have h : HasDerivAt (line v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a
    exact (hf.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq _
      (h.prodMk (hasDerivAt_const _ x)) (by simp [line])
  have fee v : G2 s (d v) (4 / r * A * ‖v‖) := by
    apply (((hf.D r0).slice (by positivity) a).eval (v, 0)).mono (by linarith)
    simp
  have per' v : IsPer L (d v) := by
    intro i x
    rw [← (hd ..).deriv, ← (hd ..).deriv]
    simp_rw [fun p => (f p).per i x]
  have sol' v x : coordDivergence (d v) x = 0 := by
    have hs : ContDiff ℝ 2 (uncurry fun t => ⇑(f (line v t))) :=
      (hf 2).contDiff.comp (f := fun z : ℝ × R3 => (line v z.1, z.2)) (by unfold line; fun_prop)
    have h : HasDerivAt (fun t => coordDivergence (f (line v t)) x) (coordDivergence (d v) x) 0 :=
      .fun_sum fun i _ => (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _
        (hasDerivAt_partialDeriv hs.contDiffAt (.of_forall (hd v)) i)
    simpa [div] using h.deriv.symm
  let L' : E →ₗ[ℝ] SolG s L := {
    toFun := fun v => ofGev _ hs (per' v) (fee v) (sol' v)
    map_add' v w := ext fun x => by
      change d _ x = d _ x + d _ x
      unfold d; rw [← map_add]; simp
    map_smul' c v := ext fun x => by
      change d _ x = c • d _ x
      unfold d; rw [← map_smul]; simp
  }
  have h v : ‖L' v‖ ≤ 4 / r * A * ‖v‖ := norm_le (fee v)
  have hA := hf.nonneg
  exact ⟨L'.mkContinuous _ h, LinearMap.mkContinuous_norm_le _ (by positivity) _,
    fun _ _ => rfl⟩

/-- Smooth parameter dependence in the chamber space. Despite needing
only jointly estimated families, we want this velocity-space conclusion:
pointwise representation would not suffice for the play's tangents.
Proof: construct parameter derivative values in the space (solenoidal
by commuting derivatives), use a quadratic remainder in spatial jets. -/
theorem of_joint (hf : G2 r (fun z : E × R3 => f z.1 z.2) A)
    (hs : 0 < s) (hr : s ≤ r / 16) :
    Glides f (4 / r * A) (64 / r ^ 2 * A) := by
  change G2 r (total f) A at hf
  choose D fee test using dir hf hs hr
  let K := 64 / r ^ 2 * A
  have r0 : 0 < r := by linarith
  have hK : 0 ≤ K := mul_nonneg (by positivity) hf.nonneg
  have rem a b : ‖f b - f a - D a (b - a)‖ ≤ K * ‖b - a‖ ^ 2 := by
    apply norm_le
    change G2 s (fun x => f b x - f a x - D a (b - a) x) _
    simp_rw [test]
    exact (hf.rem r0 a b).mono hr le_rfl
  have der a : HasFDerivAt f (D a) a := by
    refine hasFDerivAt_iff_isLittleO.mpr (.of_bound fun ε hε => ?_)
    have ev : ∀ᶠ b in 𝓝 a, K * ‖b - a‖ < ε :=
      (continuous_const.mul (continuous_id'.sub continuous_const).norm).continuousAt.eventually
        (gt_mem_nhds (by simpa))
    filter_upwards [ev] with b hb
    apply (rem a b).trans
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)
  have e : fderiv ℝ f = D := funext fun a => (der a).fderiv
  have lip a b : ‖D a - D b‖ ≤ K * ‖a - b‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    apply norm_le
    change G2 s (fun x => D a v x - D b v x) _
    simp_rw [test]
    apply ((hf.jump r0 b a).eval (v, 0)).mono hr
    simp [K]
  have lc : LipschitzWith ⟨K, hK⟩ D :=
    .of_dist_le_mul fun a b => by rw [dist_eq_norm, dist_eq_norm]; exact lip a b
  constructor
  · rw [contDiff_one_iff_fderiv, e]
    exact ⟨fun a => (der a).differentiableAt, lc.continuous⟩
  · rw [e]; exact fee
  · rw [e]; exact rem

end SolX

end

namespace AmbientField

/-!
# Jointly priced spools

We call a family of compact fields a `Spool` if its support fits
well inside a period, with joint space/parameter jets. This yields
smooth dependence of the periodizations in the chamber spaces.
-/

section
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Spool (L r : ℝ) (u : E → R3 → R3) (A : ℝ) : Prop where
  width : 0 < r
  period : 0 < L
  supp (a) : support (u a) ⊆ closedBall 0 (L / 4)
  sol (a) : coordDivergence (u a) = 0
  jet : G2 r (uncurry u) A

namespace Spool
variable {L r A s : ℝ} {u : E → R3 → R3} (hu : Spool L r u A)

include hu

lemma gap : L / 4 < L / 2 := by linarith [hu.period]

lemma compact (a) : HasCompactSupport (u a) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) (hu.supp a)

lemma near (a) {x} (hx : ‖x‖ < L / 2) : periodize L (u a) x = u a x :=
  (periodize_eventuallyEq hu.period hu.gap (hu.supp a)
    (ball_subset_perBox _ (mem_ball_zero_iff.mpr hx))).self_of_nhds

lemma per_sol (a) : coordDivergence (periodize L (u a)) = 0 := by
  rw [coordDivergence_periodize hu.period hu.gap (hu.supp a), hu.sol, periodize_zero]

lemma per_jet : G2 r (uncurry fun a => periodize L (u a)) A := by
  intro m z _
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hu.period z.2
  refine ((hu.jet m).everywhere ((0, perShift L k) + z)).shift.congr ?_
  filter_upwards [continuousAt_snd.eventually
    (eventually_periodize_shift (E := R3) hu.period hu.gap hk)] with y h
  change periodize L (u y.1) y.2 = u (0 + y.1) (perShift L k + y.2)
  rw [zero_add, add_comm, h _ (hu.supp _)]

def lift (hs : 0 < s) (hr : s ≤ r) (a : E) : SolG s L :=
  SolX.ofGev (periodize L (u a)) hs (by exact isPer_periodize _ _)
    ((hu.per_jet.slice hu.width.le a).mono hr le_rfl) (congrFun (hu.per_sol a))

lemma norm_lift (hs : 0 < s) (hr : s ≤ r) (a) : ‖hu.lift hs hr a‖ ≤ A :=
  SolX.norm_le ((hu.per_jet.slice hu.width.le a).mono hr le_rfl)

omit hu

section Linear
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F →ₗ[ℝ] R3 → R3}

variable (hf : ∀ j, Spool L r (fun a => f a j) (A * ‖j‖)) (hs : 0 < s) (hr : s ≤ r)

def liftL (a : E) : F →L[ℝ] SolG s L :=
  ({ toFun := fun j => (hf j).lift hs hr a
     map_add' j k := by
       refine SolX.ext (congrFun ?_)
       change periodize L (f a (j + k)) = periodize L (f a j) + periodize L (f a k)
       rw [map_add]
       exact periodize_add (hf j).period ((hf j).compact a) ((hf k).compact a)
     map_smul' c j := by
       refine SolX.ext (congrFun ?_)
       change periodize L (f a (c • j)) = c • periodize L (f a j)
       rw [map_smul, periodize_smul] } : F →ₗ[ℝ] SolG s L).mkContinuous A
    (fun j => (hf j).norm_lift hs hr a)

lemma norm_liftL (a : E) (hA : 0 ≤ A) : ‖liftL hf hs hr a‖ ≤ A :=
  ContinuousLinearMap.opNorm_le_bound _ hA fun j => (hf j).norm_lift hs hr a

end Linear
end Spool

end

/-!
# Descent for a linear knob

One input to a vent is linear. While its dimension depends on
parameters and may be very large, it is fixed across scales.
We can do joint regularity and pricing by decomposing in a fixed
real basis; the finite costs disappear entirely in the Col estimates.
The descent uses joint space/other parameters jets for each fixed
knob on the real side.
-/

open Analysis.AsymptoticField ColCoords
open scoped FastCol

namespace Rack
variable (J : Type) [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

/-- Coordinate overhead (ordinary real pricing). -/
def overhead := ∑ k : ColCoords.Idx J, ‖pull k‖ * ‖key k‖

open ContinuousLinearMap (fst snd norm_fst_le norm_snd_le)
variable {J}
  {X Y F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (u : J →ₗ[ℝ] Y → F)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma expand (j : J) (y : Y) : u j y = ∑ k, pull k j • u (key k) y := by
  nth_rw 1 [← sum_pull j]
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply]

lemma smooth (hu : ∀ j, ContDiff ℝ ∞ (u j)) :
    ContDiff ℝ ∞ (fun z : J × Y => u z.1 z.2) := by
  conv => arg 3; ext; rw [expand]
  fun_prop

lemma fee {r A B : ℝ} (hu : ∀ j, G2 r (u j) (B * ‖j‖)) {v : X → J} (hv : G2 r v A)
    (hr : 0 ≤ r) :
    G2 r (fun z : X × Y => u (v z.1) z.2) (overhead J * (A * B)) := by
  intro k z _
  conv => arg 4; ext; rw [expand]
  rw [overhead, Finset.sum_mul]
  refine JetBoundAt.sum fun i _ => ?_
  rw [show ‖pull i‖ * ‖key i‖ * (A * B) = (‖pull i‖ * A) * (B * ‖key i‖) by ring]
  have hl := (((hv k).everywhere _).map (pull i)).precomp (z := z) (fst ℝ X Y)
    (mul_le_of_le_one_left hr (norm_fst_le ℝ X Y))
  have hg := ((hu (key i) k).everywhere _).precomp (z := z) (snd ℝ X Y)
    (mul_le_of_le_one_left hr (norm_snd_le ℝ X Y))
  exact hl.smul hg

end Rack

variable [Scale]

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

variable [FiniteDimensional ℝ J] in
private lemma track (k : ColCoords.Idx J) : SMRep (fun _ => ⇑(pull k)) (coord k) where
  repOn _ _ _ hx := represents_coord hx k
  tameOn _ _ _ hx := (TameAt.id hx.poly).map (.const _)

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X Y : Type} [Model X (fun _ => E)] [Model Y (fun _ => F)]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Receipt of knob descent; SMRep remembers all orders at all points. -/
structure Knob (u : RepresentativeSequence (J → E → F)) (v : Col J → X → Y) (B : ℝ) : Prop where
  record : SMRep (fun i => uncurry (u i)) (uncurry v)
  joint (j : Col J) (hj : ‖j‖ ≤ 1) (x : X) :
    JetBound {d | ‖d.1‖ ≤ 1 ∧ ‖d.2‖ ≤ B⁻¹} (uncurry v) (j, x) B
  fixed (j x) : JetBound {d | ‖d‖ ≤ B⁻¹} (v j) x (B * ‖j‖)

namespace Knob

variable [ModelNorm X (fun _ => E)] [ModelNorm Y (fun _ => F)]
variable [FiniteDimensional ℝ J] [FiniteDimensional 𝓡 X]

private lemma joint_sum (v : ColCoords.Idx J → X → Y) {B : ℝ} (hB : 0 < B)
    (h : ∀ k x, JetBound {d | ‖d‖ ≤ B⁻¹} (v k) x B)
    {j : Col J} (hj : ‖j‖ ≤ 1) (x : X) :
    JetBound {d | ‖d.1‖ ≤ 1 ∧ ‖d.2‖ ≤ B⁻¹} (fun z => ∑ k, coord k z.1 • v k z.2) (j, x) B := by
  let S : Set (Col J × X) := {d | ‖d.1‖ ≤ 1 ∧ ‖d.2‖ ≤ B⁻¹}
  have hi : PositiveOrderJetBound S (fun d => d) (j, x) S :=
    .id ⟨by simp, by simp [hB.le]⟩ .rfl
  have h₁ : PositiveOrderJetBound S Prod.fst (j, x) {d | ‖d‖ ≤ 1} :=
    hi.clm (ContinuousLinearMap.fst ..) fun _ hd => hd.1
  have h₂ : PositiveOrderJetBound S Prod.snd (j, x) {d | ‖d‖ ≤ B⁻¹} :=
    hi.clm (ContinuousLinearMap.snd ..) fun _ hd => hd.2
  refine JetBound.sum hB.le fun k _ => ?_
  have hc := ((h₁.cjet hj).clm (coord k)).mono (show _ ≤ 1 by simpa using norm_coord k)
  exact (hc.smul ((h k x).comp h₂)).mono (one_mul _).le

/-- Lift at cost exponent b from a stricter real price a. -/
theorem descend {a b : ℝ} (u : RepresentativeSequence (J →ₗ[ℝ] E → F))
    (h : Ev i, ∀ j, G2 (scalePower a i)⁻¹ (u i j) (scalePower a i * ‖j‖))
    (hb : a < b) :
    ∃ v : Col J →ₗ[𝓡] X → Y, Knob (fun i => u i) v (Real.exp b) := by
  have one (k : ColCoords.Idx J) : ∃ v : X → Y, SMRep (fun i => u i (key k)) v ∧
      ∀ x, JetBound {d | ‖d‖ ≤ (Real.exp b)⁻¹} v x (Real.exp b) := by
    rw [← Real.exp_neg]
    apply jetNorm_descend (σ := 2) X Y
    intro n
    filter_upwards [h, holds_le_scalePower (sub_pos.mpr hb) ‖key k‖] with i hi hi' x
    rw [scalePower_sub, Pi.div_apply, le_div_iff₀' (scalePower_pos ..)] at hi'
    rw [scalePower_neg, Pi.inv_apply]
    exact (((hi _ n).everywhere x).weaken hi').shrink
      (inv_anti₀ (scalePower_pos ..) (scalePower_mono hb.le i))
  choose v rep jet using one
  let L : Col J →ₗ[𝓡] X → Y := ∑ k, (coord k).toLinearMap.smulRight (v k)
  have hL : ⇑L = fun j x => ∑ k, coord k j • v k x := by
    funext j x
    simp [L, LinearMap.sum_apply]
  refine ⟨L, ?_⟩
  rw [hL]
  constructor
  · have he i : ⇑(u i) = fun j x => ∑ k, pull k j • u i (key k) x := by
      funext j x
      exact Rack.expand ..
    conv => lhs; ext i; rw [he]
    unfold uncurry
    exact SMRepOn.sum fun k _ =>
      ((track k).comp_univ SMRepOn.id.fst).smul ((rep k).comp_univ SMRepOn.id.snd)
  · exact fun _ hj => joint_sum v (Real.exp_pos _) jet hj
  · intro j x
    rw [mul_comm]
    exact JetBound.sum (by positivity) fun k _ =>
      ((JetBound.const _).mono (norm_coord_le k j)).smul (jet k x)

theorem of_record {v : Col J → X → Y} {a b : ℝ} (u : RepresentativeSequence (J →ₗ[ℝ] E → F))
    (h : Ev i, ∀ j, G2 (scalePower a i)⁻¹ (u i j) (scalePower a i * ‖j‖))
    (hb : a < b)
    (track : ∀ {j₀ j x₀ x}, Represents j₀ j → Represents x₀ x →
      Represents (fun i => u i (j₀ i) (x₀ i)) (v j x)) :
    Knob (fun i => u i) v (Real.exp b) := by
  obtain ⟨w, hw⟩ := descend (X := X) (Y := Y) u h hb
  have he : v = w := by
    funext j x
    obtain ⟨_, hj⟩ := exists_represents j
    obtain ⟨_, hx⟩ := exists_represents x
    exact (track hj hx).eq (hw.record.repOn trivial (hj.prod hx))
  exact he.symm ▸ hw

end Knob

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
