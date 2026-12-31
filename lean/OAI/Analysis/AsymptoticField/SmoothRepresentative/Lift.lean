module

public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.Analysis.AsymptoticField.MVT
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
public import OAI.Analysis.AsymptoticField.KSet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.Analysis.Calculus.JetBounds.Integral


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section
namespace SmoothRepresentative

/-!
## Recovering derivatives by uniform difference quotients

For a regular function on an `OpenRep` domain we can find a positive,
rapid step size such that the difference quotient of a given internal
representative along a given direction represents the derivative --
at every point simultaneously.
-/

section

open Set

variable [Scale]
variable {X : Type} {E : ℕ → Type} [Model X E]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {F : ℕ → Type} [Model Y F]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {f : X → Y} {S : Set X} {v : X}

variable [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

namespace Secant

-- Transfer a secant bound to rapid step r. We cannot simply impose
-- "the secant represents the derivative": it need not on any
-- standard scale. We control it at each standard precision, subject
-- to an OPEN condition (in x and r) on d along short segments,
-- automatic when r is rapid.

private def Good (S : Set X) (g d : ∀ i, E i → F i)
    (u : ∀ i, E i) (r : RepresentativeSequence ℝ) : Prop :=
  ∀ x : ∀ i, E i, Reps S x → ∀ k : ℕ,
    (∀ t : RepresentativeSequence ℝ, t ≼ r →
      Reps S (fun i ↦ x i + t i • u i) ∧
      (fun i ↦ d i (x i + t i • u i) - d i (x i)) ≺ scalePower (-(k : ℝ))) →
    (fun i ↦ (r i)⁻¹ • (g i (x i + r i • u i) - g i (x i)) - d i (x i)) ≼ scalePower (-(k : ℝ))

variable {g d : ∀ i, E i → F i} {u : ∀ i, E i}

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] in
private theorem closed (hs : OpenRep S) : NClosed (Good S g d u) := by
  unfold Good
  ns_closed
  · exact hs.nOpen.comp (fun _ ↦ Prod.snd)
  · exact hs.nOpen.comp (fun i (p : (ℝ × E i) × ℝ) ↦ p.1.2 + p.2 • u i)

variable [ModelNorm X E] [ModelNorm Y F]

private theorem of_scale (hg : RepOn g f S) (hf : DifferentiableOn 𝓡 f S)
    (hd : RepOn d (dirDerivWithin S v f) S) (hu : Represents u v)
    (a : ℝ) : Good S g d u (scalePower a) := by
  let δ := cpowN a
  have hr : Represents (scalePower a) δ := represents_cpowN a
  have hδ : δ ≠ 0 := (cpowN_pos a).ne'
  rintro x ⟨z, hz, hx⟩ k h
  have hs (s : 𝓡) (hs : s ∈ uIcc 0 δ) :
      z + s • v ∈ S ∧
      ‖dirDerivWithin S v f (z + s • v) - dirDerivWithin S v f z‖ ≤ Real.exp (-(k : ℝ)) := by
    obtain ⟨t, ht⟩ := exists_represents s
    obtain ⟨hm, hb⟩ := h t (ht.norm_le_exp_iff.mp (by simpa [δ] using dc_norm_step hs))
    have hy := hx.add (ht.smul hu)
    have hw := (Rep.mem_iff hy).mpr hm
    exact ⟨hw, (((hd hw hy).sub (hd hz hx)).norm_lt_exp_iff.mpr hb).le⟩
  have hm := (hs δ right_mem_uIcc).1
  have hb := NearlyInternalOn.dc_segment ⟨g, hg⟩ (fun y hy ↦ (hf y hy).hasFDerivWithinAt)
    (fun s h ↦ (hs s h).1) (fun s h ↦ (hs s h).2)
  have hdiff := (hg hm (hx.add (hr.smul hu))).sub (hg hz hx)
  apply (((hr.inv hδ).smul hdiff).sub (hd hz hx)).norm_le_exp_iff.mp
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hδ)
  rwa [← norm_smul, smul_sub, smul_inv_smul₀ hδ]

private theorem of_rapid (hd : RepOn d (dirDerivWithin S v f) S) (hu : Represents u v)
    {r : RepresentativeSequence ℝ} (hr : Rapid r) (h : Good S g d u r) :
    RepOn (fun i x ↦ (r i)⁻¹ • (g i (x + r i • u i) - g i x)) (dirDerivWithin S v f) S := by
  intro x z hz hx
  apply (hd hz hx).congr_rapid
  intro a
  obtain ⟨k, hk⟩ := exists_nat_gt (-a)
  refine (h x ⟨z, hz, hx⟩ k ?_).mono_scalePower (neg_le.mp hk.le)
  intro t ht
  have ht' : Rapid t := fun _ ↦ ht.trans (hr _)
  have hy : Represents (fun i ↦ x i + t i • u i) z := by
    simpa using hx.add ((represents_zero_iff (X := 𝓡)).mpr ht' |>.smul hu)
  exact ⟨⟨z, hz, hy⟩, ((hd hz hy).sub (hd hz hx)).norm_lt_exp_iff.mp (by simp [Real.exp_pos])⟩

end Secant

theorem RepOn.exists_secant [ModelNorm X E] [ModelNorm Y F]
    {g : ∀ i, E i → F i} (hg : RepOn g f S)
    (hf : RegularOn f S) (hs : OpenRep S) {u : ∀ i, E i} (hu : Represents u v) :
    ∃ r : RepresentativeSequence ℝ, (∀ i, 0 < r i) ∧ Rapid r ∧
      RepOn (fun i x ↦ (r i)⁻¹ • (g i (x + r i • u i) - g i x)) (dirDerivWithin S v f) S := by
  obtain ⟨d, hd⟩ := (hf.cd hs.isOpen.uniqueDiffOn v).ni
  obtain ⟨r, hp, hr, h⟩ := NClosed.saturateRapid (Secant.closed hs) fun _ ↦
    Secant.of_scale hg hf.diff hd hu _
  exact ⟨r, hp, hr, Secant.of_rapid hd hu hr h⟩

end

open Filter
open scoped ContDiff

/-! ## Blur along a short segment -/
namespace Blur

open _root_.MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Average over translates in the segment `[0, v]`. -/
@[expose]
noncomputable def avg (v : E) (f : E → F) (x : E) : F :=
  ∫ t in (0 : ℝ)..1, f (x + t • v)

variable (v : E) {f : E → F} (hf : ContDiff ℝ ∞ f)

include hf

private theorem kernel :
    SpatialContDiffOn ∞ (fun t x ↦ f (x + t • v)) (Set.uIcc (0 : ℝ) 1 ×ˢ Set.univ) :=
  cxOn_of_contDiffAt (fun _ _ ↦ (hf.comp (by fun_prop)).contDiffAt)

theorem avg_smooth : ContDiff ℝ ∞ (avg v f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    (SpatialContDiffOn.interval_contDiffAt (kernel v hf)) le_rfl univ_mem

theorem avg_grad (w x : E) :
    fderiv ℝ (avg v f) x w = avg v (fun y ↦ fderiv ℝ f y w) x := by
  unfold avg
  rw [(SpatialContDiffOn.hasFDerivAt_interval (kernel v hf) (by simp) univ_mem).fderiv]
  simp only [fderiv_comp_add_right]
  exact ContinuousLinearMap.intervalIntegral_apply
    (((hf.continuous_fderiv (by simp)).comp (by fun_prop)).intervalIntegrable ..) w

private theorem avg_grad_secant [CompleteSpace F] (x : E) :
    fderiv ℝ (avg v f) x v = f (x + v) - f x := by
  rw [avg_grad v hf]
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ f (x + t • v))
      (fderiv ℝ f (x + t • v) v) t := by
    apply HasFDerivAt.comp_hasDerivAt (l := f) (f := fun t : ℝ ↦ x + t • v)
    · exact (hf.differentiable (by simp) _).hasFDerivAt
    · simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  simpa [avg] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ ↦ hd t)
    (((hf.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
      |>.intervalIntegrable ..)

/-- Locality: at x, no further from c than some nearby sample. -/
private def Samples (r : ℝ) (f g : E → F) : Prop :=
  ∀ x c, ∃ y, ‖y - x‖ ≤ r ∧ ‖g x - c‖ ≤ ‖f y - c‖

private theorem avg_samples [CompleteSpace F] : Samples ‖v‖ f (avg v f) := by
  intro x c
  have hc : Continuous (fun t : ℝ ↦ f (x + t • v)) :=
    hf.continuous.comp (by fun_prop)
  obtain ⟨t, ht, h⟩ := (isCompact_uIcc (a := 0) (b := 1)).exists_isMaxOn Set.nonempty_uIcc
    (f := fun t : ℝ ↦ ‖f (x + t • v) - c‖) (hc.sub continuous_const).norm.continuousOn
  refine ⟨x + t • v, ?_, ?_⟩
  · rw [Set.uIcc_of_le zero_le_one] at ht
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun _ hs ↦ h (Set.uIoc_subset_uIcc hs))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..), intervalIntegral.integral_const] at hi
  simpa [avg] using hi

omit hf

open Metric in
/-- Zeroth-order regularization: no measurability assumption. -/
private theorem regularize [FiniteDimensional ℝ E] (f : E → F) {r : ℝ} (hr : 0 < r) :
    ∃ g, ContDiff ℝ ∞ g ∧ Samples r f g := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (modelWithCornersSelf ℝ E) (n := ⊤)
    (t := fun x ↦ convexHull ℝ (f '' ball x r))
    (fun x ↦ convex_convexHull ..) fun y ↦ ⟨f y, by
      filter_upwards [ball_mem_nhds y hr] with x hx
      exact subset_convexHull _ _ ⟨y, mem_ball'.mpr hx, rfl⟩⟩
  refine ⟨g, contMDiff_iff_contDiff.mp g.contMDiff, fun x c ↦ ?_⟩
  by_contra! h
  have sub : f '' ball x r ⊆ ball c ‖g x - c‖ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball, dist_eq_norm] at *
    exact h y hy.le
  have h := mem_ball.mp (convexHull_min sub (convex_ball ..) (hg x))
  rw [dist_eq_norm] at h
  exact lt_irrefl _ h

end Blur

/-! ## Support and preliminary lifts -/

section

variable [Scale]
variable {X E : Type} [Model X (fun _ ↦ E)]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X (fun _ ↦ E)]
variable {Y : Type} {F : ℕ → Type} [Model Y F]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

variable {f : X → Y} {S : Set X}

variable {P : Type} {Q : ℕ → Type} [Model P Q]

section Support
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [∀ i, NormedSpace ℝ (F i)]

/-- Internal support lies within rapid distance of K. -/
@[expose]
def NearSupport (g : ∀ i, E → F i) (K : ℕ → Set E) : Prop :=
  ∀ x : RepresentativeSequence E, (Ev i, g i (x i) ≠ 0) → ∃ y :
    RepresentativeSequence E, (Ev i, y i ∈ K i) ∧ Rapid (x - y)

variable {K : ℕ → Set E} {g : ∀ i, E → F i}

theorem nClosed_nearSupport :
    NClosed (fun g : ∀ i, E → F i ↦ NearSupport g K) := by
  unfold NearSupport
  ns_closed

theorem NearSupport.of_near {x y : RepresentativeSequence E} (hs : NearSupport g K)
    (hy : Ev i, g i (y i) ≠ 0) (hx : Rapid (x - y)) :
    ∃ z : RepresentativeSequence E, (Ev i, z i ∈ K i) ∧ Rapid (x - z) := by
  obtain ⟨z, hz, h⟩ := hs y hy
  exact ⟨z, hz, by simpa using hx.add h⟩

theorem NearSupport.tsupport {x : RepresentativeSequence E} (hs : NearSupport g K)
    (hx : Ev i, x i ∈ tsupport (g i)) :
    ∃ z : RepresentativeSequence E, (Ev i, z i ∈ K i) ∧ Rapid (x - z) := by
  obtain ⟨r, hp, hr⟩ := exists_pos_rapid
  have h : Ev i, ∃ y, g i y ≠ 0 ∧ dist (x i) y < r i :=
    hx.mono fun i h ↦ Metric.mem_closure_iff.mp h _ (hp i)
  obtain ⟨y, hy⟩ := holds_exists.mp h
  refine hs.of_near (holds_and.mp hy).1 (hr.mono ?_)
  internal i
  rw [Pi.sub_apply, ← dist_eq_norm]
  exact hy.2.le.trans (le_abs_self _)

theorem NearSupport.congr {g' : ∀ i, E → F i} (hs : NearSupport g K)
    (h : Ev i, g' i = g i) : NearSupport g' K :=
  fun x hx ↦ hs x ((hx.and h).mono fun _ ⟨hx, h⟩ ↦ h ▸ hx)

theorem NearSupport.univ : NearSupport g (fun _ ↦ Set.univ) :=
  fun x _ ↦ ⟨x, holds_of_all (fun _ ↦ trivial), by rw [sub_self]; exact Rapid.zero⟩

end Support

variable {K : ℕ → Set E}

namespace Blur

omit [FiniteDimensional ℝ E]

-- The rapid-scale consequence of Samples. This lets us transfer
-- representative properties through both regularization and blurring.
private def NearSample (u g : ∀ i, E → F i) : Prop :=
  ∀ (x : RepresentativeSequence E) (c : ∀ i, F i), ∃ y : RepresentativeSequence E, Rapid (y - x) ∧
    (Ev i, ‖g i (x i) - c i‖ ≤ ‖u i (y i) - c i‖)

variable {u g : ∀ i, E → F i}

omit [NormedSpace ℝ E] [∀ i, NormedSpace ℝ (F i)] in
private theorem nearSample {r : RepresentativeSequence ℝ} (hr : Rapid r)
    (h : Ev i, Samples (r i) (u i) (g i)) : NearSample u g := by
  intro x c
  obtain ⟨y, h⟩ := holds_exists.mp (h.mono fun i hi ↦ hi (x i) (c i))
  exact ⟨y, hr.mono (h.mono fun _ h ↦ h.1.trans (le_abs_self _)), (holds_and.mp h).2⟩

omit [NormedSpace ℝ E] [∀ i, NormedSpace ℝ (F i)] in
private theorem NearSample.support (h : NearSample u g) (hs : NearSupport u K) :
    NearSupport g K := by
  intro x hx
  obtain ⟨y, hy, h⟩ := h x 0
  refine hs.of_near ?_ (by simpa using hy.neg)
  internal i
  simp only [Pi.zero_apply, sub_zero] at h
  exact norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h)

private theorem NearSample.rep (h : NearSample u g) {z : X} {v : Y}
    (hr : ∀ ⦃y⦄, Represents y z → Represents (fun i ↦ u i (y i)) v)
    {x} (hx : Represents x z) : Represents (fun i ↦ g i (x i)) v := by
  obtain ⟨c, hc⟩ := exists_represents v
  obtain ⟨y, hy, h⟩ := h x c
  exact hc.congr_rapid (((hr (hx.congr_rapid hy)).rapid_sub hc).mono h)

private theorem nearSample_avg [∀ i, CompleteSpace (F i)]
    {v : RepresentativeSequence E} (hv : Rapid v)
    (hu : Ev i, ContDiff ℝ ∞ (u i)) : NearSample u (fun i ↦ avg (v i) (u i)) :=
  nearSample hv.mag (hu.mono fun _ hi ↦ avg_samples _ hi)

end Blur

open Blur

private theorem regularization :
    ∃ S : ∀ i, (E → F i) → E → F i, (∀ i f, ContDiff ℝ ∞ (S i f)) ∧
      ∀ f, NearSample f (fun i ↦ S i (f i)) := by
  obtain ⟨r, hp, hr⟩ := exists_pos_rapid
  choose S hs h using fun i (f : E → F i) ↦ regularize f (hp i)
  exact ⟨S, hs, fun _ ↦ nearSample hr (.of_forall fun _ ↦ h _ _)⟩

theorem RepOn.exists_smooth_param_support
    {K : ℕ → Set E} {f : P × X → Y} {S : Set (P × X)}
    {f₀ : ∀ i, Q i × E → F i} (hf : RepOn f₀ f S)
    (hs : ∀ p : ∀ i, Q i, NearSupport (fun i x ↦ f₀ i (p i, x)) K) :
    ∃ g, RepOn g f S ∧ (∀ i p, ContDiff ℝ ∞ (fun x ↦ g i (p, x))) ∧
      ∀ p : ∀ i, Q i, NearSupport (fun i x ↦ g i (p i, x)) K := by
  obtain ⟨sm, smooth, h⟩ := regularization (E := E) (F := F)
  refine ⟨fun i v ↦ sm i (fun x ↦ f₀ i (v.1, x)) v.2, ?_,
    fun i p ↦ smooth i (fun x ↦ f₀ i (p, x)), fun p ↦ (h _).support (hs p)⟩
  intro x z hz hx
  exact (h _).rep (fun _ hy ↦ hf hz (hx.fst.prod hy)) hx.snd

/-- Zeroth-order lift, smooth in just one variable. -/
theorem NearlyInternalOn.exists_smooth_param {f : P × X → Y} {S : Set (P × X)}
    (hf : NearlyInternalOn f S) :
    ∃ g, RepOn g f S ∧ ∀ i p, ContDiff ℝ ∞ (fun x ↦ g i (p, x)) := by
  obtain ⟨_, hf⟩ := hf
  exact (RepOn.exists_smooth_param_support hf (fun _ ↦ .univ)).imp fun _ h ↦ ⟨h.1, h.2.1⟩

theorem RepOn.exists_smooth_support {f₀ : ∀ i, E → F i} (hf : RepOn f₀ f S)
    (hs : NearSupport f₀ K) :
    ∃ g, RepOn g f S ∧ (∀ i, ContDiff ℝ ∞ (g i)) ∧ NearSupport g K := by
  obtain ⟨sm, h, H⟩ := regularization (E := E) (F := F)
  exact ⟨_, fun _ _ hz ↦ (H f₀).rep (fun _ ↦ hf hz), fun i ↦ h i _, (H f₀).support hs⟩

/-- Zeroth-order lift, not controlling higher derivatives. -/
theorem NearlyInternalOn.exists_smooth (hf : NearlyInternalOn f S) :
    ∃ g, RepOn g f S ∧ ∀ i, ContDiff ℝ ∞ (g i) := by
  obtain ⟨_, hf⟩ := hf
  exact (RepOn.exists_smooth_support hf .univ).imp fun _ h ↦ ⟨h.1, h.2.1⟩

theorem NearlyInternalOn.nClosed_repOn {f : P → Y}
    {S : Set P} (hf : NearlyInternalOn f S) (hs : OpenRep S) :
    NClosed (fun g ↦ RepOn g f S) := by
  obtain ⟨g₀, hg₀⟩ := hf
  have hc : NClosed (fun g : ∀ i, Q i → F i ↦
      ∀ x, Reps S x → Rapid (fun i ↦ g i (x i) - g₀ i (x i))) := by
    ns_closed
    exact hs.nOpen.comp (fun _ ↦ Prod.snd)
  refine hc.congr fun g ↦ ⟨?_, ?_⟩
  · exact fun h x z hz hx ↦ (hg₀ hz hx).congr_rapid (h x ⟨z, hz, hx⟩)
  · rintro h x ⟨z, hz, hx⟩
    exact (h hz hx).rapid_sub (hg₀ hz hx)

omit [FiniteDimensional ℝ E] in
/-- Lift a support condition on the domain to a global internal one,
using countable saturation to force rapid proximity to the allowed set. -/
theorem NearlyInternalOn.exists_rep_support (hf : NearlyInternalOn f S)
    (hs : OpenRep S) (K : ℕ → Set E)
    (h : ∀ z ∈ S, f z ≠ 0 → z ∈ shadow K) :
    ∃ g, RepOn g f S ∧ NearSupport g K := by
  classical
  obtain ⟨g, hg⟩ := hf
  let near (i) (t : ℝ) (x : E) := ∃ y ∈ K i, ‖x - y‖ ≤ t
  let G (i) (t : ℝ) (x : E) := if near i t x then g i x else 0
  have hc := (NearlyInternalOn.nClosed_repOn ⟨_, hg⟩ hs).comp G
  have hn (k : ℕ) : RepOn (fun i ↦ G i (scalePower (-(k : ℝ)) i)) f S := by
    intro x z hz hx
    by_cases hm : Ev i, near i (scalePower (-(k : ℝ)) i) (x i)
    · exact (hg hz hx).congr (hm.mono fun _ hm ↦ (ite_eq_left hm).symm)
    have hz' : f z = 0 := by
      by_contra hne
      obtain ⟨y, hy, hy'⟩ := h z hz hne
      have hd := rapid_iff_le_scalePower.mp (hx.rapid_sub hy') (-(k : ℝ))
      apply hm
      internal i
      exact ⟨_, hy, hd⟩
    rw [hz']
    exact Represents.zero.congr ((holds_not.mpr hm).mono fun _ hm ↦ (ite_eq_right hm).symm)
  obtain ⟨r, hp, hr, h⟩ := NClosed.saturateRapid hc hn
  refine ⟨_, h, fun x hx ↦ ?_⟩
  have hm : Ev i, near i (r i) (x i) := by
    internal i
    exact by_contra fun hn ↦ hx (ite_eq_right hn)
  obtain ⟨y, hy⟩ := holds_exists.mp hm
  exact ⟨y, (holds_and.mp hy).1, hr.mono (hy.mono fun _ hy ↦ hy.2.trans (le_abs_self _))⟩

/-! ## Add one word of basis derivatives -/

namespace Lift

omit [FiniteDimensional ℝ E]

section
omit [Scale]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

private noncomputable def diff (g : E → G) (w : Fin k → E) (x : E) : G :=
  iteratedFDeriv ℝ k g x w

variable {g : E → G} (hg : ContDiff ℝ ∞ g)
include hg

private theorem succ (w : Fin (k + 1) → E) :
    diff g w = fun x ↦ fderiv ℝ (diff g (Fin.tail w)) x (w 0) :=
  funext fun _ ↦ iteratedFDeriv_apply_succ ((hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) w

private theorem smooth (w : Fin k → E) : ContDiff ℝ ∞ (diff g w) :=
  (ContinuousMultilinearMap.apply ℝ _ _ w).contDiff.comp
    (hg.iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top))

private theorem comm (w : Fin k → E) (u : E) :
    diff (avg u g) w = avg u (diff g w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ (avg_smooth u hg), ih, succ hg]
    exact funext (avg_grad u (smooth hg _) _)

private theorem step [CompleteSpace G] (w : Fin (k + 1) → E) {r : ℝ} (hr : r ≠ 0) (x : E) :
    diff (avg (r • w 0) g) w x =
      r⁻¹ • (diff g (Fin.tail w) (x + r • w 0) - diff g (Fin.tail w) x) := by
  rw [succ (avg_smooth _ hg), comm hg]
  rw [← avg_grad_secant _ (smooth hg _), map_smul, inv_smul_smul₀ hr]

end

private abbrev Word (ι : Type) := Σ k : ℕ, Fin k → ι

variable {ι : Type} {g : ∀ i, E → F i}

private def nil : Word ι := ⟨0, Fin.elim0⟩

-- g succeeds at w. Here b is the ordinary basis and a its image.
-- guard might for instance enforce near-support in a set.
private def Good (guard : (∀ i, E → F i) → Prop) (S : Set X)
    (f : X → Y) (a : ι → X) (b : ι → E) (w : Word ι) (g : ∀ i, E → F i) : Prop :=
  (Ev i, ContDiff ℝ ∞ (g i)) ∧
  guard g ∧
  RepOn (fun i ↦ diff (g i) (b ∘ w.2)) (cds S (List.ofFn (a ∘ w.2)) f) S

variable {guard : (∀ i, E → F i) → Prop}
  (cg : NClosed guard)
  (pg : ∀ g, (Ev i, ContDiff ℝ ∞ (g i)) → guard g → ∀ u, Rapid u →
    guard (fun i ↦ avg (u i) (g i)))
  {a : ι → X} {b : ι → E}

include cg in
private theorem closed (hf : RegularOn f S) (hs : OpenRep S) (w : Word ι) :
    NClosed (Good guard S f a b w) := by
  have hc := NearlyInternalOn.nClosed_repOn
    (hf.cds hs.isOpen.uniqueDiffOn (List.ofFn (a ∘ w.2))).ni hs
  exact (NClosed.ev _).and (cg.and (hc.comp (fun _ g ↦ diff g (b ∘ w.2))))

variable [∀ i, CompleteSpace (F i)]

include pg

private theorem preserve {w : Word ι} (hg : Good guard S f a b w g)
    {u : RepresentativeSequence E} (hu : Rapid u) :
    Good guard S f a b w (fun i ↦ avg (u i) (g i)) := by
  refine ⟨hg.1.mono (fun _ ↦ avg_smooth _), pg _ hg.1 hg.2.1 u hu, ?_⟩
  intro x z hz hx
  have h := (nearSample_avg hu (hg.1.mono (fun _ h ↦ smooth h _))).rep (fun _ ↦ hg.2.2 hz) hx
  exact h.congr (hg.1.mono (fun _ h ↦ congrFun (comm h _ _).symm _))

private theorem extend (hf : RegularOn f S) (hs : OpenRep S)
    (hb : ∀ j, Represents (fun _ ↦ b j) (a j)) (hg : Good guard S f a b nil g) (w : Word ι) :
    ∃ g', Good guard S f a b w g' ∧ ∀ w', Good guard S f a b w' g → Good guard S f a b w' g' := by
  obtain ⟨k, w⟩ := w
  induction k with
  | zero => exact ⟨g, hg, fun _ ↦ id⟩
  | succ k ih =>
    -- Already extended to tail; secant specifies the final blur.
    obtain ⟨g', hg', hh⟩ := ih (Fin.tail w)
    obtain ⟨r, hp, hr, hsec⟩ := RepOn.exists_secant hg'.2.2
      (hf.cds hs.isOpen.uniqueDiffOn _) hs (hb (w 0))
    have hu := hr.smul (hb (w 0)).poly
    have h := preserve pg hg' hu
    refine ⟨_, ⟨h.1, h.2.1, ?_⟩, fun w' hw ↦ preserve pg (hh w' hw) hu⟩
    intro x z hz hx
    rw [List.ofFn_succ]
    exact (hsec hz hx).congr (hg'.1.mono fun i h ↦ (step h (b ∘ w) (hp i).ne' _).symm)

include cg

private theorem exists_good [Countable ι] (hf : RegularOn f S) (hs : OpenRep S)
    (hb : ∀ j, Represents (fun _ ↦ b j) (a j))
    (init : ∃ g, RepOn g f S ∧ (Ev i, ContDiff ℝ ∞ (g i)) ∧ guard g) :
    ∃ g, ∀ w, Good guard S f a b w g := by
  classical
  apply saturation_countable (closed cg hf hs)
  intro s
  suffices ∃ g, Good guard S f a b nil g ∧ ∀ w ∈ s, Good guard S f a b w g from
    this.imp fun _ h ↦ h.2
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨g, hg, h, h'⟩ := init
    exact ⟨g, ⟨h, h', hg⟩, by simp⟩
  | @insert w s hw ih =>
    obtain ⟨g, hg, h⟩ := ih
    obtain ⟨g', hg', hh⟩ := extend pg hf hs hb hg w
    refine ⟨g', hh nil hg, fun w' hw' ↦ ?_⟩
    rcases Finset.mem_insert.mp hw' with rfl | hw'
    · exact hg'
    · exact hh _ (h _ hw')

end Lift

/-! ## Conclusion -/

section Basis

variable {ι : Type} [Fintype ι]

omit [FiniteDimensional ℝ E]

theorem PolyGrowth.clm_of_basis (b : Module.Basis ι ℝ E) {L : ∀ i, E →L[ℝ] F i}
    (h : ∀ j, PolyGrowth (fun i ↦ L i (b j))) : PolyGrowth L := by
  have hp : PolyGrowth (∑ j, fun i ↦ ‖L i (b j)‖) :=
    Finset.sum_induction _ _ (fun _ _ ↦ PolyGrowth.add) PolyGrowth.zero
      fun j _ ↦ (h j).mag
  apply ((PolyGrowth.const (Fintype.card ι • ‖b.equivFunL.toContinuousLinearMap‖)).mul hp).mono
  internal i
  rw [Pi.mul_apply, Finset.sum_apply]
  refine le_trans (b.opNorm_le (by positivity) ?_) (le_abs_self _)
  exact fun j ↦ Finset.single_le_sum (fun j _ ↦ norm_nonneg (L i (b j))) (Finset.mem_univ j)

theorem PolyGrowth.cml_of_basis (b : Module.Basis ι ℝ E)
    {k : ℕ} {L : ∀ i, E [×k]→L[ℝ] F i}
    (h : ∀ w : Fin k → ι, PolyGrowth (fun i ↦ L i (b ∘ w))) : PolyGrowth L := by
  induction k with
  | zero => exact (h Fin.elim0).mono (holds_of_all fun _ ↦ by simp)
  | succ k ih =>
    have hp : PolyGrowth (fun i ↦ (L i).curryLeft) := by
      refine PolyGrowth.clm_of_basis b fun j ↦ ih fun w ↦ ?_
      simpa [Fin.comp_cons, ContinuousMultilinearMap.curryLeft_apply] using h (Fin.cons j w)
    exact hp.mono (holds_of_all fun i ↦ (L i).curryLeft_norm.symm.le)

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X (fun _ ↦ E)]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F] in
theorem sMRepOn_of_basis (b : Module.Basis ι ℝ E)
    {g : ∀ i, E → F i} (hg : RepOn g f S)
    (hs : Ev i, ContDiff ℝ ∞ (g i))
    (h : ∀ k (v : Fin k → ι), ∀ x, Reps S x →
      PolyGrowth (fun i ↦ iteratedFDeriv ℝ k (g i) (x i) (b ∘ v))) :
    SMRepOn g f S := by
  refine ⟨fun x z hz hx ↦ ⟨?_, ?_⟩, hg⟩
  · exact fun _ ↦ hs.mono fun _ h ↦ (h.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  · exact fun _ ↦ PolyGrowth.cml_of_basis b (fun _ ↦ h _ _ x ⟨z, hz, hx⟩)

end Basis

variable [∀ i, CompleteSpace (F i)]

/-- Lift under a constraint stable by blurring. -/
theorem RegOn.exists_sMRepOn_guard (hf : RegularOn f S) (hs : OpenRep S)
    (guard : (∀ i, E → F i) → Prop) (cg : NClosed guard)
    (pg : ∀ g, (Ev i, ContDiff ℝ ∞ (g i)) → guard g → ∀ u, Rapid u →
      guard (fun i ↦ Blur.avg (u i) (g i)))
    (init : ∃ g, RepOn g f S ∧ (Ev i, ContDiff ℝ ∞ (g i)) ∧ guard g) :
    ∃ g, SMRepOn g f S ∧ (Ev i, ContDiff ℝ ∞ (g i)) ∧ guard g := by
  let b := Module.finBasis ℝ E
  obtain ⟨g, hg⟩ := Lift.exists_good cg pg hf hs
    (fun j ↦ represents_realiz (X := X) (PolyGrowth.const (b j))) init
  obtain ⟨hc, h, hr⟩ := hg Lift.nil
  refine ⟨g, sMRepOn_of_basis b hr hc ?_, hc, h⟩
  rintro k v x ⟨z, hz, hx⟩
  exact ((hg ⟨k, v⟩).2.2 hz hx).poly

/-- Lift with control of support. -/
theorem RegOn.exists_sMRepOn_support (hf : RegularOn f S) (hs : OpenRep S)
    (K : ℕ → Set E) (hK : ∀ z ∈ S, f z ≠ 0 → z ∈ shadow K) :
    ∃ g, SMRepOn g f S ∧ (∀ i, ContDiff ℝ ∞ (g i)) ∧ NearSupport g K := by
  classical
  obtain ⟨_, hg₀, h₀⟩ := NearlyInternalOn.exists_rep_support hf.ni hs K hK
  obtain ⟨_, h₁, h₂, h₃⟩ := RepOn.exists_smooth_support hg₀ h₀
  obtain ⟨g, hg, h, h'⟩ := RegOn.exists_sMRepOn_guard hf hs (NearSupport · K)
    nClosed_nearSupport (fun _ hc hg _ hu ↦ (nearSample_avg hu hc).support hg)
    ⟨_, h₁, holds_of_all h₂, h₃⟩
  refine ⟨(fun i ↦ if ContDiff ℝ ∞ (g i) then g i else fun _ ↦ 0),
    hg.congr_represents (fun _ _ _ _ ↦ h.mono fun i hi ↦ ?_),
      ?_, h'.congr (h.mono fun _ hi ↦ ite_eq_left hi)⟩
  · rw [ite_eq_left hi]
  intro i
  dsimp only
  split
  · assumption
  · exact contDiff_const

/-- Lift a regular map on an open domain to a smooth representative. -/
theorem RegOn.exists_sMRepOn (hf : RegularOn f S) (hs : OpenRep S) :
    ∃ g, SMRepOn g f S ∧ ∀ i, ContDiff ℝ ∞ (g i) := by
  have hall (z : X) : z ∈ shadow (fun _ ↦ Set.univ) :=
    ⟨_, holds_of_all fun _ ↦ trivial, represents_reprSeq z⟩
  exact (RegOn.exists_sMRepOn_support hf hs _ (fun z _ _ ↦ hall z)).imp
    (fun _ h ↦ ⟨h.1, h.2.1⟩)

theorem RegOn.exists_sMRep (hf : Regular f) : ∃ g, SMRep g f ∧ ∀ i, ContDiff ℝ ∞ (g i) :=
  RegOn.exists_sMRepOn hf .univ

end

/-! ## Prescribing exact support -/

open Set Function Metric

variable [Scale]

variable {r : 𝓡} {R : RepresentativeSequence ℝ}

variable {E : Type} [NormedAddCommGroup E] {F : ℕ → Type}
  [∀ i, NormedAddCommGroup (F i)]

private theorem support_radius {g : ∀ i, E → F i} (hR : Represents R r)
    (hs : NearSupport g (fun i ↦ closedBall 0 (R i))) :
    ∃ R', Represents R' r ∧ (Ev i, Function.support (g i) ⊆ closedBall 0 (R' i)) := by
  let P := fun e : RepresentativeSequence ℝ ↦
    (Ev i, Function.support (g i) ⊆ closedBall 0 (R i + e i))
  have hc : NClosed P := by unfold P; ns_closed
  have step (k : ℕ) : P (scalePower (-(k : ℝ))) := by
    unfold P
    simp only [subset_def, holds_all, holds_imp]
    intro x hx
    obtain ⟨y, hy, h⟩ := hs x hx
    filter_upwards [hy, rapid_iff_le_scalePower.mp h (-(k : ℝ))] with i hi hi'
    rw [mem_closedBall_zero_iff] at hi ⊢
    calc
      ‖x i‖ ≤ ‖y i‖ + ‖x i - y i‖ := norm_le_insert' ..
      _ ≤ _ := add_le_add hi hi'
  obtain ⟨e, -, he, h⟩ := NClosed.saturateRapid hc step
  exact ⟨R + e, hR.congr_rapid (by simpa using he), h⟩

variable [NormedSpace ℝ E] {X : Type} [Model X (fun _ ↦ E)]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X (fun _ ↦ E)]

private theorem shadow_ball {x : X} (hR : Represents R r)
    (hr : 0 < r) (hx : cmag x ≤ r) :
    x ∈ shadow (fun i ↦ closedBall 0 (R i)) := by
  obtain ⟨a, ha⟩ := exists_represents x
  have hb : Represents (fun i ↦ ‖a i‖) (cmag x) := ha.cmag
  rcases hx.lt_or_eq with h | h
  · exact ⟨a, (hb.lt hR h).mono (fun _ hi ↦ mem_closedBall_zero_iff.mpr hi.le), ha⟩
  rw [h] at hb
  refine ⟨fun i ↦ (R i / ‖a i‖) • a i, ?_, ?_⟩
  · filter_upwards [Represents.zero.lt hR hr, Represents.zero.lt hb hr] with i h₁ h₂
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg h₁.le h₂.le),
      div_mul_cancel₀ _ h₂.ne']
  · simpa only [div_self hr.ne', one_smul] using (hR.div hb hr.ne').smul ha

variable [FiniteDimensional ℝ E]
  {Y : Type} [Model Y F] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

/-- Can prescribe the exact raw radius of support.
First get support up to rapid error; then a slight dilation. -/
theorem RegOn.exists_sMRep_ball {f : X → Y} (hf : Regular f)
    (hr : 0 < r) (hR : Represents R r) (hs : ∀ x, r < cmag x → f x = 0) :
    ∃ g, SMRep g f ∧ (∀ i, ContDiff ℝ ∞ (g i)) ∧
      Ev i, support (g i) ⊆ closedBall 0 (R i) := by
  obtain ⟨g, hg, hc, hk⟩ := RegOn.exists_sMRepOn_support hf .univ _
    (fun x _ hn ↦ shadow_ball hR hr (le_of_not_gt fun h ↦ hn (hs x h)))
  obtain ⟨T, ht, he⟩ := support_radius hR hk
  have hd : SMRep (fun i x ↦ (T i / R i) • x) (fun x : X ↦ x) := by
    simpa [div_self hr.ne'] using
      (SMRepOn.const (ht.div hR hr.ne')).smul (SMRepOn.id (S := univ) (X := X))
  refine ⟨_, hg.comp hd (mapsTo_univ ..), fun i ↦
    (hc i).comp (contDiff_const.smul contDiff_id), ?_⟩
  filter_upwards [he, Represents.zero.lt hR hr, Represents.zero.lt ht hr] with i he h₁ h₂ x hx
  have h : 0 < T i / R i := div_pos h₂ h₁
  refine mem_closedBall_zero_iff.mpr ((mul_le_mul_iff_right₀ h).mp ?_)
  rw [div_mul_cancel₀ _ h₁.ne', ← Real.norm_of_nonneg h.le, ← norm_smul]
  exact mem_closedBall_zero_iff.mp (he hx)

end SmoothRepresentative

end

end OAI.Analysis.AsymptoticField
