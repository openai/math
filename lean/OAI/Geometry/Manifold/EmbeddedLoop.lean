import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.Geometry.Manifold.SmoothEuclideanEmbedding
import OAI.Geometry.Skein.Sector.Meridian
import OAI.Geometry.Skein.SeparatingCut.RegularSlice

/-!
In dimension at least four, a smooth contraction of an embedded circle can be perturbed to an
isotopy ending inside a prescribed neighborhood of the contraction point.
-/

namespace OAI.Geometry.Manifold

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph _root_.Topology Metric
noncomputable section

open Skein.SeparatingCut Skein.SeparatingCut.Straightening
open scoped Skein.SeparatingCut.Straightening
variable {V W Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [TopologicalSpace Y] [ChartedSpace V Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [Nonempty Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
      [T2Space Y] [CompactSpace Y]
namespace SmoothEuclideanEmbedding
variable {e : Y→W} (p : SmoothEuclideanEmbedding (P := V) e)
local notation "R"=> p.nearestPoint

omit [T2Space Y] in

omit [FiniteDimensional ℝ W] in
lemma eventually_surjective_fderiv {f : W→V} {x : W}
    (k : Surjective (fderiv ℝ f x)) (z : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x,
      Surjective (fderiv ℝ f y) := by
  let d := fderiv ℝ f x
  obtain ⟨a, g⟩ :=
    LinearMap.exists_rightInverse_of_surjective (d : W →ₗ[ℝ] V) (LinearMap.range_eq_top.mpr k)
  let u : V →L[ℝ] W := LinearMap.toContinuousLinearMap a
  let h : d.comp u = (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x => DFunLike.congr_fun g x
  filter_upwards [((z.continuousAt_fderiv (by simp)).clm_comp (g := fderiv ℝ f) (f := fun _ => u)
    continuousAt_const).eventually (ContinuousLinearEquiv.isOpen.eventually_mem ⟨_, h.symm⟩)] with y s
  obtain ⟨b, p⟩ := s; exact Surjective.of_comp (g := u) (show Surjective ((fderiv ℝ f y).comp u) from p ▸ b.surjective)

include p
def SubmersiveAt (y : W) :=
  ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, V) ∞ R y ∧ Surjective (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, V) R y)

omit [T2Space Y] in
lemma submersiveAt_image (x : Y) : p.SubmersiveAt (e x) := by
  have k := (p.eventually_smooth_nearestPoint x).self_of_nhds
  have j :=
    mfderiv_comp x (k.mdifferentiableAt (by simp)) ((p.smooth x).mdifferentiableAt (by simp))
  have g (x : Y) : mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (R ∘ e) x=ContinuousLinearMap.id ℝ V := by rw [show R ∘ e=id from funext (nearestPoint_apply p),mfderiv_id]; rfl
  rw [g] at j; exact ⟨k, fun y => ⟨_, (DFunLike.congr_fun j y).symm⟩⟩

def tubularNeighborhood := interior (Set.ofPred p.SubmersiveAt)

omit [T2Space Y] in
lemma mem_tubularNeighborhood (x : Y) : e x ∈ p.tubularNeighborhood := by
  have i := p.eventually_smooth_nearestPoint x; apply mem_interior_iff_mem_nhds.mpr
  let v := e x; let c := ofChartAt V Y x; have h := mem_ofChartAt_source V Y x
  have u := c.contMDiffAt (x := R (e x)) ((p.nearestPoint_apply x).symm ▸ h)
  let d := fderiv ℝ (c ∘ R) v
  have a (y : W) (m : R y ∈ c.source) (r : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, V) ∞ R y) :
     Surjective (fderiv ℝ (c ∘ R) y) ↔ Surjective (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, V) R y) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (c.mdifferentiableAt (by simp) m) (r.mdifferentiableAt (by simp))]
    refine ⟨fun u x => ?_, fun k => (c.tangentIso m).surjective.comp k⟩
    obtain ⟨z, g⟩ := u ((c.tangentIso m) x); exact ⟨_, (c.tangentIso m).injective g⟩
  have r : R v ∈ c.source := by unfold v; rw [p.nearestPoint_apply]; exact h
  filter_upwards [i, (p.continuousAt_nearestPoint x).eventually (c.open_source.eventually_mem r),
      eventually_surjective_fderiv (V := V) ((a v r (i.self_of_nhds)).mpr
        (p.submersiveAt_image x).2) (u.comp v (i.self_of_nhds)).contDiffAt] with y i m z
  exact ⟨i, (a y m i).1 z⟩

end SmoothEuclideanEmbedding
namespace EmbeddedLoop
open scoped unitInterval

private local instance u : Fact (Module.finrank ℝ ℂ=1+1) := ⟨by norm_num⟩
lemma smooth_snd : ContMDiff 𝓘(ℝ, ℝ × Skein.Euclidean 1) (𝓡 1) ∞ (Prod.snd : ℝ× Circle→ Circle) :=
  Straightening.TimeSpace.sm_snd

structure IsEmbeddingLoop (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type}
    [TopologicalSpace Y] [ChartedSpace V Y] (f : Circle→Y) :
    Prop where
  smooth : ContMDiff (𝓡 1) 𝓘(ℝ, V) ∞ f
  inj : Injective f
  immersion x : Injective (mfderiv (𝓡 1) 𝓘(ℝ, V) f x)

variable {r : Circle→Y} (g : IsEmbeddingLoop V r)

def ContractsTo (r : Circle→Y) (k : Y) :=
  ∃ h : I × Circle→ Y, Continuous h ∧ (∀ t, h (0, t) = r t) ∧ (∀ t, h (1, t) = k)

private def clampTime (s : ℝ) := projIcc 0 1 (by linarith) (3*s-1)

variable {e : Y→W} (p : SmoothEuclideanEmbedding (P := V) e) {k : Y}
include g
omit [T2Space Y] in
lemma exists_smooth_contraction_in_tube (w : ContractsTo r k) : ∃ t : ℝ × Circle → W,
    ContMDiff 𝓘(ℝ, ℝ× Skein.Euclidean 1) 𝓘(ℝ, W) ∞ t ∧ (∀ u, t (0, u) = e (r u)) ∧
      (∀ u, t (1, u) = e k) ∧ range t ⊆ p.tubularNeighborhood := by
  obtain ⟨t, i, k₁, k₂⟩ := w; let v (x : ℝ × Circle) := e (t (clampTime x.1, x.2))
  let q : Continuous v := p.smooth.continuous.comp (i.comp ((by unfold clampTime; fun_prop : Continuous (fun p : ℝ×Circle => clampTime p.1)).prodMk continuous_snd))
  have a (x : ℝ × Circle) (m : x.1 < 1/3) : v x = e (r x.2) := by
    unfold v; rw [show clampTime x.1 = 0 from ?_, k₁ x.2]; unfold clampTime; rw [projIcc_of_le_left _ (by linarith : 3*x.1-1 ≤ _)]; rfl
  have d (x : ℝ × Circle) (m : 2/3 < x.1) : v x = e k := by
    unfold v; rw [show clampTime x.1 = 1 from ?_, k₂]; unfold clampTime; rw [projIcc_of_right_le _ (by linarith : 1 ≤ 3*x.1-1)]; rfl
  have h :=
    (isCompact_range p.smooth.continuous).exists_cthickening_subset_open
      (t := p.tubularNeighborhood) isOpen_interior (range_subset_iff.mpr
        (p.mem_tubularNeighborhood ·))
  obtain ⟨ε, H, K⟩ := h
  let S : Set (ℝ × Circle) := Prod.fst ⁻¹' ({0} ∪ {1}); let O : Set (ℝ × Circle) := Prod.fst ⁻¹' (Iio (1/3) ∪ Ioi (2/3)); have s : IsOpen O := (isOpen_Iio.union isOpen_Ioi).preimage continuous_fst
  obtain ⟨b,u,v',-⟩ := q.exists_contMDiff_approx_and_eqOn («I»:=𝓘(ℝ,ℝ × Skein.Euclidean 1)) (n:=⊤) (S:=S) (ε:=fun _=>ε) continuous_const (fun _=> H) ((isClosed_singleton.union isClosed_singleton).preimage continuous_fst)
    (s.mem_nhdsSet.mpr (preimage_mono (union_subset_union (singleton_subset_iff.mpr (by norm_num)) (singleton_subset_iff.mpr (by norm_num))))) (show ContMDiffOn 𝓘(ℝ, ℝ×Skein.Euclidean 1) 𝓘(ℝ, W) ∞ v O from fun x m => by
      rcases m with m|m
      · apply ContMDiffAt.contMDiffWithinAt; apply (p.smooth.comp (g.smooth.comp smooth_snd)).contMDiffAt.congr_of_eventuallyEq; exact (continuousAt_fst.eventually (isOpen_Iio.eventually_mem m)).mono (fun y h => a y h)
      apply ContMDiffAt.contMDiffWithinAt; apply contMDiffAt_const.congr_of_eventuallyEq; exact (continuousAt_fst.eventually (isOpen_Ioi.eventually_mem m)).mono (fun y h => d y h))
  refine ⟨b, b.contMDiff, fun x => (v' (show ((0 : ℝ), x) ∈ S from Or.inl rfl)).trans
      (a (0, x) (by norm_num)), fun x => (v' (show ((1 : ℝ), x) ∈ S from Or.inr rfl)).trans
      (d (1, x) (by norm_num)), ?_⟩
  rintro x ⟨y, rfl⟩; exact K (thickening_subset_cthickening _ _ (ball_subset_thickening (mem_range_self (t (clampTime y.1, y.2))) ε (u y)))

end EmbeddedLoop

end

end OAI.Geometry.Manifold

namespace OAI.Geometry.Manifold.EmbeddedLoop

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph _root_.Topology MeasureTheory
noncomputable section

open Skein.SeparatingCut Skein.SeparatingCut.Straightening
open scoped Skein.SeparatingCut.Straightening
variable {V W Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [TopologicalSpace Y] [ChartedSpace V Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [Nonempty Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
      [T2Space Y] [CompactSpace Y]
variable {e : Y→W} (p : SmoothEuclideanEmbedding (P := V) e)
variable {F : ℝ × Circle→ W} (H : ContMDiff 𝓘(ℝ, ℝ×Skein.Euclidean 1) 𝓘(ℝ, W) ∞ F)
  (c : SmoothPartialEquiv V V Y V)
local notation "Ω" => W × W × W
namespace Perturbation

variable (F)
-- Scalars of displacement, preserving the sphere chart downstairs.
private def realPart (s : Circle) : ℝ := (s : ℂ).re

private def imagPart (s : Circle) : ℝ := (s : ℂ).im
private local instance u : Fact (Module.finrank ℝ ℂ=1+1) := ⟨by norm_num⟩
@[simp] lemma realPart_exp (x : ℝ) : realPart (Circle.exp x) = Real.cos x := by
  simp [realPart, Circle.coe_exp, Complex.exp_mul_I , ← Complex.ofReal_cos]

@[simp] lemma imagPart_exp (x : ℝ) : imagPart (Circle.exp x) = Real.sin x := by
  simp [imagPart, Circle.coe_exp, Complex.exp_mul_I , ← Complex.ofReal_sin]

def displacement (k : Ω) (z : Circle) := k.1+realPart z • k.2.1 + imagPart z • k.2.2

def perturb (a : Ω) (s : ℝ × Circle) := F s+s.1 • displacement a s.2

include H in
omit [FiniteDimensional ℝ W] in
lemma continuous_perturb : Continuous (fun p : Ω × ℝ × Circle => perturb F p.1 p.2) := by
  unfold perturb displacement realPart imagPart; have e := H.continuous; fun_prop

include H in
omit [FiniteDimensional ℝ W] in
lemma smooth (A : Ω) : ContMDiff 𝓘(ℝ, ℝ×Skein.Euclidean 1) 𝓘(ℝ, W) ∞ (perturb F A) :=
  H.add (Straightening.TimeSpace.sm_fst.smul
      ((contMDiff_const.add (((Complex.reCLM.contMDiff.comp contMDiff_coe_sphere).comp
          smooth_snd).smul contMDiff_const)).add
    (((Complex.imCLM.contMDiff.comp contMDiff_coe_sphere).comp smooth_snd).smul contMDiff_const)))

omit [FiniteDimensional ℝ W] in
@[simp] lemma perturb_at_zero (k : Ω) (z : Circle) : perturb F k (0, z) = F (0, z) := by
  simp [perturb]

omit [FiniteDimensional ℝ W] in
@[simp] lemma perturb_zero (z) : perturb F 0 z = F z := by simp [perturb, displacement]

local notation "Q"=> Ω × ℝ × ℝ

def familyAtAngle (x : ℝ×ℝ) := F (x.1, Circle.exp x.2)

def perturbAtAngle (x : Q) := perturb F x.1 (x.2.1, Circle.exp x.2.2)
include H
omit [FiniteDimensional ℝ W] in
lemma smooth_familyAtAngle : ContDiff ℝ ∞ (familyAtAngle F) := by
  apply contMDiff_iff_contDiff.mp
  exact H.comp (show ContMDiff 𝓘(ℝ, ℝ×ℝ) 𝓘(ℝ, ℝ×Skein.Euclidean 1) ∞ (fun z :
        ℝ ×ℝ => (z.1, Circle.exp z.2)) from fun z => Straightening.TimeSpace.pair_sm
      contDiff_fst.contMDiff.contMDiffAt (contMDiff_circleExp.contMDiffAt.comp _
        contDiff_snd.contMDiff.contMDiffAt))

omit [FiniteDimensional ℝ W] in
lemma smooth_perturbAtAngle : ContDiff ℝ ∞ (perturbAtAngle F) := by
  unfold perturbAtAngle perturb displacement; simp_rw [realPart_exp, imagPart_exp]; have h := (smooth_familyAtAngle F H).comp (contDiff_snd (E := Ω))
  change ContDiff ℝ ∞ (fun x : Q => familyAtAngle F x.2 + _); fun_prop
omit H

variable {F}

variable (F)

abbrev InTube (x : Q) := perturbAtAngle F x ∈ p.tubularNeighborhood

include H in
omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
omit [FiniteDimensional ℝ W] in
lemma isOpen_inTube : IsOpen (Set.ofPred (InTube p F)) :=
  isOpen_interior.preimage (smooth_perturbAtAngle F H).continuous

def projectToChart (w : W) := c (p.nearestPoint w)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
lemma projectToChart_submersion {w} (v : w ∈ p.tubularNeighborhood)
    (m : p.nearestPoint w ∈ c.source) :
    ContDiffAt ℝ ∞ (projectToChart p c) w ∧ Surjective (fderiv ℝ (projectToChart p c) w) := by
  have k := (show p.SubmersiveAt w from (interior_subset (s := Set.ofPred p.SubmersiveAt) v))
  refine ⟨( (c.contMDiffAt m).comp w k.1).contDiffAt, ?_⟩
  change Surjective (fderiv ℝ (c ∘ p.nearestPoint) w); rw [← mfderiv_eq_fderiv, show mfderiv _ _ _ _ = _ from mfderiv_comp w (c.mdifferentiableAt (by simp) m) (k.1.mdifferentiableAt (by simp))]
  exact (c.tangentIso m).surjective.comp k.2

variable {A : Ω} {s r u : ℝ}

omit [FiniteDimensional ℝ W] in
lemma displacement_add (z) (A B : Ω) (m : ℝ) :
    displacement (A+m • B) z = displacement A z+m • displacement B z := by
  unfold displacement; rw [smul_add, smul_add]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_add]; rw [smul_comm (realPart _), smul_comm (imagPart _)]; abel

def angularDerivative (B : Ω) (r : ℝ) := (-(Real.sin r)) • B.2.1+Real.cos r • B.2.2

omit [FiniteDimensional ℝ W] in
lemma hasDerivAt_displacement (B : Ω) (r : ℝ) :
    HasDerivAt (fun z : ℝ => displacement B (Circle.exp z)) (angularDerivative B r) r := by
  unfold displacement; simp_rw [realPart_exp, imagPart_exp]; exact (((Real.hasDerivAt_cos r).smul_const B.2.1).const_add B.1).add ((Real.hasDerivAt_sin r).smul_const B.2.2)
-- Tangent offset at base parameters increases linearly along Ω when keeping value fixed.
include H

def velocity (F : ℝ×Circle→W) (x : Q) :=
  (fderiv ℝ (familyAtAngle F) x.2 (0, 1) + x.2.1 • angularDerivative x.1 x.2.2)

omit [FiniteDimensional ℝ W] in
lemma hasDerivAt_perturbAtAngle (x : Q) :
    HasDerivAt (fun r => perturbAtAngle F (x.1, x.2.1, r)) (velocity F x) x.2.2 := by
  obtain ⟨p, s, r⟩ := x
  have u : HasDerivAt (fun z : ℝ => (s, z)) (0, 1) r :=
    ((hasDerivAt_const r s)).prodMk (hasDerivAt_id' r)
  exact (((smooth_familyAtAngle F H).differentiable (by simp) (s, r) |>.hasFDerivAt).comp_hasDerivAt
      r u).add ((hasDerivAt_displacement p r).const_smul s)

omit [FiniteDimensional ℝ W] in
lemma smoothAt_velocity {x : Q} : ContDiffAt ℝ ∞ (velocity F) x := by
  refine ContDiffAt.add ?_ ?_
  · exact ((ContDiffAt.fderiv (m:=∞) (n:=∞) (f := fun _ z => familyAtAngle F z) (g := Prod.snd)
          ((smooth_familyAtAngle F H).contDiffAt.comp (x, x.2) contDiffAt_snd) contDiffAt_snd
          (by simp))).clm_apply contDiffAt_const
  unfold angularDerivative; fun_prop
omit H
omit [FiniteDimensional ℝ W] in
lemma velocity_add (A B : Ω) (s r t : ℝ) :
    velocity F (A+t • B, s, r) = velocity F (A, s, r)+t • s • angularDerivative B r := by
  unfold velocity angularDerivative; dsimp; simp only [smul_add]; rw [smul_comm (-(Real.sin r)), smul_comm (Real.cos r), smul_comm s t, smul_comm s t];
  abel
-- Linearity displacement for jets. full range.
omit [FiniteDimensional ℝ W] in
lemma derivative_choice (r) (w : W) :
    ∃ k : Ω, displacement k (Circle.exp r) = 0 ∧ angularDerivative k r = w := by
  let a := Real.cos r; let b := Real.sin r; refine ⟨(0, -b • w, a • w), ?_, ?_⟩
  · unfold displacement; dsimp; rw [realPart_exp, imagPart_exp]; change (0 : W)+a • (-b) • w + b • a • w = _; simp only [neg_smul, smul_neg, zero_add]; rw [smul_comm]; abel
  change (-b) • (-b) • w + a • a • w = _; rw [smul_smul, smul_smul, ← _root_.add_smul, show -b * -b + a*a = 1 by nlinarith [show a^2+b^2 = 1 from Real.cos_sq_add_sin_sq _], one_smul]

omit [FiniteDimensional ℝ W] in
lemma collision_choice {r s} (m : Circle.exp r ≠ Circle.exp s) (w : W) :
    ∃ k : Ω, displacement k (Circle.exp r) = w ∧ displacement k (Circle.exp s) = 0 := by
  let a := Real.cos s; let b := Real.sin s; let c := Real.cos r; let d := Real.sin r
  by_cases t : c ≠ a
  · let A := (c-a)⁻¹ • w; refine ⟨(-a • A, A, 0), ?_, ?_⟩
    · unfold displacement; dsimp; rw [realPart_exp, smul_zero, add_zero]; change -a • _+ c • A = _; rw [add_comm, neg_smul, ← sub_eq_add_neg, ← sub_smul]; exact smul_inv_smul₀ (sub_ne_zero.mpr t) w
    unfold displacement; dsimp; rw [realPart_exp, smul_zero, add_zero]; exact (neg_smul a A).symm ▸ neg_add_cancel _
  have v : d ≠ b :=
    fun x => m (Subtype.ext (Complex.ext (realPart_exp r|>.trans ((of_not_not t).trans
            (realPart_exp s).symm)) (imagPart_exp r|>.trans (x.trans (imagPart_exp s).symm))))
  let B := (d-b)⁻¹ • w; refine ⟨(-b • B, 0, B), ?_, ?_⟩
  · unfold displacement; dsimp; rw [imagPart_exp, smul_zero, add_zero]; change -b • B + d • B = _; rw [add_comm, neg_smul, ← sub_eq_add_neg, ← sub_smul]; exact smul_inv_smul₀ (sub_ne_zero.mpr v) w
  unfold displacement; dsimp; rw [imagPart_exp, smul_zero, add_zero]; exact (neg_smul b B).symm ▸ neg_add_cancel _

end Perturbation

end

end OAI.Geometry.Manifold.EmbeddedLoop

/-! Certified sparsity of bad parameters. -/

namespace OAI.Geometry.Manifold.EmbeddedLoop

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph _root_.Topology MeasureTheory
noncomputable section

open Skein.SeparatingCut Skein.SeparatingCut.Straightening Perturbation
open scoped Skein.SeparatingCut.Straightening
variable {V W Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [TopologicalSpace Y] [ChartedSpace V Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [Nonempty Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
      [T2Space Y] [CompactSpace Y]
variable {e : Y→W} (p : SmoothEuclideanEmbedding (P := V) e)
variable (F : ℝ × Circle→ W) (H : ContMDiff 𝓘(ℝ, ℝ×Skein.Euclidean 1) 𝓘(ℝ, W) ∞ F)
  (c : SmoothPartialEquiv V V Y V)
local notation "Ω" => W × W × W
local notation "Q"=> Ω × ℝ × ℝ
local notation "J"=> Q × ℝ

def projectFamily (A : Ω) (z : ℝ×Circle) := p.nearestPoint (Perturbation.perturb F A z)

private abbrev projectedAtAngle (x : Q) := projectFamily p F x.1 (x.2.1, Circle.exp x.2.2)

namespace ExceptionalParameters

abbrev InChart (x : Q) := projectedAtAngle p F x ∈ c.source

def InProjectionDomain (x : Q) := InTube p F x ∧ InChart p F c x

abbrev projectedCoordinates := projectToChart p c ∘ perturbAtAngle F

abbrev projectedVelocity (x : Q) : V :=
  (show W→L[ℝ]V from mfderiv 𝓘(ℝ, W) 𝓘(ℝ, V) p.nearestPoint (perturbAtAngle F x)) (velocity F x)

def chartVelocity (x : Q) := fderiv ℝ (projectToChart p c) (perturbAtAngle F x) (velocity F x)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
lemma submersiveAt_perturbAtAngle {x} (v : InTube p F x) : p.SubmersiveAt (perturbAtAngle F x) :=
  interior_subset (s := Set.ofPred p.SubmersiveAt) v

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
lemma chartVelocity_eq {x} (m : InProjectionDomain p F c x) :
    chartVelocity p F c x = c.tangent (projectedAtAngle p F x) (projectedVelocity p F x) := by
  change fderiv ℝ (c∘p.nearestPoint) (perturbAtAngle F x) _ = _
  erw [← mfderiv_eq_fderiv, mfderiv_comp (f := p.nearestPoint) (perturbAtAngle F x) (c.mdifferentiableAt (by simp) m.2) ((submersiveAt_perturbAtAngle p F m.1).1.mdifferentiableAt (by simp))]; rfl

include H
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
lemma smooth_projectedCoordinates {x} (m : InProjectionDomain p F c x) :
    ContDiffAt ℝ ∞ (projectedCoordinates p F c) x :=
  (smooth_projection m).1.comp x (smooth_perturbAtAngle F H).contDiffAt
where smooth_projection {x} (m : InProjectionDomain p F c x) := projectToChart_submersion p c m.1 m.2
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
lemma eventually_inProjectionDomain {x} (m : InProjectionDomain p F c x) :
    ∀ᶠ y in 𝓝 x, InProjectionDomain p F c y := by
  have q :=
    ((submersiveAt_perturbAtAngle p F m.1).1.continuousAt).comp
      (smooth_perturbAtAngle F H).continuous.continuousAt
  exact (isOpen_inTube p F H |>.eventually_mem m.1).and (q.eventually
      (c.open_source.eventually_mem m.2))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
lemma smooth_chartVelocity {x} (m : InProjectionDomain p F c x) :
    ContDiffAt ℝ ∞ (chartVelocity p F c) x := by
  have g := (smooth_perturbAtAngle F H).contDiffAt (x := x)
  let t : W := perturbAtAngle F x
  have e := (projectToChart_submersion p c m.1 m.2).1.comp (x, t) (f := Prod.snd) contDiffAt_snd
  exact (ContDiffAt.fderiv (n:=∞) (m:=∞) (f := fun _ z => projectToChart p c z) e g
      (by simp)).clm_apply (smoothAt_velocity F H)

omit H
private lemma hasDerivAt_affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    HasDerivAt (fun x : ℝ => a+x • b) b 0 := by
  convert! ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a using 1; simp

omit [FiniteDimensional ℝ W] in
lemma perturbAtAngle_add (A B : Ω) (x : ℝ) (z : ℝ×ℝ) :
    perturbAtAngle F (A+x • B, z) = perturbAtAngle F (A, z)+x • z.1 • displacement B
      (Circle.exp z.2) := by
  unfold perturbAtAngle Perturbation.perturb; dsimp; rw [displacement_add, smul_add, smul_comm x z.1]; abel

include H
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
lemma surjective_deriv_chartVelocity {A s r} (m : InProjectionDomain p F c (A, s, r)) (k : s ≠ 0) :
    Surjective (fderiv ℝ (chartVelocity p F c) (A, s, r)) := by
  intro z
  let K : Q := (A, s, r)
  let L := fderiv ℝ (projectToChart p c) (perturbAtAngle F K)
  obtain ⟨u, g⟩ := (projectToChart_submersion p c m.1 m.2).2 z
  obtain ⟨B, b, w⟩ := derivative_choice r (s⁻¹ • u)
  let v (x : ℝ) := ((A+x • B), (s, r))
  have i : v 0=K := by simp [v,K]
  have y (x) : chartVelocity p F c (v x) = chartVelocity p F c K+x • z := by
    change fderiv ℝ _ (perturbAtAngle F (A+ x • B, _)) _ = L _+ _
    rw [perturbAtAngle_add, b]; simp only [smul_zero, add_zero];
    change L (velocity F (A+x • B, s, r)) = _
    rw [velocity_add F A B, w, map_add, smul_inv_smul₀ k, map_smul, show L u = z from g]
  let t := chartVelocity p F c
  refine ⟨(B, 0), (?_ : fderiv ℝ t K _ = z)⟩
  have vD := (((smooth_chartVelocity p F H c m).differentiableAt (by simp)).hasFDerivAt)
  have D : HasFDerivAt t (fderiv ℝ t K) (v 0) := by rw [i]; exact vD
  have h :=
    D.comp_hasDerivAt (f := v) 0 (show HasDerivAt v (B, (0, 0)) 0 from (hasDerivAt_affine A
          B).prodMk (hasDerivAt_const (x := (0 : ℝ)) (s, r)))
  exact (h.congr_of_eventuallyEq (f₁ := fun x => t K+x • z)
      (Eventually.of_forall fun x => (y x).symm)).unique (hasDerivAt_affine _ _)

variable {z : J}

def left (z : J) : Q := z.1

def right (z : J) : Q := (z.1.1, z.1.2.1, z.2)

def coordinateDifference (z : J) :=
  projectedCoordinates p F c (left z)-projectedCoordinates p F c (right z)

def Collision (z : J) :=
  InTube p F (left z) ∧ InTube p F (right z) ∧ Circle.exp z.1.2.2 ≠ Circle.exp z.2 ∧
    projectedAtAngle p F (left z) = projectedAtAngle p F (right z)

omit H in
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
lemma coordinateDifference_eq_zero {z : J} (M : Collision p F z) :
    coordinateDifference p F c z = 0 :=
  sub_eq_zero.mpr (congrArg c M.2.2.2)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
lemma smooth_coordinateDifference {z : J} (s : InProjectionDomain p F c (left z))
    (t : InProjectionDomain p F c (right z)) :
    ContDiffAt ℝ ∞ (coordinateDifference p F c) z :=
  ((smooth_projectedCoordinates p F H c s).comp z contDiffAt_fst).sub ((smooth_projectedCoordinates p F H c t).comp z (f := right) (by unfold right; fun_prop))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
lemma surjective_deriv_coordinateDifference {A s r u} (a : Collision p F ((A, s, r), u))
    (m : InChart p F c (right ((A, s, r), u))) (k : s ≠ 0) :
    Surjective (fderiv ℝ (coordinateDifference p F c) ((A, s, r), u)) := by
  intro z
  let K : J := ((A, s, r), u); have h : InProjectionDomain p F c (left K) := ⟨a.1, by unfold InChart K; rw [a.2.2.2]; exact m⟩
  have t : InProjectionDomain p F c (right K) := ⟨a.2.1, m⟩
  obtain ⟨w, pw⟩ := (projectToChart_submersion p c (w := perturbAtAngle F (left K)) h.1 h.2).2 z
  obtain ⟨B, j, d⟩ := collision_choice (r := r) (s := u) a.2.2.1 (s⁻¹ • w)
  let v (x : ℝ) : J := ((A+x• B,s,r),u); have i : v 0=K := by simp [v,K]
  let b := perturbAtAngle F (A, s, r)
  have q (x : ℝ) : perturbAtAngle F (left (v x)) = b+x • w := by
    change perturbAtAngle F (A+x • B, _) = perturbAtAngle F (A, _)+ _; rw [perturbAtAngle_add, j, smul_inv_smul₀ k]
  let T := projectedCoordinates p F c (right K)
  have e (x : ℝ) : coordinateDifference p F c (v x) = projectToChart p c (b+x • w)-T := by
    unfold coordinateDifference projectedCoordinates; rw [comp_apply, q, comp_apply]; change _- projectToChart p c (perturbAtAngle F (A+x • B, s, u)) = _; rw [perturbAtAngle_add, d]; simp; rfl
  have um : b=(fun x : ℝ=> b+x • w) 0 := by simp
  have d := (projectToChart_submersion p c h.1 h.2).1.differentiableAt (by simp)
  have dj : HasFDerivAt (projectToChart p c) (fderiv ℝ (projectToChart p c) b) ( (fun x : ℝ=> b+x • w) 0) := by rw [← um]; exact d.hasFDerivAt
  have wD := (dj.comp_hasDerivAt (f := fun x : ℝ => b+x • w) 0 (hasDerivAt_affine b w)).sub_const T
  have h₁ :
      HasFDerivAt (coordinateDifference p F c) (fderiv ℝ (coordinateDifference p F c) K) (v 0) :=
    i.symm ▸ ((smooth_coordinateDifference p F H c h t).differentiableAt (by simp)).hasFDerivAt
  let arg : J := ((B, (0, 0)), 0)
  have t' :=
    h₁.comp_hasDerivAt 0 (show HasDerivAt v arg 0 from ((hasDerivAt_affine A B).prodMk
          (hasDerivAt_const 0 (s, r))).prodMk (hasDerivAt_const ..))
  exact ⟨arg, (t'.unique (wD.congr_of_eventuallyEq (f₁ := coordinateDifference p F c ∘ v)
          (Eventually.of_forall e))).trans pw⟩

variable [MeasurableSpace W] [BorelSpace W]
variable (n : 3 < Module.finrank ℝ V)
local notation "μ"=> Measure.addHaar (G:=Ω)
def zeroVelocityLocus : Set Q := { x | x.2.1≠0 ∧ InTube p F x ∧ projectedVelocity p F x=0 }

def collisionLocus : Set J := { x | x.1.2.1≠0 ∧ Collision p F x }
include n
omit [T2Space Y] in
lemma measure_zeroVelocity_parameters_zero : μ (Prod.fst '' (zeroVelocityLocus p F)) = 0 := by
  refine SubmersionNullImage.image_null_of_local_submersion μ (K := zeroVelocityLocus p F) (F := V) (ContinuousLinearMap.fst ℝ _ _) (by rw [Module.finrank_prod, Module.finrank_prod (M := ℝ)]; simp only [Module.finrank_self]; omega) fun a s => ?_
  let c := ofChartAt V Y (projectedAtAngle p F a); let m : InProjectionDomain p F c a := ⟨s.2.1, mem_ofChartAt_source ..⟩
  refine ⟨chartVelocity p F c, (eventually_inProjectionDomain p F H c m).mono fun x
      h => smooth_chartVelocity p F H c h, surjective_deriv_chartVelocity p F H c (by exact m) s.1,
      ?_⟩
  filter_upwards [eventually_inProjectionDomain p F H c m] with x i h
  rw [chartVelocity_eq p F c i, h.2.2]; exact map_zero _

omit [T2Space Y] in
lemma measure_collision_parameters_zero : μ ((fun (x : J) => x.1.1) '' collisionLocus p F) = 0 := by
  refine SubmersionNullImage.image_null_of_local_submersion μ (K := collisionLocus p F)
    ((ContinuousLinearMap.fst ℝ Ω (ℝ ×ℝ)).comp (ContinuousLinearMap.fst ℝ _ _)) (F := V)
    (by rw [Module.finrank_prod, Module.finrank_prod (M := Ω), Module.finrank_prod (M := ℝ)]; simp only [Module.finrank_self]; omega) ?_
  intro a s; let c := ofChartAt V Y (projectedAtAngle p F (left a)); have m : Collision p F a := s.2
  have v : InProjectionDomain p F c (left a) := ⟨m.1, mem_ofChartAt_source ..⟩; have w : InProjectionDomain p F c (right a) := ⟨m.2.1, by unfold InChart; rw [← m.2.2.2]; exact v.2⟩
  refine ⟨coordinateDifference p F c, ?_, surjective_deriv_coordinateDifference p F H c m w.2 s.1,
      Eventually.of_forall fun y k => coordinateDifference_eq_zero p F c k.2⟩
  exact (( (continuousAt_fst (p := a)).eventually (eventually_inProjectionDomain p F H c v)).and ((show ContinuousAt right a from by unfold right; fun_prop).eventually (eventually_inProjectionDomain p F H c w))).mono fun x h => smooth_coordinateDifference p F H c h.1 h.2
omit n
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y]
  [MeasurableSpace W] [BorelSpace W] in
lemma hasDerivAt_projectedCoordinates (B : Ω) (x s) (i : InProjectionDomain p F c (B, s, x)) :
    HasDerivAt (fun r => projectedCoordinates p F c (B, s, r)) (chartVelocity p F c (B, s, x)) x :=
  ((projectToChart_submersion p c i.1 i.2).1.differentiableAt
      (by simp) |>.hasFDerivAt).comp_hasDerivAt x (hasDerivAt_perturbAtAngle F H (B, s, x))

end ExceptionalParameters

end

end OAI.Geometry.Manifold.EmbeddedLoop

namespace OAI.Geometry.Manifold.EmbeddedLoop

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph _root_.Topology Metric
  MeasureTheory
noncomputable section

open Skein.SeparatingCut Skein.SeparatingCut.Straightening
open scoped Skein.SeparatingCut.Straightening
variable {V W Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [TopologicalSpace Y] [ChartedSpace V Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [Nonempty Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
      [T2Space Y] [CompactSpace Y]
variable {e : Y→W} (p : SmoothEuclideanEmbedding (P := V) e)
variable {F : ℝ × Circle→ W} (H : ContMDiff 𝓘(ℝ, ℝ×Skein.Euclidean 1) 𝓘(ℝ, W) ∞ F)
    {f : Circle→Y} (a : IsEmbeddingLoop V f) (n : 3 < Module.finrank ℝ V)
variable {k : Y} {U : Set Y}
open Perturbation ExceptionalParameters Skein.Sector

local notation "Ω"=> W × W × W
-- Small motions relative to arbitrary homotopy.
variable (F)

def StaysInTube (A : Ω) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ i : Circle, Perturbation.perturb F A (x, i) ∈ p.tubularNeighborhood

variable {F} {A : Ω}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
include H in

lemma eventually_smooth_projectFamily {A : W × W × W} {s} (v : Perturbation.perturb F A s ∈
      p.tubularNeighborhood) :
    ∀ᶠ x in 𝓝 s, ContMDiffAt (𝓘(ℝ, ℝ×Skein.Euclidean 1)) (𝓘(ℝ, V)) ∞ (projectFamily p F A) x := by
  filter_upwards [(smooth F H A).continuous.continuousAt.eventually
      (isOpen_interior.eventually_mem v)] with x m
  exact (show p.SubmersiveAt _ from interior_subset (s := Set.ofPred p.SubmersiveAt) m).1.comp x
    (smooth F H A).contMDiffAt
include H
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] in
lemma smooth_slice {A : W × W × W} (t) (i : t ∈ Icc (0 : ℝ) 1) (s : StaysInTube p F A) :
    ContMDiff (𝓡 1) 𝓘(ℝ, V) ∞ (projectFamily p F A ∘ Prod.mk t) :=
  fun x => (eventually_smooth_projectFamily p H (s t i x)).self_of_nhds.comp x (f := Prod.mk t)
    (Straightening.TimeSpace.smooth_base t).contMDiffAt

variable [MeasurableSpace W] [BorelSpace W]

omit [MeasurableSpace W] [BorelSpace W] in
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [T2Space Y] in
lemma immersion_of_velocity_ne_zero {A : W × W × W} {x t : ℝ} (i : t ∈ Icc (0 : ℝ) 1)
    (s : StaysInTube p F A)
    (p' : projectedVelocity p F (A, t, x) ≠ 0) : Injective (mfderiv (𝓡 1) 𝓘(ℝ, V)
        (projectFamily p F A ∘ Prod.mk t) (Circle.exp x)) := by
  let y := Circle.exp x; let f := projectFamily p F A ∘ Prod.mk t
  let Q := Meridian.Arc.chart x; let c := ofChartAt V Y (f y)
  have u : x ∈ Q.source := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have v : InProjectionDomain p F c (A, t, x) := ⟨s t i y, mem_ofChartAt_source ..⟩
  let g := c ∘ f ∘ Q
  let d := fderiv ℝ g x
  have h : Injective d := by
    rw [show d = ContinuousLinearMap.toSpanSingleton ℝ _ from (hasDerivAt_projectedCoordinates p F H
          c A x t v).hasFDerivAt.fderiv]
    have k : chartVelocity p F c (A, t, x) ≠ 0 := by
      rw [ExceptionalParameters.chartVelocity_eq p F c v]; exact mt (fun i => (c.tangentIso v.2).injective (i.trans (map_zero _).symm)) p'
    intro q r v'
    exact (smul_left_injective ℝ k) v'
  let K := (smooth_slice p H t i s).mdifferentiable (by simp) y
  have l : d = (c.tangent (f y)).comp ((mfderiv (𝓡 1) 𝓘(ℝ, V) f y).comp (Q.tangent x)) := by
    unfold d g; erw [← mfderiv_eq_fderiv, mfderiv_comp x (c.mdifferentiableAt (by simp) v.2) (K.comp x (Q.mdifferentiableAt (by simp) u)), mfderiv_comp x K (Q.mdifferentiableAt (by simp) u)]; rfl
  change Injective (mfderiv _ _ f y)
  intro g h' v; obtain ⟨z, rfl⟩ := (Q.tangentIso u).surjective g; obtain ⟨w, rfl⟩ := (Q.tangentIso u).surjective h'
  exact congrArg (Q.tangentIso u) (h (l ▸ congrArg (c.tangent (f y)) v))

variable {A : Ω}
include n p a
set_option maxHeartbeats 900000 in
omit [T2Space Y] in
private lemma exists_regular_parameter (r : ∀ x, F (0, x) = e (f x))
    (S : Set.ofPred (StaysInTube p F)∈𝓝 0) {U : Set Ω} (u : U ∈𝓝 0) :
    ∃ A ∈ U, StaysInTube p F A ∧ ∀ x ∈ Icc (0 : ℝ) 1, IsEmbeddingLoop V (projectFamily p F A ∘
        Prod.mk x) := by

  let D := {A : Ω| A∈ Prod.fst '' zeroVelocityLocus p F ∨ A∈ (fun x=> x.1.1) '' collisionLocus p F}
  have d : Measure.addHaar D = 0 :=
    measure_union_null (measure_zeroVelocity_parameters_zero p F H n)
      (measure_collision_parameters_zero p F H n)
  obtain ⟨ε, t, i⟩ := Metric.mem_nhds_iff.mp (inter_mem u S)
  obtain ⟨A, h, g⟩ :=
    Set.not_subset.mp (show ¬ball (0:Ω) ε ⊆ D from fun i => isOpen_ball.measure_ne_zero _
        (nonempty_ball.mpr t) (measure_mono_null i d))
  obtain ⟨u, s⟩ := i h; use A, u, s
  intro x k; by_cases v : x = 0; subst x
  · refine (show projectFamily p F A ∘ Prod.mk 0 =
        f from funext fun z => by simp [projectFamily, r]) ▸ a
  constructor
  · exact smooth_slice p H x k s
  · intro y z i; by_contra m
    let t := Complex.arg (y : ℂ); let u := Complex.arg (z : ℂ)
    have j : Circle.exp t = y := Circle.exp_arg _
    have l : Circle.exp u = z := Circle.exp_arg _
    exact g (Or.inr ⟨((A, x, t), u), ⟨v, s x k _, s x k _, fun r => m (j.symm.trans (r.trans l)),
      (congrArg (projectFamily p F A ∘ Prod.mk x) j).trans (i.trans (congrArg (projectFamily p F A ∘ Prod.mk x) l).symm)⟩, rfl⟩)
  intro y; rw [← Circle.exp_arg y];
  exact immersion_of_velocity_ne_zero p H k s (fun i => g (Or.inl ⟨(A, x, Complex.arg (y : ℂ)),
          ⟨v, s x k _, i⟩, rfl⟩))

omit H in
omit [T2Space Y] in
lemma exists_isotopy_into_nhds (j : U∈𝓝 k) (w : ContractsTo f k) :
    ∃ t : ℝ×Circle→Y, t ∘ Prod.mk 0 = f ∧
    range (t ∘ Prod.mk 1) ⊆ U ∧ (∀ x ∈ Icc (0 : ℝ) 1, IsEmbeddingLoop V (t ∘ Prod.mk x) ∧ ∀ u :
        Circle, ∀ᶠ z in 𝓝 (x, u), ContMDiffAt 𝓘(ℝ, ℝ×Skein.Euclidean 1) 𝓘(ℝ, V) ∞ t z) := by
  obtain ⟨F, i, m, q, g⟩ := exists_smooth_contraction_in_tube a p w
  let v : IsCompact ((Icc (0 : ℝ) 1) ×ˢ (univ : Set Circle)) := isCompact_Icc.prod isCompact_univ
  have s : ∀ᶠ A in 𝓝 (0:Ω), StaysInTube p F A := by
    let b := (Perturbation.continuous_perturb F i).continuousOn (s:=univ); let W := {z : Ω× ℝ ×Circle| Perturbation.perturb F z.1 z.2∈p.tubularNeighborhood}
    obtain ⟨U, V, d, _, r, h, s⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:Ω))) v
      ((isOpen_interior.preimage (Perturbation.continuous_perturb F i)) : IsOpen W) (by rintro ⟨z, t⟩ ⟨j, v⟩; exact (show Perturbation.perturb F z t ∈ p.tubularNeighborhood from by rw [show z = 0 from j, Perturbation.perturb_zero]; exact g (mem_range_self _)))
    exact (d.eventually_mem (r rfl)).mono fun A i r d t => s (show (A, r, t) ∈
        _ from ⟨i, h ⟨d, trivial⟩⟩)
  have t : ∀ᶠ A in 𝓝 (0:Ω), ∀ i : Circle, projectFamily p F A (1, i) ∈ U := by
    apply tube_around (p := fun z => projectFamily p F z.1 (1, z.2) ∈ U)
    intro z; let T := (Perturbation.continuous_perturb F i).continuousAt.comp (x := ((0:Ω), z)) (f := fun p : Ω×Circle => (p.1, (1 : ℝ), p.2)) ((continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousAt)
    apply T.eventually (p := fun b => p.nearestPoint b ∈ U)
    change _ ∈ 𝓝 (Perturbation.perturb F 0 (1, z)); rw [Perturbation.perturb_zero, q]
    exact (p.continuousAt_nearestPoint k).eventually ( (p.nearestPoint_apply k).symm ▸ j)
  obtain ⟨A,S,V,h'⟩ := exists_regular_parameter p i a n m s (U:={A|∀ i : Circle,projectFamily p F A (1,i)∈ U}) t
  exact ⟨projectFamily p F A, funext (fun x => by unfold comp projectFamily; rw [Perturbation.perturb_at_zero, m, p.nearestPoint_apply]), range_subset_iff.mpr S, fun x t => ⟨h' x t, fun v => eventually_smooth_projectFamily p i (V x t v)⟩⟩

end

end OAI.Geometry.Manifold.EmbeddedLoop
