import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import OAI.Geometry.Skein.Khovanov.RegularProjection

/-!
Nearest-point projection onto a compact smooth Euclidean embedding is smooth near the embedded
image.
-/

namespace OAI.Geometry.Manifold

open scoped ContDiff _root_.Topology _root_.Manifold Function Real RealInnerProductSpace
  InnerProduct
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

variable {P Y W : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [TopologicalSpace Y] [ChartedSpace P Y] [T2Space Y] [CompactSpace Y] [Nonempty Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ P]

structure SmoothEuclideanEmbedding (e : Y→W) : Prop where
  embeds : IsEmbedding e
  smooth : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, W) ∞ e
  injective_mfderiv : ∀ x, Injective (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, W) e x)

namespace SmoothEuclideanEmbedding
variable {e : Y→W} (p : SmoothEuclideanEmbedding (P := P) e)
include p

omit [T2Space Y] [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] in
lemma exists_closest (w : W) : ∃ y : Y, ∀ x, dist (e y) w ≤ dist (e x) w := by
  obtain ⟨x, _, k⟩ :=
    isCompact_univ.exists_isMinOn (s := (univ : Set Y)) univ_nonempty
      (p.smooth.continuous.dist continuous_const).continuousOn
  exact ⟨x, fun x => k (Set.mem_univ _ )⟩

def nearestPoint (w : W) := (p.exists_closest w).choose

omit [T2Space Y] [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] in
lemma dist_nearestPoint_le (y : Y) (w : W) : dist (e (p.nearestPoint w)) w ≤ dist (e y) w :=
  (p.exists_closest w).choose_spec y

omit [T2Space Y] [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] in
@[simp] lemma nearestPoint_apply (x : Y) : p.nearestPoint (e x) = x :=
  p.embeds.injective (dist_le_zero.mp (by simpa using p.dist_nearestPoint_le x (e x)))

omit [T2Space Y] [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] in
lemma continuousAt_nearestPoint (x : Y) : ContinuousAt p.nearestPoint (e x) :=
  p.embeds.isInducing.continuousAt_iff.mpr (by
  rw [Metric.continuousAt_iff]; intro ε h
  refine ⟨ε/2, half_pos h, fun w v => ?_⟩; simp only [comp_apply, p.nearestPoint_apply]
  linarith [dist_triangle (e (p.nearestPoint w)) w (e x), p.dist_nearestPoint_le x w, dist_comm w (e x)])

variable (c : SmoothPartialEquiv P P Y P)

private abbrev inCoordinates := e ∘ c.symm

def normalEquation (c : SmoothPartialEquiv P P Y P) (z : W × P)  :=
  ((fderiv ℝ (inCoordinates (e := e) c) z.2)†) (inCoordinates (e := e) c z.2-z.1)

def normalMap (c : SmoothPartialEquiv P P Y P) (z : W×P) : W×P := (z.1, normalEquation (e := e) c z)

omit p [T2Space Y] [CompactSpace Y] [Nonempty Y] in
@[simp] lemma normalMap_at_embedding (y : P) :
    normalMap (e := e) c (inCoordinates (e := e) c y, y) = (inCoordinates (e := e) c y, 0) := by
  rw [normalMap, normalEquation]; simp
include p
omit [Nonempty Y] [CompactSpace Y] in

omit [T2Space Y] [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] in
lemma smooth_inCoordinates {x} (h : x ∈ c.target) : ContDiffAt ℝ ∞ (inCoordinates (e := e) c) x :=
  (p.smooth.contMDiffAt.comp x (c.symm.contMDiffAt h)).contDiffAt

open ContinuousLinearMap in
private def adjointMap : (P→L[ℝ]W)→L[ℝ] (W →L[ℝ] P) :=
  (adjoint (𝕜 := ℝ) (E := P) (F := W)).toContinuousLinearEquiv.toContinuousLinearMap

omit [Nonempty Y] [CompactSpace Y] in
omit [T2Space Y] in
lemma smooth_adjoint {x : W×P} (h : x.2 ∈ c.target) :
    ContDiffAt ℝ ∞ (fun p : W×P => (fderiv ℝ (inCoordinates (e := e) c) p.2)† ) x := by

  exact adjointMap.contDiff.contDiffAt.comp x (ContDiffAt.fderiv (m:=∞) (n:=∞)
      (f := fun _ y => inCoordinates (e := e) c y) (g := Prod.snd)
      ((smooth_inCoordinates p c h).comp (x, x.2) contDiffAt_snd) contDiffAt_snd (by simp))

omit [Nonempty Y] [CompactSpace Y] in
omit [T2Space Y] in
lemma smooth_normalMap {x : W×P} (h : x.2 ∈ c.target) : ContDiffAt ℝ ∞ (normalMap (e := e) c) x :=
  contDiffAt_fst.prodMk ((p.smooth_adjoint c h).clm_apply
      (((smooth_inCoordinates p c h).comp x contDiffAt_snd).sub contDiffAt_fst))

open Skein.Khovanov.DoublePoints

omit [Nonempty Y] [CompactSpace Y] in
omit [T2Space Y] in
lemma localDiffeomorph_normalMap {x} (h : x ∈ c.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, W×P) 𝓘(ℝ, W×P) ∞ (normalMap (e := e) c) (inCoordinates (e := e) c x,
        x) := by
  let d := fderiv ℝ (inCoordinates (e := e) c) x; let z : W×P := (inCoordinates (e := e) c x, x)
  let f := ContinuousLinearMap.fst ℝ W P; let s := ContinuousLinearMap.snd ℝ W P
  have g : Injective d := by
    unfold d
    rw [← mfderiv_eq_fderiv, inCoordinates,
      mfderiv_comp x (p.smooth.mdifferentiable (by simp) _) (c.symm.mdifferentiableAt (by simp) h)]
    exact (p.injective_mfderiv _).comp (c.symm.tangentIso h).injective
  let t := p.smooth_adjoint c (x := z) h; have k := t.differentiableAt (by simp)
  let u := (p.smooth_inCoordinates c h).differentiableAt (by simp); have i₁ : HasFDerivAt (inCoordinates (e := e) c ∘ s) (d.comp s) z := u.hasFDerivAt.comp z s.hasFDerivAt
  let r := fun v : W×P => inCoordinates (e := e) c v.2-v.1
  have i₂ :
      HasFDerivAt (normalMap (e := e) c) (f.prod (((d†).comp (d.comp s-f)) +
            (fderiv ℝ _ z).flip (r z))) z :=
    f.hasFDerivAt.prodMk (k.hasFDerivAt.clm_apply (i₁.sub f.hasFDerivAt))
  rw [show r z = 0 from sub_self _, map_zero, add_zero] at i₂
  apply trans_near rfl ((continuousAt_snd (p := z)).eventually
      (c.open_target.eventually_mem h) |>.mono fun _ t => smooth_normalMap p c t) i₂
  rintro ⟨a, b⟩ e; have v : a = 0 := congrArg Prod.fst e; cases v
  have q : (d†) (d b)=0 := by have g' := (show (d†) (d b - 0)=0 from congrArg Prod.snd e); simpa using g'
  exact Prod.ext rfl ((ContinuousLinearMap.adjoint_comp_self_injective_iff d|>.2 g)
      (q.trans (map_zero ((d†).comp d)).symm))

omit [T2Space Y] in
lemma normalMap_nearestPoint {z : W} (h : p.nearestPoint z ∈ c.source) :
    normalMap (e := e) c (z, c (p.nearestPoint z)) = (z, 0) := by
  let Q := c (p.nearestPoint z); have hc := c.mem_target h
  refine Prod.ext rfl ?_
  let d := fderiv ℝ (inCoordinates (e := e) c) Q; let n := inCoordinates (e := e) c Q-z
  let v := fun y => inCoordinates (e := e) c y-z; let a := fun y => ‖v y‖^2
  have t : HasFDerivAt a ((2 • innerSL ℝ n).comp d) Q := by
    exact (hasStrictFDerivAt_norm_sq n).hasFDerivAt.comp Q
      (((p.smooth_inCoordinates c hc).differentiableAt (by simp)).hasFDerivAt.sub_const z)
  have m : IsLocalMin a Q := by
    refine Eventually.of_forall fun s => ?_
    have k : c.symm Q = p.nearestPoint z := c.symm_apply_apply h
    change ‖e (c.symm Q)-z‖^2 ≤ ‖e (c.symm s)-z‖^2; rw [k, ← dist_eq_norm, ← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg (p.dist_nearestPoint_le _ _) _
  change (d†) n = 0
  rw [← inner_self_eq_zero (𝕜 := ℝ), ContinuousLinearMap.adjoint_inner_left]
  have u := DFunLike.congr_fun (m.hasFDerivAt_eq_zero t) ((d†) n)
  simp [two_smul] at u; linarith

omit [T2Space Y] in
lemma eventually_smooth_nearestPoint [IsManifold 𝓘(ℝ, P) ∞ Y] (x : Y) :
    ∀ᶠ y in 𝓝 (e x), ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, P) ∞ p.nearestPoint y := by
  let c := ofChartAt P Y x; let h := mem_ofChartAt_source P Y x
  let z := c x; let g := c.mem_target (x := x) h
  let f := normalMap (e := e) c
  have e₁ : inCoordinates (e := e) c z = e x := congrArg e (c.symm_apply_apply h)
  obtain ⟨b, i, k⟩ := localDiffeomorph_normalMap p c g; unfold z at e₁; change inCoordinates (e := e) c z = _ at e₁; rw [e₁] at i

  let F (w : W) := c.symm (b.symm (w, 0)).2
  have t : b (e x, z) = (e x, 0) := (k i).symm.trans (e₁ ▸ normalMap_at_embedding (e := e) c z)
  have j : (e x, (0 : P)) ∈ b.target := t ▸ b.mem_target i
  have d : b.symm (e x, 0) = (e x, z) := (congrArg b.symm t.symm).trans (b.symm_apply_apply i)
  have r : ContinuousAt (fun w : W => (w, c (p.nearestPoint w))) (e x) :=
    continuousAt_id.prodMk ((c.continuousAt (show p.nearestPoint (e x) ∈
            _ from (p.nearestPoint_apply x).symm ▸ h)).comp (p.continuousAt_nearestPoint x))
  have v : ∀ᶠ y in 𝓝 (e x), ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, P) ∞ F y := by
    let l : ContDiff ℝ ∞ (fun y : W => (y, (0 : P))) := contDiff_id.prodMk contDiff_const
    let m : Filter.Tendsto (fun y : W => (b.symm (y, (0 : P))).2) (𝓝 (e x)) (𝓝 z) :=
      (show (b.symm (e x, 0)).2 = z from congrArg Prod.snd d) ▸ (continuousAt_snd.comp
          (f := fun y : W => b.symm (y, (0 : P))) ((b.symm.continuousAt j).comp
            (f := fun y => (y, (0 : P))) l.continuous.continuousAt)).tendsto
    filter_upwards [m.eventually (c.open_target.eventually_mem g),
        l.continuous.continuousAt.eventually (b.open_target.eventually_mem j)] with y i h
    exact (c.symm.contMDiffAt i).comp y (contDiff_snd.contMDiff.contMDiffAt.comp y
        ((b.symm.contMDiffAt h).comp y (f := fun y : W => (y, 0)) l.contMDiff.contMDiffAt))
  have w : F=ᶠ[𝓝 (e x)] p.nearestPoint := by
    filter_upwards [r.eventually (b.open_source.eventually_mem
          (show (e x, c (p.nearestPoint (e x))) ∈ _ from (by rwa [p.nearestPoint_apply]))),
        (p.continuousAt_nearestPoint x).eventually (c.open_source.eventually_mem
          ((p.nearestPoint_apply x).symm ▸ h))] with y i h
    unfold F; rw [← show b (y, c (p.nearestPoint y)) = _ from (k i).symm.trans (normalMap_nearestPoint p c h), b.symm_apply_apply i]; exact c.symm_apply_apply h
  filter_upwards [v, eventually_eventually_nhds.mpr w] with y m v; exact m.congr_of_eventuallyEq (show _=ᶠ[𝓝 y] F from (show F=ᶠ[𝓝 y] p.nearestPoint from v).symm)

end SmoothEuclideanEmbedding

end

end OAI.Geometry.Manifold

/-! Transversality parameter for smooth families. -/

namespace OAI.Geometry.Manifold.SubmersionNullImage

open scoped ContDiff _root_.Topology _root_.Manifold Function Real RealInnerProductSpace
  InnerProduct
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open MeasureTheory
variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]

lemma image_null_of_finrank_lt (f : E→P) (K : Set E) (m : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (p : Module.finrank ℝ E < Module.finrank ℝ P) : μ (f '' K) = 0 := by
  obtain ⟨n, h⟩ := Nat.exists_eq_add_of_lt p
  let A := E×Skein.Euclidean n.succ; let e : A≃L[ℝ]P := ContinuousLinearEquiv.ofFinrankEq (by simp [A, h, Skein.Euclidean, add_assoc]); let F := f ∘ Prod.fst ∘ e.symm; let R := K ×ˢ (univ : Set (Skein.Euclidean n.succ)); let D := e '' R
  have e' : F '' D = f '' K := by
    ext x; constructor
    · rintro ⟨_, ⟨y, v, rfl⟩, rfl⟩; exact ⟨y.1, v.1, by unfold F; simp⟩
    rintro ⟨y, v, rfl⟩; exact ⟨e (y, 0), mem_image_of_mem _ (show (y, 0) ∈ R from ⟨v, trivial⟩), by unfold F; simp⟩
  rw [← e']; apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ F)
  · rintro _ ⟨x, v, rfl⟩; refine DifferentiableAt.hasFDerivAt ?_ |>.hasFDerivWithinAt; unfold F; apply DifferentiableAt.comp _ ?_ (differentiableAt_fst.comp (e x) e.symm.differentiableAt); simp only [comp_apply, ContinuousLinearEquiv.symm_apply_apply]; exact m _ v.1
  rintro _ ⟨x, v, rfl⟩; apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr; intro k
  have k : Injective (fderiv ℝ F (e x)) := LinearMap.ker_eq_bot.mp k
  unfold F at k; change Injective (fderiv ℝ (f ∘ Prod.fst ∘ e.symm) (e x)) at k
  have a : DifferentiableAt ℝ f ((Prod.fst ∘ e.symm) (e x)) := by simpa using m x.1 v.1
  rw [fderiv_comp _ a (differentiableAt_fst.comp (e x) e.symm.differentiableAt),
      fderiv_comp _ differentiableAt_fst e.symm.differentiableAt, fderiv_fst,
      e.symm.hasFDerivAt.fderiv] at k
  let w : A := (0, EuclideanSpace.single 0 1)
  have e₁ := show e w = e 0 from k (by simp [w]; exact map_zero _); have he := e.injective e₁
  apply one_ne_zero (α := ℝ); have j : EuclideanSpace.single (0 : Fin n.succ) (1 : ℝ) = 0 := congrArg Prod.snd he; simpa using congrArg (fun x : Skein.Euclidean n.succ => x 0) j

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [BorelSpace P]
  [μ.IsAddHaarMeasure] in
lemma image_null_of_locally_null {D : Type} [TopologicalSpace D] [SecondCountableTopology D]
    (K : Set D) (p : D→P)
    (s : ∀ x ∈ K, ∃ U∈𝓝 x, μ (p '' (U ∩ K)) = 0) : μ (p '' K) = 0 := by
  have i := s; choose f k v using fun x : K => i x x.prop
  obtain ⟨J, j, b⟩ :=
    (HereditarilyLindelofSpace.isLindelof K).elim_countable_subcover (fun x => interior (f x))
      (fun _ => isOpen_interior)
    (fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, mem_interior_iff_mem_nhds.mpr (k ⟨x, h⟩)⟩)
  apply measure_mono_null (show _ ⊆ ⋃ i ∈ J, p '' (f i∩ K) from ?_)
    ((measure_biUnion_null_iff j).mpr fun x _ => v x)
  rintro _ ⟨x, h, rfl⟩; obtain ⟨i, v, s⟩ := mem_iUnion₂.mp (b h); exact mem_iUnion₂.mpr ⟨i, v, mem_image_of_mem _ ⟨interior_subset s, h⟩⟩

-- Incidence of simultaneous curves.
lemma locally_null_of_submersion {K : Set E} (f : E→F) (x : E) (g : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (v : Surjective (fderiv ℝ f x))
    (r : ∀ y ∈ K, f y = 0) (a : E→L[ℝ]P) (h : Module.finrank ℝ E <
        Module.finrank ℝ F+Module.finrank ℝ P) :
    ∃ L∈𝓝 x, μ (a '' (L ∩ K)) = 0 := by
  let z := fderiv ℝ f x; let S := LinearMap.ker (z : E→ₗ[ℝ]F)
  obtain ⟨T, d⟩ := S.exists_isCompl
  let M : E→L[ℝ] S := LinearMap.toContinuousLinearMap (S.projectionOnto T d)
  let b := fun y : E => (f y, M y)
  have e := (z.toLinearMap).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr v, finrank_top] at e
  have k : Module.finrank ℝ E=Module.finrank ℝ (F × S) := by rw [Module.finrank_prod]; exact e.symm
  have W : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F×S) ∞ b x := by
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    apply Skein.Khovanov.DoublePoints.trans_near k
      (g.mono (fun y h => h.prodMk M.contDiff.contDiffAt))
      (((g.self_of_nhds).differentiableAt (by simp)).hasFDerivAt.prodMk M.hasFDerivAt)
    intro y e; have v : y ∈ S := congrArg Prod.fst e; let u := congrArg Prod.snd e
    change (S.projectionOnto T d) y = 0 at u; exact Submodule.disjoint_def.mp d.1 _ v ((Submodule.projectionOnto_apply_eq_zero_iff d).mp u)
  obtain ⟨Q, w, Y⟩ := W
  let q : Set S := Prod.mk (0 : F) ⁻¹' Q.target; let L := a ∘ Q.symm ∘ Prod.mk (0 : F)
  refine ⟨Q.source, Q.open_source.mem_nhds w, measure_mono_null (show a '' _ ⊆ L '' q from ?_)
      (image_null_of_finrank_lt μ L q ?_ ?_)⟩
  · rintro _ ⟨x, u, rfl⟩; have i : Q x = (0, M x) := (Y u.1).symm.trans (Prod.ext (r x u.2) rfl); exact ⟨M x, (show (0, M x) ∈ Q.target from i ▸ Q.mem_target u.1), by unfold L; rw [comp_apply, comp_apply, ← i, Q.symm_apply_apply u.1]⟩
  · exact fun x m => a.differentiableAt.comp x (((Q.symm.contMDiffAt m).contDiffAt.differentiableAt
          (by simp)).comp x ((differentiableAt_const ..).prodMk differentiableAt_id))
  rw [Module.finrank_prod] at k; omega

lemma image_null_of_local_submersion {K : Set E} (a : E→L[ℝ]P) (h : Module.finrank ℝ E <
      Module.finrank ℝ F+Module.finrank ℝ P)
    (b : ∀ x ∈ K, ∃ f : E→F, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) ∧ Surjective (fderiv ℝ f x) ∧
        ∀ᶠ y in 𝓝 x, y ∈ K → f y = 0) : μ (a '' K) = 0 := by
  apply image_null_of_locally_null; intro x p
  obtain ⟨f, g, v, r⟩ := b x p; obtain ⟨N, k, s⟩ := locally_null_of_submersion μ f x g v (K := f ⁻¹' {0}) (fun _ i => i) a h
  exact ⟨N∩{y|y∈K → f y=0},inter_mem k r,measure_mono_null (image_mono (show _∩K ⊆ N ∩ f ⁻¹' {0} from fun y p=> ⟨p.1.1,p.1.2 p.2⟩)) s⟩

end

end OAI.Geometry.Manifold.SubmersionNullImage
