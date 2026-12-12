import OAI.Geometry.Manifold.EmbeddedLoop
import OAI.Geometry.Skein.VacuumGeneration

/-!
On a compact smooth manifold of dimension at least four, a nullhomotopic embedded circle is
contained in a single chart.
-/

namespace OAI.Geometry.Manifold.EmbeddedLoop

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open Skein.SeparatingCut Skein.SeparatingCut.Straightening
open scoped Skein.SeparatingCut.Straightening
variable {V W Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [TopologicalSpace Y] [ChartedSpace V Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [Nonempty Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
      [T2Space Y] [CompactSpace Y]
variable {e : Y→W} (p : SmoothEuclideanEmbedding (P := V) e) {F : ℝ×Circle→Y} {t : ℝ}
  (a : IsEmbeddingLoop V (F∘Prod.mk t))
    (v : ∀ x : Circle, ∀ᶠ z in 𝓝 (t, x), ContMDiffAt 𝓘(ℝ, ℝ×Skein.Euclidean 1) 𝓘(ℝ, V) ∞ F z)

namespace ChartEnclosure

include p a in
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [Nonempty Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [T2Space Y] [CompactSpace Y] in
private theorem smoothEmbedding_slice :
    SmoothEuclideanEmbedding (P := Skein.Euclidean 1) (e∘ F ∘ Prod.mk t) := by
  let u := a.smooth; let h := p.smooth.comp u
  refine ⟨(h.continuous.isClosedEmbedding (p.embeds.injective.comp a.inj)).isEmbedding, h,
      fun x => ?_⟩
  rw [mfderiv_comp x (p.smooth.mdifferentiable (by simp) _) (a.smooth.mdifferentiable (by simp) _)]; exact (p.injective_mfderiv _).comp (a.immersion x)

local notation "🦕" => (F ∘ Prod.mk t)
local notation "smNear" => (fun (f : ℝ × Y → W) (x : ℝ × Y) => SmoothNear (TimeProductModel V) 𝓘(ℝ,W) f x)
include p a v
lemma eventually_ambient_diffeomorph :
    ∀ᶠ s in 𝓝 t, ∃ Q : Y ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ Y, Q ∘ 🦕 = F ∘ Prod.mk s := by
  let K := smoothEmbedding_slice p a
  let P := K.nearestPoint
  let C := range 🦕
  let D := e ⁻¹' K.tubularNeighborhood; have h : IsOpen D := isOpen_interior.preimage p.smooth.continuous
  have z : C ⊆ D := range_subset_iff.mpr fun x => K.mem_tubularNeighborhood x
  obtain ⟨U, o, l, r, -⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_range a.smooth.continuous) h z
  obtain ⟨f, m, _, s, w⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, V) (n:=⊤) o
      (isCompact_range a.smooth.continuous).isClosed l
  let g : ℝ × Y → W := fun z => f z.2 • ( e (F (z.1, P (e z.2))) - e (🦕 (P (e z.2)))) + e z.2
  have j (x : Y) : g (t,x)=e x := by simp [g]
  have L (x : Y) : smNear g (t, x) := by
    let q : SmoothNear (TimeProductModel V) 𝓘(ℝ, V) (Prod.snd : ℝ × Y→ Y) (t, x) :=
      .of contMDiff_snd
    by_cases p' : x ∈ closure U
    · let A' := fun z : ℝ × Y => P (e z.2)
      have g' : SmoothNear (TimeProductModel V) (𝓡 1) A' (t, x) :=
        (show SmoothNear 𝓘(ℝ, W) (𝓡 1) P (e x) from (isOpen_interior.eventually_mem (r p')).mono (fun _ m =>
          (show K.SubmersiveAt _ from interior_subset (s := Set.ofPred K.SubmersiveAt) m).1)).comp (f := e ∘ Prod.snd) ( (show SmoothNear 𝓘(ℝ, V) 𝓘(ℝ, W) e x from .of p.smooth).comp (x := (t, x)) (f := Prod.snd) q)
      have ℓ :
          SmoothNear (TimeProductModel V) 𝓘(ℝ, ℝ×Skein.Euclidean 1) (fun z : ℝ × Y => (z.1, A' z))
            (t, x) :=
        Straightening.TimeSpace.smooth_pair (.of contMDiff_fst) g'
      have c' :=
        (show SmoothNear (TimeProductModel V) 𝓘(ℝ, V) (fun z => F (z.1, A' z))
            (t, x) from  (show SmoothNear 𝓘(ℝ, ℝ×Skein.Euclidean 1) 𝓘(ℝ, V) F
              (t, A' (t, x)) from v _).comp (x := (t, x)) (f := fun p : ℝ ×Y => (p.1, A' p)) ℓ)
      filter_upwards [q, g', c'] with z l u' k
      exact (((m.contMDiffAt.comp z l).smul ((p.smooth.contMDiffAt.comp z k).sub
              ((p.smooth.comp a.smooth).contMDiffAt.comp z u'))).add
          (p.smooth.contMDiffAt.comp z l))
    let E := fun z : ℝ × Y => e z.2
    have m : g=ᶠ[𝓝 (t, x)] E := by
      filter_upwards [continuousAt_snd.eventually (isClosed_closure.isOpen_compl.mem_nhds
            p')] with y k
      unfold g E; rw [show f y.2 = 0 from of_not_not (mt (fun t => subset_closure (show y.2 ∈ U from s ▸ (show y.2 ∈ support f from t))) k), zero_smul, zero_add]
    filter_upwards [q, eventually_eventually_nhds.mpr m] with y l x
    exact (p.smooth.contMDiffAt.comp y l).congr_of_eventuallyEq x
  let M := p.nearestPoint ∘ g
  obtain ⟨b, q⟩ := FamilyInverse.exists_local_family (f := M) (fun x => by
    have t : SmoothNear (TimeProductModel V) 𝓘(ℝ,W) g (t,x) := L x; exact SmoothNear.comp ((j x) ▸ p.eventually_smooth_nearestPoint x) t) (fun x=> by simp [M,j x])
  filter_upwards [q] with s h
  use h.diffeo; funext u; change p.nearestPoint (f _ • (e (F (s, P _))- e (F (t, P _))) + e (F _)) = _
  erw [(w (F (t, u))).mp (show F (t, u) ∈ C from ⟨u, rfl⟩), one_smul, show P _ = u from K.nearestPoint_apply u, sub_add_cancel]; exact p.nearestPoint_apply _

omit p a v
variable (V) in
def CoveredByChart (S : Set Y) := ∃ f : SmoothPartialEquiv V V V Y, f.source = univ ∧ S ⊆ f.target

omit [FiniteDimensional ℝ V] [Nonempty Y] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] [CompactSpace Y] in
lemma coveredByChart_image {V' : Set Y} (w : CoveredByChart V V') (b : Y ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ Y) :
    CoveredByChart V (b '' V') := by
  obtain ⟨x, i, y⟩ := w
  exact ⟨x.trans b.toPartialDiffeomorph,by simp [i],by
    rintro _ ⟨z, p, rfl⟩; refine ⟨trivial, ?_⟩; exact (show b.symm (b z) ∈ x.target from (b.symm_apply_apply z).symm ▸ y p)⟩

omit [Nonempty Y] [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ Y] in
theorem mono {K S : Set Y} (w : CoveredByChart V S) (v : K ⊆ S) : CoveredByChart V K := let ⟨x, i, y⟩ := w; ⟨x, i, v.trans y⟩

omit [FiniteDimensional ℝ V] [Nonempty Y] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] [CompactSpace Y] in
lemma coveredByChart_of_image {V' : Set Y} (b : Y ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ Y)
    (w : CoveredByChart V (b '' V')) :
    CoveredByChart V V' := by
  suffices b.symm '' b '' V' = V' from this ▸ coveredByChart_image w b.symm
  rw [image_image]; simp

omit [FiniteDimensional ℝ V] [Nonempty Y] [T2Space Y] [CompactSpace Y] in
lemma exists_covered_nhds (x : Y) : ∃ U∈𝓝 x, CoveredByChart V U := by
  let c := ofChartAt V Y x; let h := c.mem_target (mem_ofChartAt_source V Y x)
  obtain ⟨r, d, v⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds h)
  let t := Skein.BallSplitting.AngularChart.ballChart (c x) r d
  let f := t.trans c.symm; have g : f.source = univ := eq_univ_of_forall fun p => ⟨by simp [t], v (Skein.BallSplitting.AngularChart.ballChart_target (c x) r d ▸ t.mem_target (x := p) (by simp [t]))⟩
  have b : f 0=x := by unfold f; rw [trans_apply,show t 0=c x from Skein.BallSplitting.AngularChart.ballChart_zero ..]; exact c.symm_apply_apply (mem_ofChartAt_source ..)
  exact ⟨f.target, f.open_target.mem_nhds (b ▸ f.mem_target (by simp [g])), f, g, Subset.rfl⟩
include p v a
lemma locally_constant_coveredByChart :
    ∀ᶠ s in 𝓝 t, CoveredByChart V (range (F∘ Prod.mk s)) ↔ CoveredByChart V (range 🦕) := by
  filter_upwards [eventually_ambient_diffeomorph p a v] with s h
  obtain ⟨Q, f⟩ := h; rw [← f, range_comp]; exact ⟨coveredByChart_of_image Q, (coveredByChart_image · Q)⟩
omit p v a
variable {f : Circle→Y} (aQ : IsEmbeddingLoop V f) {k : Y} (h : ContractsTo f k)
include h aQ
lemma coveredByChart_of_contractsTo (n : 3 < Module.finrank ℝ V) : CoveredByChart V (range f) := by
  obtain ⟨m, e, q, d, k'⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, V)) (M := Y)
  let p : SmoothEuclideanEmbedding (P := V) e := ⟨d.isEmbedding, q, k'⟩
  obtain ⟨U, t, i⟩ := exists_covered_nhds (V := V) k; obtain ⟨F, b, j, z⟩ := exists_isotopy_into_nhds p aQ n t h
  have C :
      IsLocallyConstant (fun t : Icc (0 : ℝ) 1 => CoveredByChart V (range (F ∘ Prod.mk t.val))) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      fun t => continuous_subtype_val.continuousAt.eventually
    ((locally_constant_coveredByChart p (z t.val t.prop).1 (z t.val t.prop).2).mono (fun x v => propext v))
  have m := C.apply_eq_of_preconnectedSpace ⟨1, by simp⟩ ⟨0, by simp⟩
  rw [← b]; exact m ▸ mono i j

end ChartEnclosure

end

end OAI.Geometry.Manifold.EmbeddedLoop
