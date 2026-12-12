import OAI.Geometry.ExoticSphere.Diagram.SurfaceMoves

/-!
Coordinate charts adapted to the surface give embedded cubes with compact closure and open interior.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

namespace Sweep
open ComplexFrame
open Skein Skein.TangleCategory OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.SeparatingCut.Phases (unitDirection inPlane)

namespace LocalModels

variable {i j : ℕ} {A : OpenManifold i} {B : OpenManifold j}

lemma here_left {f : A.X → B.X} {x : A.X} (h : SmoothAt A B f x)
    {g : B.X → A.X} (k : SmoothAt B A g (f x)) (eq : g ∘ f =ᶠ[𝓝 x] id) (e : i = j) :
    LocalDiffeoAt A B f x := by
  refine h.localDiffeoAt_inj (fun u v r => ?_) e
  have t : (derivAt B A g (f x)).comp (derivAt A B f x) =
      ContinuousLinearMap.id ℝ (ModelSpace A) := by rw [← k.d_comp h, d_congr eq, d_id]
  exact (show ContinuousLinearMap.id ℝ (ModelSpace A) u =
    ContinuousLinearMap.id ℝ (ModelSpace A) v by rw [← t]; exact congrArg (derivAt B A g (f x)) r)

open ProtectedSurface

lemma axes_step (c : ℝ → Skein.Euclidean 2) (h : SmoothAt R (TangleCategory.Euclidean 2) c
      (0 : ℝ)) :
    LocalDiffeoAt ambientSpace ((TangleCategory.Euclidean 2).prod R)
      (fun x : Solid => (complexChart x.1 + c x.2, x.2)) (0 : Solid) := by
  let G (x : Skein.Euclidean 2 × ℝ) := complexChart.symm (x.1 - c x.2)
  refine here_left ?_ (g := fun x => (G x, x.2)) ?_ ?_ rfl
  · have s : SmoothAt ambientSpace (vec Base) Prod.fst (0 : Solid) :=
      (smoothAt_fst.fst.prodVec smoothAt_fst.snd)
    exact ((s.post _ complexChart.contDiff (TangleCategory.Euclidean 2).atlas.dim).add
      (smoothAt_snd.comp_smoothMap h)).pair smoothAt_snd
  · refine SmoothAt.pair ?_ smoothAt_snd
    have a := (complexChart.symm.contDiff (n := ∞)).fst
    have b := (complexChart.symm.contDiff (n := ∞)).snd
    exact ((smoothAt_fst.sub (smoothAt_snd.comp_smoothMap h)).post _ a R.atlas.dim).pair
      ((smoothAt_fst.sub (smoothAt_snd.comp_smoothMap h)).post _ b R.atlas.dim)
  · exact Eventually.of_forall (by simp [G])

variable {M : OpenManifold 3} {n : M.X → ℝ} {x : M.X}

lemma axes (h : SmoothAt M R n x) (d : Surjective (diff M n x)) (z : n x = 0)
    (w : ℝ → M.X) (wx : w 0 = x) (s : SmoothAt R M w (0 : ℝ)) :
    ∃ f : Solid → M.X, LocalDiffeoAt ambientSpace M f (0 : Solid) ∧ f 0 = x ∧
      n ∘ f =ᶠ[𝓝 (0 : Solid)] Prod.snd ∧
      (∀ᶠ t : ℝ in 𝓝 0, n (w t) = t → f (0, t) = w t) := by
  obtain ⟨g, k⟩ := h.split d
  change M.X → Skein.Euclidean 2 at g
  let G := fun y => (g y, n y)
  change LocalDiffeoAt M ((TangleCategory.Euclidean 2).prod R) G x at k
  let T := fun y : Solid => (complexChart y.1 + g (w y.2), y.2)
  have t : LocalDiffeoAt ambientSpace ((TangleCategory.Euclidean 2).prod R) T (0 : Solid) :=
    axes_step (g ∘ w) (s.comp_smoothMap (wx ▸ k.smoothAt.fst))
  have e : T 0 = G x := by simp [T,G,z,wx]
  refine ⟨k.inv ∘ T, LocalDiffeoAt.comp (by rw [e]; exact k.localDiffeoAt_inv) t,
    by rw [Function.comp_apply,e,k.at_inv], ?_, ?_⟩
  · have l : Tendsto T (𝓝 0) (𝓝 (G x)) := e ▸ t.continuous.tendsto
    exact (l.eventually k.right).mono fun _ r => congrArg Prod.snd r

  · have l : Tendsto w (𝓝 0) (𝓝 x) := wx ▸ s.continuous.tendsto
    filter_upwards [l.eventually k.left] with t v
    intro r
    rw [Function.comp_apply, show T (0, t) = G (w t) by simp [T, G, r]]
    exact v

lemma isolatedPoint_axes {L : ProtectedSurface M} (p : L.IsolatedPoint x) :
    ∃ f : Solid → M.X, LocalDiffeoAt ambientSpace M f (0 : Solid) ∧ f 0 = x ∧
      L.definingFunction ∘ f =ᶠ[𝓝 (0 : Solid)] Prod.snd ∧
      ∀ᶠ y in 𝓝 (0 : Solid), f y ∈ TangleCategory.support L.blueFrame ↔ y.1 = 0 := by
  obtain ⟨w, wx, s, k, t⟩ := p.needle
  have m := L.sub p.prot
  obtain ⟨f, h, z, a, b⟩ := axes (L.smoothAt _) (L.regular _ m) (L.zero _ m) w wx s
  have i : ∀ᶠ t in 𝓝 (0 : ℝ), f (0, t) = w t := by
    filter_upwards [t, b] with y r d using d r
  refine ⟨f, h, z, a, ?_⟩
  have r : ∀ᶠ y in 𝓝 x, y ∈ TangleCategory.support L.blueFrame → (h.inv y).1 = (0 : Base) := by
    rw [← eventually_nhdsWithin_iff, ← k, eventually_map]
    have c : Tendsto (fun t : ℝ => ((0, t) : Solid)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [c.eventually h.left, i] with y d e
    rw [← e]
    exact congrArg Prod.fst d

  have c : Tendsto f (𝓝 0) (𝓝 x) := z ▸ h.continuous.tendsto
  have l : ∀ᶠ t in 𝓝 (0 : ℝ), f (0, t) ∈ TangleCategory.support L.blueFrame := by
    have g : TangleCategory.support L.blueFrame ∈ map w (𝓝 0) := k ▸ self_mem_nhdsWithin
    filter_upwards [i, g] with t e n using e ▸ n
  have d : Tendsto Prod.snd (𝓝 (0 : Solid)) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [c.eventually r, h.left, d.eventually l] with y e k z
  exact ⟨fun n => (congrArg Prod.fst k).symm.trans (e n),
    fun n => (show ((0 : Base), y.2) = y from Prod.ext n.symm rfl) ▸ z⟩

structure UnorientedChart (M : OpenManifold 3) (f : Solid → M.X) (s : Set Solid) : Prop where
  localDiffeomorph : ∀ y ∈ s, LocalDiffeoAt ambientSpace M f y
  inj : InjOn f s

lemma UnorientedChart.comp {f g s t} (h : UnorientedChart M f s)
    (k : UnorientedChart ambientSpace g t) (m : MapsTo g t s) :
    UnorientedChart M (f ∘ g) t :=
  ⟨fun y n => (h.localDiffeomorph _ (m n)).comp (k.localDiffeomorph y n), h.inj.comp k.inj m⟩

lemma tendsto_nhdsSet {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {t : Set Y}
    {f : X → Y} (h : ∀ x ∈ s, ContinuousAt f x) (m : MapsTo f s t) :
    Tendsto f (𝓝ˢ s) (𝓝ˢ t) :=
  fun _ p => eventually_nhdsSet_iff_forall.mpr fun x hx =>
    h x hx (nhds_le_nhdsSet (m hx) p)

lemma UnorientedChart.tendsto_nhdsSet {f s t} (h : UnorientedChart M f s) (m : MapsTo f s t) :
    Tendsto f (𝓝ˢ s) (𝓝ˢ t) :=
  LocalModels.tendsto_nhdsSet (fun _ n => (h.localDiffeomorph _ n).continuous) m

lemma tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {s : Set Y} (k : IsCompact s) {P : X → Y → Prop}
    (h : ∀ y ∈ s, ∀ᶠ z in 𝓝 (x, y), P z.1 z.2) :
    ∀ᶠ x' in 𝓝 x, ∀ᶠ y in 𝓝ˢ s, P x' y := by
  obtain ⟨u, v, o, p, m, n, l⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) k
    (isOpen_interior (s := {z : X × Y | P z.1 z.2})) (by
      rintro ⟨a, b⟩ ⟨(e : a = x), d⟩
      exact mem_interior_iff_mem_nhds.mpr (e ▸ h b d))
  filter_upwards [o.mem_nhds (m rfl)] with a ma
  filter_upwards [p.mem_nhdsSet.mpr n] with b mb using
    interior_subset (a := (a, b)) (l (a := (a, b)) ⟨ma, mb⟩)

lemma UnorientedChart.smul (s : Set Solid) (r : ℝ) (ne : r ≠ 0) :
    UnorientedChart ambientSpace (fun x : Solid => r • x) s := by
  have a (t : ℝ) (x : Solid) : SmoothAt ambientSpace ambientSpace (fun y : Solid => t • y) x :=
    let c := smoothAt_const (A := ambientSpace) (B := R) (x := x) t
    ((c.mul smoothAt_fst.fst).pair (c.mul smoothAt_fst.snd)).pair (c.mul smoothAt_snd)
  have b : LeftInverse (fun y : Solid => r⁻¹ • y) (fun y => r • y) :=
    fun _ => inv_smul_smul₀ ne _
  exact ⟨fun x _ => here_left (a _ _) (a r⁻¹ _) (Eventually.of_forall b) rfl,
    b.injective.injOn⟩

lemma reduce {f} (h : LocalDiffeoAt ambientSpace M f (0 : Solid)) {s : Set Solid} (k : IsCompact s)
    {P : Solid → Prop} (p : ∀ᶠ y in 𝓝 0, P y) :
    ∃ r : ℝ, 0 < r ∧ UnorientedChart M (fun x : Solid => f (r • x)) s ∧
      ∀ᶠ y in 𝓝ˢ s, P (r • y) := by
  obtain ⟨u, m, i⟩ := h.inj
  have l : ∀ᶠ x in 𝓝 (0 : Solid), P x ∧ x ∈ u ∧ LocalDiffeoAt ambientSpace M f x :=
    p.and ((show ∀ᶠ x in 𝓝 (0 : Solid), x ∈ u from m).and h.near)

  have b : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝ˢ s,
      P (r • y) ∧ r • y ∈ u ∧ LocalDiffeoAt ambientSpace M f (r • y) := by
    refine tube k (fun y _ => ?_)
    have t := (continuous_fst.smul continuous_snd).tendsto ((0 : ℝ), y)
    change Tendsto (fun z : ℝ × Solid => z.1 • z.2) _ (𝓝 ((0 : ℝ) • y)) at t
    simp only [zero_smul] at t
    exact t.eventually l
  obtain ⟨r, n, d⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (b.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r, n, ?_, d.mono (fun _ => And.left)⟩
  have c := UnorientedChart.smul s r (ne_of_gt n)
  have e (x) (m : x ∈ s) := (d.filter_mono (nhds_le_nhdsSet m)).self_of_nhds.2
  exact ⟨fun x m => (e x m).2.comp (c.localDiffeomorph x m),
    i.comp c.inj (fun _ m => (e _ m).1)⟩

lemma seed : (0 : Solid) ∈ cube.center := by
  have h : (0:ℝ) ∈ sides.op := show (-1:ℝ) < 0 ∧ (0:ℝ) < 1 by norm_num
  exact ⟨⟨h, h⟩, h⟩

structure LocalReflection where
  g : Solid → Solid
  ct : Continuous g
  invol : Involutive g
  block : MapsTo g cube.block cube.block
  center : MapsTo g cube.center cube.center
  floor (x : Solid) : (g x).1 = x.1
  zero (x : Solid) : (g x).2 = 0 ↔ x.2 = 0

lemma LocalReflection.seed (u : LocalReflection) : u.g 0 = 0 :=
  Prod.ext (u.floor _) ((u.zero _).mpr rfl)

lemma LocalReflection.tendsto (u : LocalReflection) :
    Tendsto u.g (𝓝ˢ cube.block) (𝓝ˢ cube.block) :=
  tendsto_nhdsSet (fun _ _ => u.ct.continuousAt) u.block

lemma flip_z :
    ∃ u : LocalReflection, Manifold.Orientation.PreservesOrientation spaceOrientation
      spaceOrientation.neg u.g := by
  refine ⟨⟨fun x => (x.1,-x.2),by fun_prop,by intro x; simp, ?_, ?_,
    fun _ => rfl,by simp⟩, ?_⟩
  · intro x m
    exact ⟨m.1, show -x.2 ∈ Icc (-1 : ℝ) 1 by
      have w : x.2 ∈ Icc (-1 : ℝ) 1 := m.2
      obtain ⟨a, b⟩ := w
      constructor <;> linarith⟩
  · intro x m
    exact ⟨m.1, show -x.2 ∈ Ioo (-1 : ℝ) 1 by
      have w : x.2 ∈ Ioo (-1 : ℝ) 1 := m.2
      obtain ⟨a, b⟩ := w
      constructor <;> linarith⟩

  · unfold spaceOrientation
    rw [← Manifold.Orientation.rightFirst_neg_right]
    exact (Manifold.Orientation.PreservesOrientation.identity planeOrientation).prod
      (Manifold.Orientation.negative_real contDiff_id.neg (by intro x; simp))

lemma UnorientedChart.cubeEmbedding {f} (h : UnorientedChart M f cube.block)
    (o : Orientation.Field M) :
    ∃ (p : CubeEmbedding o) (u : LocalReflection), p.f = f ∘ u.g := by
  have d := cube.sub seed
  have c : IsPreconnected cube.block :=
    (isPreconnected_Icc.prod isPreconnected_Icc).prod isPreconnected_Icc
  rcases Orientation.eq_or_eq_neg
      (map (AtlasOrientation.derivativeEquiv (h.localDiffeomorph _ d)) 3 (spaceOrientation.field (0 : Solid)))
      (o.field _) (by simp [M.atlas.dim]) with l|r
  · have a : Manifold.Orientation.PreservesOrientationAt spaceOrientation o f (0 : Solid) :=
      ⟨h.localDiffeomorph _ d, l⟩
    exact ⟨⟨f, fun _ m => a.extend c h.localDiffeomorph d m, h.inj⟩,
      ⟨id, continuous_id, fun _ => rfl, mapsTo_id _, mapsTo_id _,
        fun _ => rfl, fun _ => Iff.rfl⟩, rfl⟩
  · have a : Manifold.Orientation.PreservesOrientationAt spaceOrientation o.neg f (0 : Solid) :=
      ⟨h.localDiffeomorph _ d, r⟩
    obtain ⟨u, k⟩ := flip_z
    exact ⟨⟨f ∘ u.g, fun _ m => (k.pointwise _).comp (a.negL.extend c h.localDiffeomorph d
            (u.block m)),
      h.inj.comp u.invol.injective.injOn u.block⟩, u, rfl⟩

lemma cubeEmbedding_unorientedChart {o : Orientation.Field M} (p : CubeEmbedding o) :
    UnorientedChart M p.f cube.block :=
  ⟨fun y m => (p.positive y m).regular, p.inj⟩

lemma cubeEmbedding_compact {o : Orientation.Field M} (p : CubeEmbedding o) : IsCompact p.area :=
  cube.compact.image_of_continuousOn (fun _ m =>
    ((cubeEmbedding_unorientedChart p).localDiffeomorph _ m).continuous.continuousWithinAt)

lemma cubeEmbedding_open {o : Orientation.Field M} (p : CubeEmbedding o) :
    IsOpen (p.f '' cube.center) :=
  LocalDiffeoAt.isOpen_image _ cube.core_open
    (fun _ n => (cubeEmbedding_unorientedChart p).localDiffeomorph _ (cube.sub n))

end LocalModels
end Sweep
end Diagram

end

end OAI.Geometry.ExoticSphere
