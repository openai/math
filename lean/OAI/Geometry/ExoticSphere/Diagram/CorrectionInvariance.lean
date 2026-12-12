import OAI.Geometry.ExoticSphere.Diagram.PlanarLevelSet

/-!
Planar charts on the interpolating surface reduce changes of correction link to the allowed local
moves.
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
open LocalModels

open PlanarLevelSet

namespace ProtectedSurface

abbrev ambientBox : Set Solid := outerSquare ×ˢ sides.cl

structure SurfaceChart {M : OpenManifold 3} (L : ProtectedSurface M) where
  f : Solid → M.X
  unorientedChart : UnorientedChart M f ambientBox
  coord : ∃ r : ℝ, 0 < r ∧ L.definingFunction ∘ f =ᶠ[𝓝ˢ ambientBox] fun p => r * p.2
  clean : ∀ᶠ y in 𝓝ˢ ambientBox, (f y ∈ L.surface ↔ y.2 = 0) ∧ f y ∉ TangleCategory.support L.blueFrame

variable {M : OpenManifold 3} {L : ProtectedSurface M}

lemma surfaceChart [T2Space M.X] {x} (m : x ∈ L.surface) (k : x ∉ L.protectedPoints) :
    ∃ p : SurfaceChart L, p.f 0 = x := by
  obtain ⟨f, h, z, v, _⟩ := axes (L.smoothAt x) (L.regular x m) (L.zero _ m)
    (fun _ => x) rfl (smoothAt_const x)
  have c : Tendsto f (𝓝 0) (𝓝 x) := z ▸ h.continuous.tendsto
  have d := c.eventually (L.soft x m k)
  have u := c.eventually (L.tidy.compact.isClosed.isOpen_compl.mem_nhds
    (show x ∉ TangleCategory.support L.blueFrame from fun n => k (L.contact ⟨m, n⟩)))
  have t : IsCompact ambientBox := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨r, n, s, w⟩ := reduce h t (v.and (d.and u))

  refine ⟨⟨fun p => f (r • p), s, ⟨r, n, w.mono (fun _ m => m.1)⟩, ?_⟩, ?_⟩
  · filter_upwards [w] with p d
    have e : L.definingFunction (f (r • p)) = r * p.2 := d.1
    refine ⟨(Iff.intro (L.zero _) d.2.1).trans ?_, d.2.2⟩
    rw [e, mul_eq_zero, or_iff_right n.ne']
  · change f (r • 0) = x; rw [smul_zero, z]

namespace SurfaceChart

variable (p : SurfaceChart L)

def height (t : L.TransverseCut) (z : Base) := t.h (p.f (z, 0))

lemma kernel {y : Solid} (m : y ∈ ambientBox) (v : Solid)
    (h : diff M L.definingFunction (p.f y) (derivAt ambientSpace M p.f y v) = 0) : v.2 = 0 := by
  obtain ⟨r, n, k⟩ := p.coord
  have l : derivAt ambientSpace R (L.definingFunction ∘ p.f) y v = (0 : ℝ) := by
    rw [(L.smoothAt _).d_comp (p.unorientedChart.localDiffeomorph _ m).smoothAt]; exact h
  let j : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
  have e : L.definingFunction ∘ p.f =ᶠ[𝓝 y] fun z => j z.2 :=
    k.filter_mono (nhds_le_nhdsSet m)
  rw [d_congr e] at l
  erw [smoothAt_snd.d_post j R.atlas.dim, d_snd] at l
  exact (show r * v.2 = 0 from l) |> mul_eq_zero.mp |>.resolve_left n.ne'

lemma regularAt (t : L.TransverseCut) :
    ∀ z ∈ outerSquare, PlanarLevelSet.RegularAt (p.height t) z := by
  intro z m
  have b : (z, 0) ∈ ambientBox := ⟨m, (cube.sub seed).2⟩
  have c := (p.clean.filter_mono (nhds_le_nhdsSet b)).self_of_nhds.1.mpr rfl
  have k := p.unorientedChart.localDiffeomorph _ b
  have s := k.smoothAt.comp_smoothMap (t.smoothAt c)
  refine ⟨(smoothAt_id.pair (smoothAt_const _)).comp_smoothMap s, fun n a => ?_⟩
  obtain ⟨w, r⟩ := (t.regularAt _ c).rank n (a, 0)
  obtain ⟨v, rfl⟩ := k.bij.2 w

  change Solid at v
  have e : (v.1, (0 : ℝ)) = v :=
    Prod.ext rfl (p.kernel b v (congrArg Prod.snd r)).symm
  refine ⟨v.1, (s.d_slice_left _).trans ?_⟩
  erw [e, (t.smoothAt c).d_comp k.smoothAt]
  exact congrArg Prod.fst r

def cell := p.f '' (innerSquare ×ˢ sides.op)

lemma nhds : p.cell ∈ 𝓝 (p.f 0) := by
  have d : (0:ℝ) ∈ Icc (-4:ℝ) 4 := by constructor <;> norm_num
  have m : (0 : Solid) ∈ ambientBox := ⟨⟨d, d⟩, (cube.sub seed).2⟩
  rw [← (p.unorientedChart.localDiffeomorph _ m).map]
  exact image_mem_map (prod_mem_nhds innerSquare_near (isOpen_Ioo.mem_nhds seed.2))

structure Face {o : Orientation.Field M} (q : CubeEmbedding o) (f : Base → Base) : Prop where
  cell : p.cell ⊆ q.f '' cube.center
  disjoint_support : Disjoint q.area (TangleCategory.support L.blueFrame)
  red (t : L.TransverseCut) : ∀ᶠ y : Solid in 𝓝ˢ cube.block,
    q.f y ∈ TangleCategory.support t.red ↔ p.height t (f y.1) = 0 ∧ y.2 = 0

lemma face {f} (i : Inset f) (o : Orientation.Field M) : ∃ q : CubeEmbedding o, p.Face q f := by
  let g (z : Solid) : Solid := (f z.1, z.2)
  have s : UnorientedChart ambientSpace g cube.block :=
    ⟨fun z _ => (i.localDiffeomorph z.1).prod localDiffeoAt_id, fun _ _ _ _ r =>
      Prod.ext (i.inj (congrArg Prod.fst r)) (by have j := congrArg Prod.snd r; exact j)⟩
  have d : MapsTo g cube.block ambientBox := fun _ m => ⟨i.outerSquare m.1, m.2⟩
  obtain ⟨q, u, e⟩ := (p.unorientedChart.comp s d).cubeEmbedding o
  have k := u.tendsto.eventually ((s.tendsto_nhdsSet d).eventually p.clean)
  refine ⟨q, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨a, b⟩, ⟨ma, mb⟩, rfl⟩
    obtain ⟨z, n, rfl⟩ := i.innerSquare ma
    refine ⟨u.g (z, b), u.center ⟨n, mb⟩, ?_⟩
    rw [e, Function.comp_apply, u.invol]; rfl
  · apply disjoint_left.mpr
    rintro _ ⟨y, n, rfl⟩
    rw [e]; exact (k.filter_mono (nhds_le_nhdsSet n)).self_of_nhds.2
  · intro t
    rw [e]
    filter_upwards [k] with y l
    change p.f (g (u.g y)) ∈ TangleCategory.support t.red ↔ _
    rw [t.supp_red]
    change p.f (g (u.g y)) ∈ L.surface ∧ t.h (p.f (g (u.g y))) = 0 ↔ _
    have v := l.1.trans (u.zero y)

    rw [v, and_comm]
    by_cases z : y.2 = 0
    · rw [show g (u.g y) = (f y.1, 0) from
        Prod.ext (congrArg f (u.floor y)) ((u.zero y).mpr z)]
      rfl
    · simp [z]

variable {p} [T2Space M.X] {o : Orientation.Field M} {q : CubeEmbedding o}
  {f : Base → Base} {l r : Set ℝ} {t : L.TransverseCut}

lemma Face.planarRedSupport (a : p.Face q f) (w : Square (p.height t ∘ f) l r) :
    PlanarRedSupport q t.coloredDiagram l r := by
  refine ⟨(a.red t).mono (fun _ d m => (d.mp m).2), ?_⟩
  apply eventually_nhdsSet_iff_forall.mpr
  intro z n
  have e := (a.red t).filter_mono (nhds_le_nhdsSet n.1)
  by_cases k : z.2 = 0
  · have v : z.1 ∈ cube.base \ cube.floor :=
      ⟨n.1.1, fun m => n.2 ⟨m, k ▸ seed.2⟩⟩
    filter_upwards [e, (continuous_fst.tendsto z).eventually
      (w.corridor.filter_mono (nhds_le_nhdsSet v))] with y h g
    exact h.trans (and_congr g Iff.rfl)

  filter_upwards [e, (continuous_snd.tendsto z).eventually (isOpen_ne.mem_nhds k)]
    with y h g
  exact h.trans (iff_of_false (fun m => g m.2) (fun m => g m.2))

lemma supportInvariance (p : L.SurfaceChart) (o : Orientation.Field M) :
    L.SupportInvariance o p.cell := by
  intro t u e
  obtain ⟨f, l, r, i, w⟩ := draw (p.regularAt t)
  obtain ⟨q, a⟩ := p.face i o
  have h : LocalSwitch q t.coloredDiagram u.coloredDiagram :=
    ⟨rfl, t.red_off_region u (e.filter_mono (nhdsSet_mono
      (fun _ m => ⟨m.2, fun n => m.1 (a.cell n)⟩)))⟩
  have c := a.planarRedSupport w
  refine .rel _ _ (.planar ⟨q, h, a.disjoint_support, l, r, w.finl, w.finr, w.left, w.right, c,
    (a.red u).mono (fun _ d m => (d.mp m).2), ?_⟩)
  have k : Tendsto q.f (𝓝ˢ (cube.block \ cube.center))
      (𝓝ˢ (q.f '' cube.center)ᶜ) := by
    refine tendsto_nhdsSet (fun y m => ((cubeEmbedding_unorientedChart q).localDiffeomorph y
          m.1).continuous) ?_
    rintro y ⟨m, n⟩ ⟨z, r, e⟩
    exact n ((q.inj (cube.sub r) m e) ▸ r)
  filter_upwards [c.ends, k.eventually h.outside] with y v d
  rwa [← d]

end SurfaceChart

theorem localInvariance [T2Space M.X] (L : ProtectedSurface M) (o : Orientation.Field M) :
    L.LocalInvariance o := by
  intro x m k
  obtain ⟨p, e⟩ := surfaceChart m k
  exact ⟨p.cell, e ▸ p.nhds, p.supportInvariance o⟩

end ProtectedSurface

theorem localTheory : LocalTheory where
  album L o := L.localInvariance o
  flip L o := (L.localInvariance o).signInvariance

end Sweep

theorem redCorrectionInvariant : RedCorrectionInvariant :=
  Sweep.localTheory.redCorrectionInvariant

end Diagram

end

end OAI.Geometry.ExoticSphere
