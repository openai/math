import OAI.Geometry.ExoticSphere.Excision.GluingCharts
import OAI.Geometry.Manifold.Collars.SupportedReparametrization

/-!
Smooth changes of collar coordinates adjust cylinder movies and preserve their grading.
-/

/-! Adjust coordinate windows by compactly supported motions, in particular via smooth
increasing profiles of (0,1) fixing both end germs. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}

structure CompactIsotopy (W : OrientedAmbient) where
  f : ℝ → Diffeo W.toOpenManifold W.toOpenManifold
  start : (f 0 : W.X → W.X) = id
  smooth : (R.prod W.toOpenManifold).atlas.SmoothMap W.atlas (fun z => f z.1 z.2)
  compact : ∃ s, IsCompact s ∧ ∀ r, EqOn (f r) id sᶜ

lemma CompactIsotopy.pos (m : CompactIsotopy W) (u : Orientation.Field W.toOpenManifold) :
    Manifold.Orientation.PreservesOrientation u u (m.f 1) :=
  Manifold.Orientation.PreservesOrientation.along (P := R) (fun t => m.f t)
    (show IsPreconnected (univ : Set ℝ) from isPreconnected_univ)
    (fun _ _ _ => m.smooth _) (fun _ _ => (m.f _).isLocalDiffeomorph)
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (by rw [m.start]; exact .identity _)

def SlabChart.adjust (g : SlabChart a b W) (m : CompactIsotopy W) : SlabChart a b W :=
  { g with
    f := g.f ∘ m.f 1
    pos := (m.pos g.orientation).comp g.pos
    inj := g.inj.comp (m.f 1).injective
    onto := (m.f 1).surjective.range_comp g.f |>.trans g.onto }

lemma SlabChart.adjust_moved (g : SlabChart a b W) (m : CompactIsotopy W) (p : PhasedFilling α β) :
    ((g.adjust m).framedDiagram p).AmbientIsotopic (g.framedDiagram p) :=
  have fit : CompatibleCharts p (g.adjust m) g (m.f 1) := compatibleCharts rfl

  ⟨m.f, m.start, m.smooth, m.compact,
    fit.frame (.refl _), fit.sends (.refl _),
    fun x _ => congrFun (fit.phase (.refl _)).symm x⟩

theorem splice (p q : Manifold.Collars.IncreasingDiffeo) {x y : ℝ} (h : x < y) (k : p x < q y) :
    ∃ r : Manifold.Collars.IncreasingDiffeo, (∀ t, t ≤ x → r =ᶠ[𝓝 t] p) ∧
      (∀ t, y ≤ t → r =ᶠ[𝓝 t] q) :=
  let ⟨r, _, _, hl, hu, m, n⟩ := p.splice q h k
  ⟨r, fun _ hx => (gt_mem_nhds (hx.trans_lt hl)).mono fun _ i => m _ i.le,
     fun _ hy => (lt_mem_nhds (hu.trans_le hy)).mono fun _ i => n _ i.le⟩

structure CollarDiffeo extends Manifold.Collars.IncreasingDiffeo where
  lo : fn =ᶠ[𝓝 0] id
  hi : fn =ᶠ[𝓝 1] id

instance : CoeFun CollarDiffeo (fun _ => ℝ → ℝ) := ⟨fun p => p.fn⟩

namespace CollarDiffeo

theorem exists_matching_germs (p q : Manifold.Collars.IncreasingDiffeo) {x d y : ℝ}
    (hx : 0 < x) (xd : x ≤ d) (dy : d < y) (yh : y ≤ 1)
    (hp : p 0 = 0) (jump : p d < q y) (tail : q =ᶠ[𝓝 1] id) :
    ∃ r : CollarDiffeo, (∀ t ∈ Icc x d, r =ᶠ[𝓝 t] p) ∧ (∀ t, y ≤ t → r =ᶠ[𝓝 t] q) := by
  obtain ⟨s, ls, rs⟩ := splice .refl p hx (show 0 < _ by simpa [hp] using p.strict hx)
  obtain ⟨t, lt, rt⟩ := splice s q dy ((rs _ xd).eq_of_nhds.trans_lt jump)
  exact ⟨⟨t, (lt _ (hx.le.trans xd)).trans (ls _ le_rfl), (rt _ yh).trans tail⟩,
    fun _ h => (lt _ h.2).trans (rs _ h.1), rt⟩

variable (p : CollarDiffeo)

lemma zero : p 0 = 0 := p.lo.eq_of_nhds

lemma one : p 1 = 1 := p.hi.eq_of_nhds

def toDiffeo : Diffeo openUnitInterval openUnitInterval := p.pos p.zero p.one

def blend (r : ℝ) : Manifold.Collars.IncreasingDiffeo :=
  Manifold.Collars.IncreasingDiffeo.blend .refl p.toIncreasingDiffeo (Real.smoothTransition r)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma blend_apply (r u) : p.blend r u = (1 - Real.smoothTransition r) * u +
    Real.smoothTransition r * p u := rfl

lemma blend_fix (r u) (h : p u = u) : p.blend r u = u := by rw [blend_apply, h]; ring

def interpolate (r : ℝ) : Diffeo openUnitInterval openUnitInterval :=
  (p.blend r).pos (p.blend_fix r _ p.zero) (p.blend_fix r _ p.one)

lemma smooth_blend : ContDiff ℝ ∞ (uncurry fun r u => p.blend r u) :=
  let h : ContDiff ℝ ∞ (Real.smoothTransition ∘ (@Prod.fst ℝ ℝ)) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  ((contDiff_const.sub h).mul contDiff_snd).add (h.mul (p.smooth.comp contDiff_snd))

lemma smooth_interpolate :
    (R.prod openUnitInterval).atlas.SmoothMap openUnitInterval.atlas
      (fun z => p.interpolate z.1 z.2) := by
  intro z
  apply SmoothStructure.contMDiffAt_cancel_left (Manifold.Orientation.positive_pos_val.regular _)
    Subtype.val_injective
  exact (p.smooth_blend.contMDiff.comp
    (contMDiff_fst.prodMk_space (Manifold.Orientation.positive_pos_val.regular.contMDiff.comp contMDiff_snd))) z

lemma support : ∃ K : Set OpenUnit, IsCompact K ∧ ∀ r, EqOn (p.interpolate r) id Kᶜ := by
  let K := Icc (0:ℝ) 1 \ interior {x | p x = x}
  have c : IsCompact K := isCompact_Icc.diff isOpen_interior
  have hc : IsCompact (Subtype.val ⁻¹' K : Set OpenUnit) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact c
    rw [Subtype.range_val]
    intro x hx
    rcases hx with ⟨⟨lo, hi⟩, n⟩
    constructor
    · refine lo.lt_of_ne ?_; rintro rfl
      exact n (mem_interior_iff_mem_nhds.mpr p.lo)
    · refine hi.lt_of_ne ?_; rintro rfl
      exact n (mem_interior_iff_mem_nhds.mpr p.hi)
  refine ⟨_, hc, fun r u hu => Subtype.ext (p.blend_fix r _ ?_)⟩
  exact show u.val ∈ {x | p x = x} from interior_subset (by_contra fun i => hu ⟨Ioo_subset_Icc_self u.prop,i⟩)

lemma compactIsotopy [T2Space W.X] {A : OpenManifold 3} [CompactSpace A.X]
    (i : A.X × OpenUnit → W.X) (reg : (A.prod openUnitInterval).atlas.LocalDiffeo W.atlas i)
    (inj : Injective i) :
    ∃ m : CompactIsotopy W, (m.f 1 : W.X → W.X) = Manifold.Collars.ExtendByIdentity.extend i
      (Prod.map id p.toDiffeo) := by
  let F (r : ℝ) := Prod.map (@id A.X) (p.interpolate r)
  obtain ⟨k, hk, off⟩ := p.support
  let K : Set (A.X × OpenUnit) := univ ×ˢ k
  have c : IsCompact (i '' K) := (isCompact_univ.prod hk).image reg.contMDiff.continuous
  have fix (r x) (hx : x ∉ K) : F r x = x :=
    Prod.ext rfl (off r (fun h => hx ⟨mem_univ _, h⟩))
  have loc (r) :=
    Manifold.Collars.ExtendByIdentity.regular (X := A.prod openUnitInterval) (Y := W.toOpenManifold)
    reg inj c.isClosed (A.atlas.id_local.prod (p.interpolate r).isLocalDiffeomorph) (fix r)
  refine ⟨⟨fun r => (loc r).diffeomorphOfBijective
      ⟨Manifold.Collars.ExtendByIdentity.inj inj (injective_id.prodMap (p.interpolate r).injective),
        Manifold.Collars.ExtendByIdentity.surjective inj (surjective_id.prodMap (p.interpolate r).surjective)⟩,
    ?_, ?_, i '' K, c, fun r _ hx => Manifold.Collars.ExtendByIdentity.off inj (fix r) hx⟩, ?_⟩
  · funext x
    change Manifold.Collars.ExtendByIdentity.extend i (F 0) x = x
    by_cases hx : x ∈ range i
    · obtain ⟨⟨x, r⟩, rfl⟩ := hx
      rw [Manifold.Collars.ExtendByIdentity.inside inj]
      exact congrArg i (Prod.ext rfl (Subtype.ext
        (show p.blend 0 r.val = r.val by simp [blend_apply])))
    · exact Manifold.Collars.ExtendByIdentity.outside _ hx
  · have s : (R.prod (A.prod openUnitInterval)).atlas.SmoothMap (R.prod openUnitInterval).atlas
          (fun z => (z.1, z.2.2)) := contMDiff_fst.prodMk contMDiff_snd.snd
    have t : (R.prod (A.prod openUnitInterval)).atlas.SmoothMap A.atlas
          (fun z => z.2.1) := contMDiff_snd.fst
    have u := ContMDiff.comp p.smooth_interpolate s
    have v := ContMDiff.prodMk t u
    exact Manifold.Collars.ExtendByIdentity.family (X := A.prod openUnitInterval)
      (Y := W.toOpenManifold) (P := R)
      reg inj F c.isClosed v fix
  · change Manifold.Collars.ExtendByIdentity.extend i (F 1) = _
    exact congrArg (Manifold.Collars.ExtendByIdentity.extend i)
      (funext fun x => Prod.ext rfl (Subtype.ext
        (show p.blend 1 x.2.val = p x.2.val by simp [blend_apply])))

end CollarDiffeo
end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}

variable {N : Manifold.Collars.OrientedManifold 3}

structure BoundaryChart (S : Ambient) (N : Manifold.Collars.OrientedManifold 3) where
  page : Diffeo N.toOpenManifold (boundaryAtlas S)
  ne : Nonempty N.X

abbrev liftedBoundary (N : Manifold.Collars.OrientedManifold 3) := closedSite PhaseMode.lifted N

lemma BoundaryChart.compact (y : BoundaryChart S N) : CompactSpace N.X :=
  y.page.toHomeomorph.symm.compactSpace

def BoundaryChart.wire (y : BoundaryChart S N) (α : PhasedBoundary a) :
    PhasedTangle (liftedBoundary N) := by
  let w := pullFrame N.toOpenManifold (B := boundaryAtlas S) y.page a.link.sheet.frame
  have hg := @readSheet 1 S.Y _ S.chartsY S.smoothY _ _ _ α.phase
    N.toOpenManifold _ (localDiffeoAt_diffeo y.page)
  haveI := y.compact
  have nil (z : N.withoutBoundary.bd.X) : False := by cases z
  let d : OpenUnit := ⟨1/2, by norm_num⟩
  have hc : IsClosed (TangleCategory.support w) := by
    have e : TangleCategory.support w = y.page ⁻¹' a.link.sheet.support := Set.ext fun z =>
      (localDiffeoAt_diffeo y.page z).supp_iff.trans a.link.sheet.frame_ne
    exact e.symm ▸ a.link.closed.preimage y.page.continuous
  exact ⟨⟨w, hg.1, ⟨d, fun z => (nil z.1).elim⟩,
    hc, (isClosed_closure (X := N.X)).isCompact⟩,
    α.f ∘ y.page, hg.2, ⟨d, fun z => (nil z.1).elim⟩, (isClosed_closure (X := N.X)).isCompact⟩

variable {c d : Boundary S}

structure CylinderChart (y : BoundaryChart S N) (p : PhasedFilling α β) (γ : PhasedBoundary c)
    (δ : PhasedBoundary d) where
  chart : SlabChart a b (interval N)
  height : ℝ → ℝ
  continuous : Continuous height
  height_eq (x : N.X × OpenUnit) : S.height (chart.f x) = height x.2.val
  narrow (u) : u ∈ Icc (0 : ℝ) 1 → height u ∈ collarInterval ∧ height u ∈ Icc a.time b.time
  page : proj S ∘ chart.f = y.page ∘ Prod.fst
  low : ∀ᶠ r in 𝓝 (height 0), AgreesOnSlice p γ r
  high : ∀ᶠ r in 𝓝 (height 1), AgreesOnSlice p δ r

variable {p : PhasedFilling α β} {γ : PhasedBoundary c} {δ : PhasedBoundary d}
  {y : BoundaryChart S N}

lemma read_boundary (y : BoundaryChart S N) (γ : PhasedBoundary c) (w : SlabChart a b W)
    {k : ℕ} {D : OpenManifold k} {x : D.X} {m : D.X → W.X} (hm : SmoothAt D W.toOpenManifold m x)
    (h : AgreesAt p γ (w.f (m x))) {i : D.X → N.X} (hi : SmoothAt D N.toOpenManifold i x)
    (eqn : proj S ∘ (w.f ∘ m) =ᶠ[𝓝 x] y.page ∘ i) :
    pullFrame D m (w.framedDiagram p).diagram.w x = pullFrame D i (y.wire γ).tangle.w x ∧
    (w.framedDiagram p).phase (m x) = (y.wire γ).phase (i x) :=
  ⟨(agreesAt_read w h hm).trans ((pullFrame_germ _ eqn).trans
    (hi.pullFrame_comp (localDiffeoAt_diffeo y.page _).smoothAt _).symm),
    h.phase.trans (congrArg γ.f eqn.eq_of_nhds)⟩

lemma exists_shortCollar {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∃ d : OpenUnit, d.val < 1/2 ∧ ∀ t ∈ Icc 0 d.val, P t := by
  obtain ⟨r, hr, k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨d, hd, lt⟩ := exists_between (lt_min hr (show (0 : ℝ) < 1/2 by norm_num))
  obtain ⟨dr, dh⟩ := lt_min_iff.mp lt
  refine ⟨⟨d, hd, by linarith⟩, dh, fun t ht => k ?_⟩
  simpa [abs_of_nonneg ht.1] using ht.2.trans dr.le

namespace CylinderChart
variable (g : CylinderChart y p γ δ)

lemma boundary {z : N.X × OpenUnit} {c' : Boundary S} {η : PhasedBoundary c'}
    (h : AgreesAt p η (g.chart.f z)) :
    (g.chart.framedDiagram p).diagram.w z = pullFrame (N.toOpenManifold.prod openUnitInterval)
      Prod.fst (y.wire η).tangle.w z ∧
    (g.chart.framedDiagram p).phase z = (y.wire η).phase z.1 := by
  have e :=
    read_boundary y η g.chart (D := N.toOpenManifold.prod openUnitInterval)
      (x := z) smoothAt_id h smoothAt_fst
    (show proj S ∘ g.chart.f =ᶠ[𝓝 z] _ by rw [g.page])
  erw [pullFrame_id] at e
  exact e

lemma short_ends :
    ∃ h : OpenUnit, h.val < 1/2 ∧
      (∀ r ∈ Icc (0 : ℝ) h.val, AgreesOnSlice p γ (g.height r)) ∧
      (∀ r ∈ Icc (1-h.val) 1, AgreesOnSlice p δ (g.height r)) := by
  have ct : Tendsto (fun r : ℝ => 1-r) (𝓝 0) (𝓝 1) := by
    simpa using (show Continuous (fun r : ℝ => 1-r) by fun_prop).tendsto 0
  obtain ⟨h, l, k⟩ := exists_shortCollar ((g.continuous.continuousAt.eventually g.low).and
    (ct.eventually (g.continuous.continuousAt.eventually g.high)))
  exact ⟨h, l, fun r hr => (k r hr).1, fun r hr => by
    simpa using (k (1-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩).2⟩

def cylinderMovie : PhasedFilm S.ballData (y.wire γ) (y.wire δ) where
  toPhasedDiagram := g.chart.framedDiagram p
  strip := by
    obtain ⟨h, _, L, U⟩ := g.short_ends
    refine ⟨⟨h, ?_, ?_, fun x => by cases x⟩, g.chart.closed p.rep, ?_⟩
    · intro x r hr
      exact (g.boundary (L _ ⟨r.prop.1.le, le_of_lt hr⟩ _ (g.height_eq (x, r)))).1.trans
        (pullFrame_fst (A := N.toOpenManifold) (B := openUnitInterval) _ _)
    · intro x r hr
      exact (g.boundary (U r.val ⟨by linarith, r.prop.2.le⟩ _ (g.height_eq (x, r)))).1.trans
        (pullFrame_fst (A := N.toOpenManifold) (B := openUnitInterval) _ _)
    · have := y.compact
      apply ((isCompact_univ (X := N.X)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset isClosed_closure
      apply closure_minimal _ (isClosed_univ.prod isClosed_Icc)
      rintro _ ⟨x, _, rfl⟩
      exact ⟨mem_univ _, Ioo_subset_Icc_self x.2.prop⟩
  small := by
    have := y.compact
    exact (isClosed_closure (X := N.X)).isCompact
  collar := by
    obtain ⟨h, _, L, U⟩ := g.short_ends
    exact ⟨h,
      fun x r hr => (g.boundary (L _ ⟨r.prop.1.le, le_of_lt hr⟩ _ (g.height_eq (x, r)))).2,
      fun x r hr => (g.boundary (U r.val ⟨by linarith, r.prop.2.le⟩ _ (g.height_eq (x, r)))).2,
      fun x => by cases x⟩

lemma degree : g.cylinderMovie.eval = BoundaryComparison.degree p := by
  have e : TangleCategory.support (liftedBoundary N).ends.points.w = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun x => by cases x)
  unfold PhasedFilm.eval TangleCategory.degree
  rw [e, ncard_empty, Nat.cast_zero, Int.zero_ediv]
  exact (add_zero _).trans (g.chart.degree p)

def collarWidth := g.short_ends.choose

lemma trim_small : g.collarWidth.val < 1/2 := g.short_ends.choose_spec.1

lemma fits {a' b' : Boundary S} {w : SlabChart a' b' W}
    {e : (interval N).X → W.X}
    (sm : ∀ x, SmoothAt (interval N).toOpenManifold W.toOpenManifold e x)
    (page : proj S ∘ (w.f ∘ e) = y.page ∘ Prod.fst)
    (t : ℝ → ℝ)
    (when : ∀ x : N.X × OpenUnit, S.height (w.f (e x)) = t x.2.val)
    (mono : Monotone t ∨ Antitone t)
    (low : t 0 = g.height 0) (high : t 1 = g.height 1)
    (core : EqOn t g.height (Icc g.collarWidth.val (1-g.collarWidth.val))) :
    CompatibleCharts p g.chart w e := by
  refine ⟨sm, subset_univ _, fun z _ => ?_⟩
  have ends {l r} (lr : l ≤ r) (sub : Icc l r ⊆ Icc 0 1)
      (L : t l = g.height l) (R : t r = g.height r)
      {b'' : Boundary S} {η : PhasedBoundary b''} (hs : ∀ x ∈ Icc l r, AgreesOnSlice p η (g.height x))
      (m : z.2.val ∈ Icc l r) : AgreesNearSupport p g.chart.f (w.f ∘ e) z := by
    have mid : t z.2.val ∈ uIcc (g.height l) (g.height r) := by
      rw [← L, ← R]
      exact (mono.elim Monotone.mapsTo_uIcc Antitone.mapsTo_uIcc)
        (by rwa [uIcc_of_le lr])
    obtain ⟨v, hv, eqn⟩ := intermediate_value_uIcc g.continuous.continuousOn mid
    rw [uIcc_of_le lr] at hv
    have height' : S.height ((w.f ∘ e) z) = g.height v := (when z).trans eqn.symm
    exact .inr ⟨show S.height _ ∈ _ from height'.symm ▸ (g.narrow v (sub hv)).2,
      by rw [page, g.page],
      _, η, hs _ m _ (g.height_eq z), hs _ hv _ height'⟩
  have lt : g.collarWidth.val ≤ 1-g.collarWidth.val := by linarith [g.trim_small]
  have ht := Ioo_subset_Icc_self g.collarWidth.prop
  rcases le_or_gt z.2.val g.collarWidth.val with l|hl
  · exact ends ht.1 (Icc_subset_Icc le_rfl ht.2) low (core ⟨le_rfl, lt⟩)
      g.short_ends.choose_spec.2.1 ⟨z.2.prop.1.le, l⟩
  rcases le_or_gt (1-g.collarWidth.val) z.2.val with u|hu
  · exact ends (sub_le_self _ ht.1) (Icc_subset_Icc (sub_nonneg.mpr ht.2) le_rfl)
      (core ⟨lt, le_rfl⟩) high g.short_ends.choose_spec.2.2 ⟨u, z.2.prop.2.le⟩
  left
  filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.eventually
    (Icc_mem_nhds hl hu)] with x hx
  have narrow := (g.narrow _ (Ioo_subset_Icc_self x.2.prop)).1
  apply (at_height narrow (g.height_eq x)).symm.trans

  rw [show proj S (g.chart.f x) = proj S ((w.f ∘ e) x) from congrFun (g.page.trans page.symm) x]
  exact at_height narrow ((when x).trans (core hx))

lemma adjust (r : CollarDiffeo) :
    ∃ g' : CylinderChart y p γ δ, (g'.cylinderMovie.toPhasedDiagram.AmbientIsotopic
        g.cylinderMovie.toPhasedDiagram) ∧
      g'.height = g.height ∘ r := by
  have := y.compact
  have : T2Space (interval N).X := inferInstanceAs <| T2Space (N.X × OpenUnit)
  obtain ⟨m, moves⟩ := r.compactIsotopy (W := interval N) (A := N.toOpenManifold) id
    (N.toOpenManifold.prod openUnitInterval).atlas.id_local injective_id
  have eqn (x) : (g.chart.adjust m).f x = g.chart.f (x.1, r.toDiffeo x.2) :=
    congrArg g.chart.f ((congrFun moves x).trans (Manifold.Collars.ExtendByIdentity.inside injective_id _ _))
  refine ⟨{
    chart := g.chart.adjust m
    height := g.height ∘ r
    continuous := g.continuous.comp r.continuous
    height_eq x := (congrArg _ (eqn x)).trans (g.height_eq _)
    narrow u hu := g.narrow _ ⟨r.zero ▸ r.mono hu.1, r.one ▸ r.mono hu.2⟩
    page := funext fun x => (congrArg _ (eqn x)).trans (congrFun g.page _)
    low := by rw [comp_apply,r.zero]; exact g.low
    high := by rw [comp_apply,r.one]; exact g.high
  }, g.chart.adjust_moved m p, rfl⟩

end CylinderChart
end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere

/-! Literal affine cylinder slices and time reflection. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}

def linearProfile (s t : ℝ) (h : s < t) : Manifold.Collars.IncreasingDiffeo where
  fn u := s + u * (t - s)
  smooth := by fun_prop
  speed := by simpa using sub_pos.mpr h
  onto v := ⟨(v-s)/(t-s), by field_simp [sub_ne_zero.mpr h.ne']; ring⟩

lemma linearProfile_zero {s t h} : linearProfile s t h 0 = s := by simp [linearProfile]

lemma linearProfile_one {s t h} : linearProfile s t h 1 = t := by simp [linearProfile]

lemma linearProfile_mem {s t h} {r} (hr : r ∈ Icc (0 : ℝ) 1) : linearProfile s t h r ∈ Icc s t :=
  ⟨linearProfile_zero.symm.trans_le ((linearProfile _ _ h).mono hr.1),
    ((linearProfile _ _ h).mono hr.2).trans_eq linearProfile_one⟩

lemma narrow_span {s t h} (hs : s ∈ collarInterval) (ht : t ∈ collarInterval) {r}
    (hr : r ∈ Icc (0 : ℝ) 1) : linearProfile s t h r ∈ collarInterval :=
  ⟨hs.1.trans_le (linearProfile_mem hr).1, (linearProfile_mem hr).2.trans_lt ht.2⟩

variable {N : Manifold.Collars.OrientedManifold 3}

def BoundaryChart.positive (y : BoundaryChart S N) : Prop :=
  ∀ x r, r ∈ collarInterval →
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.withReal N.orientation)
      (Manifold.Orientation.ofOrientedChart (n := 4) S.orientation)
      (fun z => S.collar (z.2, y.page z.1)) (x, r)

section
variable {y : BoundaryChart S N}

def cylinderSlabChart (hy : y.positive) (ha : a.time ∈ collarInterval)
    (hb : b.time ∈ collarInterval) (h : a.time < b.time) :
    SlabChart a b (interval N) where
  f z := S.collar (linearProfile _ _ h z.2.val, y.page z.1)
  orientation := Manifold.Orientation.withOpenInterval _
  orientation_eq := rfl
  pos := by
    have m :
        Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval
            N.orientation) (Manifold.Orientation.withReal N.orientation)
        (Prod.map id (fun r => linearProfile _ _ h r.val)) := by
      rw [Manifold.Orientation.withOpenInterval_eq, Manifold.Orientation.withReal_eq]
      exact (Manifold.Orientation.PreservesOrientation.identity _).prod
        (Manifold.Orientation.positive_pos_val.comp (linearProfile _ _ h).positive)
    exact Manifold.Orientation.positive_of fun z => (m.pointwise z).comp
      (hy _ _ (narrow_span ha hb (Ioo_subset_Icc_self z.2.prop)))
  inj := by
    rintro ⟨x, r⟩ ⟨z, t⟩ eqn
    have s (u : OpenUnit) (v) := mem_collarSource
      (narrow_span (h := h) ha hb (Ioo_subset_Icc_self u.prop)) (y.page v)
    have eq := S.collar.injOn (s r x) (s t z) eqn
    exact Prod.ext (y.page.injective (congrArg Prod.snd eq))
      (Subtype.ext ((linearProfile _ _ h).inj (congrArg Prod.fst eq)))
  onto := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, t⟩, rfl⟩
      apply S.mem_gap.mpr
      rw [height (narrow_span ha hb (Ioo_subset_Icc_self t.prop))]
      exact ((linearProfile _ _ h).maps_Ioo linearProfile_zero linearProfile_one _).mpr t.prop
    · intro x hx
      obtain ⟨t, te⟩ := (linearProfile _ _ h).onto (S.height x)
      obtain ⟨z, ze⟩ := y.page.surjective (proj S x)
      refine ⟨⟨z, t, ((linearProfile _ _ h).maps_Ioo linearProfile_zero linearProfile_one t).mp
            (by rwa [te])⟩, ?_⟩
      change S.collar (linearProfile _ _ h t, y.page.toEquiv z) = x
      rw [te, ze]
      exact at_height ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩ rfl
  ne := y.ne.elim fun x => ⟨⟨x, 1/2, by norm_num⟩⟩

def cylinderChartOfSlice (hy : y.positive) (ha : a.time ∈ collarInterval)
    (hb : b.time ∈ collarInterval)
    (p : PhasedFilling α β) : CylinderChart y p α β where
  chart := cylinderSlabChart hy ha hb p.rep.valid.lt
  height := linearProfile _ _ p.rep.valid.lt
  continuous := (linearProfile _ _ _).continuous
  height_eq x := height (narrow_span ha hb (Ioo_subset_Icc_self x.2.prop)) _
  narrow _ h := ⟨narrow_span ha hb h, linearProfile_mem h⟩
  page := funext fun x => proj_collar (narrow_span ha hb (Ioo_subset_Icc_self x.2.prop)) _
  low := by rw [linearProfile_zero]; exact near_floor p
  high := by rw [linearProfile_one]; exact near_ceiling p

end

def rev (r : OpenUnit) : OpenUnit :=
  ⟨1-r.val, sub_pos.mpr r.prop.2, sub_lt_self _ r.prop.1⟩

lemma rev_rev (r) : rev (rev r) = r := Subtype.ext (sub_sub_cancel _ _)

lemma neg_rev :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation.neg rev :=
  Manifold.Orientation.positive_pos_val.neg.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_pos_val.comp
    (Manifold.Orientation.negative_real (f := fun x => 1-x) (by fun_prop) (by simp)))

def BoundaryChart.orient (y : BoundaryChart S N) (w : Orientation.Field N.toOpenManifold) :
    BoundaryChart S { N with orientation := w } := ⟨y.page, y.ne⟩

namespace CylinderChart

variable {c d : Boundary S} {γ : PhasedBoundary c} {δ : PhasedBoundary d}
  {p : PhasedFilling α β} {y : BoundaryChart S N} {w : Orientation.Field N.toOpenManifold}
  (g : CylinderChart y p γ δ)

def reflect (e : w = N.orientation.neg) :
    CylinderChart (y.orient w) p δ γ where
  chart := {
    f := g.chart.f ∘ Prod.map id rev
    orientation := Manifold.Orientation.withOpenInterval w
    orientation_eq := rfl
    pos := by
      have pos :
          Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval w)
            g.chart.orientation (Prod.map id rev) := by
        have eqn : g.chart.orientation = Manifold.Orientation.withOpenInterval N.orientation :=
          Manifold.TangentOrientation.AtlasOrientation.ext g.chart.orientation_eq
        erw [eqn, e, Manifold.Orientation.withOpenInterval_eq,
            Manifold.Orientation.withOpenInterval_eq, Manifold.Orientation.rightFirst_neg_left,
            ← Manifold.Orientation.rightFirst_neg_right]
        exact (Manifold.Orientation.PreservesOrientation.identity _).prod neg_rev.negL
      exact pos.comp g.chart.pos
    inj := g.chart.inj.comp (injective_id.prodMap (Involutive.injective rev_rev))
    onto := ((surjective_id.prodMap (Involutive.surjective rev_rev)).range_comp
        g.chart.f).trans g.chart.onto
    ne := g.chart.ne
  }
  height := fun u => g.height (1-u)
  continuous := g.continuous.comp (continuous_const.sub continuous_id)
  height_eq x := g.height_eq (x.1, rev x.2)
  narrow u hu := g.narrow _ ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  page := funext fun x => congrFun g.page (x.1, rev x.2)
  low := by simpa using g.high
  high := by simpa using g.low

lemma reflect_by (e : w = N.orientation.neg) :
    g.cylinderMovie.MapsTo (g.reflect e).cylinderMovie (revTime (liftedBoundary N)) := by
  have fit : CompatibleCharts p g.chart (g.reflect e).chart (Prod.map id rev) :=
    compatibleCharts (funext fun x => (congrArg g.chart.f (show (x.1, rev (rev x.2)) = x from Prod.ext rfl (rev_rev x.2))).symm)
  exact ⟨fit.sends (.refl _), fit.frame (.refl _), fun x _ => congrFun (fit.phase (.refl _)) x⟩

end CylinderChart
end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere
