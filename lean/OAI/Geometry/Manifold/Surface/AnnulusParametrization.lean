import OAI.Geometry.Manifold.RegularCurves
import OAI.Topology.GermGluing

/-!
An annular region in the plane is parametrized with prescribed charts near its boundary circles and
along a radial segment between them.
-/

/-! ## Planar cylinder theorem -/

namespace OAI.Geometry.Manifold.Surface.AnnulusParametrization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing
open Set Function Filter _root_.Topology
open Skein.FramedFamily PlanarIsotopy

abbrev CylinderPoint := Circle × ℝ

abbrev openCylinder := smoothCircle.prod R

abbrev level (b : ℝ) : Set CylinderPoint := Prod.snd ⁻¹' {b}

abbrev strip (b : ℝ) : Set CylinderPoint := Prod.snd ⁻¹' Icc (-1) b

abbrev closedStrip := strip 1

abbrev upperStrip : Set CylinderPoint := Prod.snd ⁻¹' Ioc 0 1

abbrev belowTop : Set CylinderPoint := Prod.snd ⁻¹' Iic 1

abbrev lowerHeight : ℝ := -5/8

abbrev lowerRegion : Set CylinderPoint := Prod.snd ⁻¹' Iic lowerHeight

/-- Q is the planar compact domain. -/
structure BoundaryCharts where
  region : Set ℂ
  closed : IsClosed region
  lowerChart : CylinderPoint → ℂ
  lowerChart_loc (z : CylinderPoint) : Skein.FramedFamily.LocalDiffeoAt openCylinder ComplexPlane lowerChart z
  lowerChart_inj : Injective lowerChart
  outerBoundary_closed : IsClosed (lowerChart '' lowerRegion)
  large : lowerChart '' lowerRegion ∈ cocompact ℂ
  mem_iff (z) (w : z.2 ≤ lowerHeight) : lowerChart z ∈ region ↔ -1 ≤ z.2
  upperChart : CylinderPoint → ℂ
  upperChart_maps : MapsTo upperChart upperStrip region
  upperChart_inj : InjOn upperChart upperStrip
  upperChart_cont : ContinuousOn upperChart upperStrip
  short (r) (pos : 0 < r) : IsClosed (region \ upperChart '' (Prod.snd ⁻¹' Ioc r 1))
  upperChart_loc (z : CylinderPoint) : z.2 ∈ Ioo 0 1 → Skein.FramedFamily.LocalDiffeoAt openCylinder ComplexPlane upperChart z
  terminal (x) : upperChart (x, 1) ∉ lowerChart '' lowerRegion
  inside (y) : y ∈ region → y ∉ lowerChart '' level (-1) → y ∉ upperChart '' level 1 → region ∈ 𝓝 y
  radialChart : CylinderPoint → ℂ
  ray : Circle
  radialSegment_loc (t : ℝ) : t ∈ Ico lowerHeight 1 → Skein.FramedFamily.LocalDiffeoAt openCylinder ComplexPlane radialChart (ray, t)
  radialSegment_start : radialChart =ᶠ[𝓝 (ray, lowerHeight)] lowerChart
  radialSegment_finish : radialChart =ᶠ[𝓝[belowTop] (ray, 1)] upperChart
  ray_inj : InjOn (fun t => radialChart (ray, t)) (Icc lowerHeight 1)
  ray_lowerRegion (t) : t ∈ Ioc lowerHeight 1 → radialChart (ray, t) ∉ lowerChart '' lowerRegion
  ray_terminal (t) : t ∈ Ico lowerHeight 1 → radialChart (ray, t) ∉ upperChart '' level 1

/-- The desired parametrization. -/
structure Parametrizes (s : BoundaryCharts) (f : CylinderPoint → ℂ) : Prop where
  cont : ContinuousOn f closedStrip
  image : f '' closedStrip = s.region
  inj : InjOn f closedStrip
  loc (z : CylinderPoint) : z.2 ∈ Ioo (-1) 1 → Skein.FramedFamily.LocalDiffeoAt openCylinder ComplexPlane f z
  lowerRegion (z) : z.2 ≤ lowerHeight → f =ᶠ[𝓝 z] s.lowerChart
  upper_germ (x) : f =ᶠ[𝓝 (x, 1)] s.upperChart
  radialSegment (t) : t ∈ Icc lowerHeight 1 → f =ᶠ[𝓝[belowTop] (s.ray, t)] s.radialChart

lemma compact_strip (l r : ℝ) : IsCompact (Prod.snd ⁻¹' Icc l r : Set CylinderPoint) := by
  rw [← univ_prod]
  exact isCompact_univ.prod isCompact_Icc

lemma compact_level (b) : IsCompact (level b) := by
  rw [level, ← Icc_self]
  exact compact_strip b b

abbrev topStrip (r : ℝ) : Set CylinderPoint := Prod.snd ⁻¹' Icc r 1

lemma top_upperStrip {r : ℝ} (hr : 0 < r) : topStrip r ⊆ upperStrip :=
  preimage_mono (Icc_subset_Ioc_left hr)

namespace BoundaryCharts
variable (s : BoundaryCharts)

def radialSegment (b : ℝ) : Set CylinderPoint := {s.ray} ×ˢ Icc lowerHeight b

lemma compact_radialSegment (b) : IsCompact (s.radialSegment b) :=
  isCompact_singleton.prod isCompact_Icc

lemma loc_radialSegment {b z} (hb : b < 1) (hz : z ∈ s.radialSegment b) :
    Skein.FramedFamily.LocalDiffeoAt openCylinder ComplexPlane s.radialChart z := by
  obtain ⟨_, _⟩ := z
  obtain ⟨rfl, lo, hi⟩ := hz
  exact s.radialSegment_loc _ ⟨lo, hi.trans_lt hb⟩

lemma lowerChart_cont : Continuous s.lowerChart :=
  continuous_iff_continuousAt.mpr fun z => (s.lowerChart_loc z).continuous

structure AdmissibleHeight (b : ℝ) : Prop where
  pos : 0 < b
  lt : b < 1
  safe : ∀ z ∈ topStrip b, s.upperChart z ∉ s.lowerChart '' lowerRegion
  cross : ∀ z ∈ s.radialSegment b, ∀ w ∈ level b, s.radialChart z = s.upperChart w → z = w
  germ : ∀ t ∈ Icc b 1, s.radialChart =ᶠ[𝓝[belowTop] (s.ray, t)] s.upperChart

omit s in
lemma holds_near_top {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 1, P r) :
    ∃ u ∈ Ioo 0 1, ∀ r ∈ Icc u 1, P r := by
  obtain ⟨m, n, ⟨l, h⟩, j⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨u, k, w⟩ := exists_between (max_lt zero_lt_one l)
  exact ⟨u, ⟨(max_lt_iff.mp k).1, w⟩, fun r hr => j
    ⟨(max_lt_iff.mp k).2.trans_le hr.1, hr.2.trans_lt h⟩⟩

lemma clears {K : Set ℂ} (c : IsClosed K)
    (h : ∀ x, s.upperChart (x, 1) ∉ K) :
    ∃ u ∈ Ioo 0 1, ∀ z ∈ topStrip u, s.upperChart z ∉ K := by
  have g : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ x ∈ univ, (x, r) ∈ upperStrip → s.upperChart (x, r) ∉ K := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have l : ∀ᶠ z in 𝓝[upperStrip] (x, 1), s.upperChart z ∉ K :=
      (s.upperChart_cont (x, 1) ⟨zero_lt_one, le_rfl⟩) (c.isOpen_compl.mem_nhds (h x))
    exact (continuous_swap.continuousAt (x := ((1 : ℝ), x))).eventually
      (eventually_nhdsWithin_iff.mp l)
  obtain ⟨u, hu, w⟩ := holds_near_top g
  exact ⟨u, hu, fun z hz => w z.2 hz z.1 trivial (top_upperStrip hu.1 hz)⟩

lemma exists_admissibleHeight : ∃ b, s.AdmissibleHeight b := by
  have h : ∀ᶠ t in 𝓝 (1 : ℝ), s.radialChart =ᶠ[𝓝[belowTop] (s.ray, t)] s.upperChart := by
    exact (continuous_const.prodMk continuous_id).continuousAt.eventually
      ((eventually_nhdsWithin_iff.mp s.radialSegment_finish).eventually_nhds.mono
        fun _ e => eventually_nhdsWithin_iff.mpr e)
  obtain ⟨u, ⟨pos, lt⟩, g⟩ := holds_near_top h
  obtain ⟨d, ⟨_, ld⟩, no⟩ := s.clears (s.outerBoundary_closed.union
      ((s.compact_radialSegment u).image_of_continuousOn
        (fun _ hz => (s.loc_radialSegment lt hz).continuous.continuousWithinAt)).isClosed)
    (fun x => by
      rw [mem_union, not_or]
      refine ⟨s.terminal x, ?_⟩
      rintro ⟨⟨_, t⟩, ⟨rfl, lo, hi⟩, e⟩
      exact s.ray_terminal t ⟨lo, hi.trans_lt lt⟩ ⟨(x, 1), rfl, e.symm⟩)
  refine ⟨max u d, pos.trans_le (le_max_left ..), max_lt lt ld,
    fun z hz q => no z ⟨(max_le_iff.mp hz.1).2, hz.2⟩ (Or.inl q), ?_,
    fun t ht => g t ⟨(max_le_iff.mp ht.1).1, ht.2⟩⟩
  rintro ⟨_, t⟩ ⟨rfl, lo, hi⟩ ⟨x, _⟩ rfl e
  have one := (max_lt lt ld).le
  rcases le_total t u with tu|tu
  · exact (no (x, max u d) ⟨le_max_right .., one⟩
      (Or.inr ⟨(s.ray, t), ⟨rfl, lo, tu⟩, e⟩)).elim
  have t1 := hi.trans one
  refine s.upperChart_inj ⟨pos.trans_le tu, t1⟩ ⟨pos.trans_le (le_max_left ..), one⟩ ?_
  exact ((g t ⟨tu, t1⟩).self_of_nhdsWithin t1).symm.trans e

end BoundaryCharts

end

end OAI.Geometry.Manifold.Surface.AnnulusParametrization

/-! ## Sew three local charts together along a connected skeleton -/

namespace OAI.Geometry.Manifold.Surface.AnnulusParametrization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing
open Set Function Filter _root_.Topology
open Skein.FramedFamily PlanarIsotopy

abbrev AgreesNear (S : Set CylinderPoint) (f g : CylinderPoint → ℂ) :=
  ∀ z ∈ S, f =ᶠ[𝓝 z] g

structure RegularOn (S : Set CylinderPoint) (f : CylinderPoint → ℂ) : Prop where
  closed : IsClosed S
  inj : InjOn f S
  loc : ∀ z ∈ S, Skein.FramedFamily.LocalDiffeoAt openCylinder ComplexPlane f z

lemma RegularOn.unite {S T f g} (hf : RegularOn S f) (hg : RegularOn T g)
    (meet : AgreesNear (S ∩ T) f g)
    (cross : ∀ z ∈ S, ∀ w ∈ T, f z = g w → z = w) :
    ∃ j, RegularOn (S ∪ T) j ∧ AgreesNear S j f ∧ AgreesNear T j g := by
  obtain ⟨j, h, k⟩ :=
    Topology.GermGluing.pair hf.closed hg.closed (eventually_nhdsSet_iff_forall.mpr meet)
  have h : AgreesNear S j f := eventually_nhdsSet_iff_forall.mp h
  have k : AgreesNear T j g := eventually_nhdsSet_iff_forall.mp k
  refine ⟨j, ⟨hf.closed.union hg.closed, ?_, ?_⟩, h, k⟩
  · rintro x (a|a) y (b|b) e
    · rw [(h x a).eq_of_nhds, (h y b).eq_of_nhds] at e; exact hf.inj a b e
    · rw [(h x a).eq_of_nhds, (k y b).eq_of_nhds] at e; exact cross x a y b e
    · rw [(k x a).eq_of_nhds, (h y b).eq_of_nhds] at e; exact (cross y b x a e.symm).symm
    · rw [(k x a).eq_of_nhds, (k y b).eq_of_nhds] at e; exact hg.inj a b e
  rintro z (a|a)
  · exact (hf.loc z a).congr (h z a).symm
  exact (hg.loc z a).congr (k z a).symm

namespace BoundaryCharts
variable (s : BoundaryCharts) {b : ℝ}

lemma lowerChart_regularOn : RegularOn lowerRegion s.lowerChart :=
  ⟨isClosed_Iic.preimage continuous_snd, s.lowerChart_inj.injOn, fun z _ => s.lowerChart_loc z⟩

lemma radialChart_regularOn (l : b < 1) : RegularOn (s.radialSegment b) s.radialChart := by
  refine ⟨(s.compact_radialSegment b).isClosed, ?_, fun _ => s.loc_radialSegment l⟩
  rintro ⟨_, _⟩ ⟨rfl, lo, hi⟩ ⟨_, _⟩ ⟨rfl, lo', hi'⟩ e
  exact Prod.ext rfl (s.ray_inj ⟨lo, hi.trans l.le⟩ ⟨lo', hi'.trans l.le⟩ e)

lemma start (l : b < 1) :
    ∃ j, RegularOn (lowerRegion ∪ s.radialSegment b) j ∧ AgreesNear lowerRegion j s.lowerChart ∧
      AgreesNear (s.radialSegment b) j s.radialChart := by
  apply s.lowerChart_regularOn.unite (s.radialChart_regularOn l)
  · rintro ⟨_, t⟩ ⟨h, rfl, lo, _⟩
    obtain rfl : t = lowerHeight := le_antisymm h lo
    exact s.radialSegment_start.symm
  rintro z hz ⟨_, t⟩ ⟨rfl, lo, hi⟩ e
  rcases (show lowerHeight ≤ t from lo).eq_or_lt with rfl|h
  · exact s.lowerChart_inj (e.trans s.radialSegment_start.eq_of_nhds)
  exact (s.ray_lowerRegion t ⟨h, hi.trans l.le⟩ ⟨z, hz, e⟩).elim

def spine (b) := lowerRegion ∪ s.radialSegment b ∪ level b

structure MatchesCharts (b : ℝ) (j : CylinderPoint → ℂ) : Prop where
  foot : AgreesNear lowerRegion j s.lowerChart
  ray : AgreesNear (s.radialSegment b) j s.radialChart
  edge : AgreesNear (level b) j s.upperChart

namespace AdmissibleHeight
variable {s} (c : s.AdmissibleHeight b)

include c

lemma lowerHeight_lt : lowerHeight < b := lt_trans (by norm_num [lowerHeight]) c.pos

lemma level_upperStrip : level b ⊆ upperStrip := by
  rintro ⟨_, _⟩ rfl; exact ⟨c.pos, c.lt.le⟩

lemma upperChart_regularOn : RegularOn (level b) s.upperChart := by
  refine ⟨(compact_level b).isClosed, s.upperChart_inj.mono c.level_upperStrip, ?_⟩
  rintro ⟨_, _⟩ rfl; exact s.upperChart_loc _ ⟨c.pos, c.lt⟩

lemma edge_germ :
    s.radialChart =ᶠ[𝓝 (s.ray, b)] s.upperChart := by
  have h := c.germ b ⟨le_rfl, c.lt.le⟩
  rwa [nhdsWithin_eq_nhds.mpr (show belowTop ∈ 𝓝 (s.ray, b) from
    continuousAt_snd (Iic_mem_nhds c.lt))] at h

lemma matchesCharts : ∃ j, RegularOn (s.spine b) j ∧ s.MatchesCharts b j := by
  obtain ⟨j, p, h, k⟩ := s.start c.lt
  have m : AgreesNear ((lowerRegion ∪ s.radialSegment b) ∩ level b) j s.upperChart := by
    rintro ⟨_, _⟩ ⟨n, rfl⟩
    have u := n.resolve_left (fun g => c.lowerHeight_lt.not_ge g)
    refine (k _ u).trans ?_
    obtain ⟨rfl, -⟩ := u
    exact c.edge_germ
  obtain ⟨f, q, l, r⟩ := p.unite c.upperChart_regularOn m (by
    rintro z (hz|hz) w hw e
    · refine (c.safe w ?_ ⟨z, hz, ?_⟩).elim
      · exact ⟨ge_of_eq hw, (c.level_upperStrip hw).2⟩
      rw [← (h z hz).eq_of_nhds, e]
    exact c.cross z hz w hw ((k z hz).eq_of_nhds.symm.trans e))
  exact ⟨f, q, fun z hz => (l z (Or.inl hz)).trans (h z hz),
    fun z hz => (l z (Or.inr hz)).trans (k z hz), r⟩

lemma spine_conn : IsPreconnected (s.spine b) := by
  have l : IsPreconnected lowerRegion := by
    rw [lowerRegion, ← univ_prod]; exact isPreconnected_univ.prod isPreconnected_Iic
  have r : IsPreconnected (s.radialSegment b) :=
    isPreconnected_singleton.prod isPreconnected_Icc
  have w : IsPreconnected (level b) := by
    rw [level, ← univ_prod]; exact isPreconnected_univ.prod isPreconnected_singleton
  exact IsPreconnected.union' ⟨(s.ray, b), Or.inr ⟨rfl, c.lowerHeight_lt.le, le_rfl⟩, rfl⟩
    (IsPreconnected.union' ⟨(s.ray, lowerHeight), show lowerHeight ≤ lowerHeight from le_rfl, rfl, le_rfl, c.lowerHeight_lt.le⟩ l r) w

omit c in
lemma lowerChart_closed : IsClosed (s.lowerChart '' s.spine b) := by
  rw [spine, image_union, image_union]
  exact (s.outerBoundary_closed.union ((s.compact_radialSegment b).image
        s.lowerChart_cont).isClosed).union
    ((compact_level b).image s.lowerChart_cont).isClosed

lemma chartExtension :
    ∃ g : Topology.Schoenflies.PlaneDiffeomorph, s.MatchesCharts b (g ∘ s.lowerChart) := by
  obtain ⟨j, p, w⟩ := c.matchesCharts
  let f := j ∘ invFun s.lowerChart
  have read (x) : f (s.lowerChart x) = j x :=
    congrArg j (leftInverse_invFun s.lowerChart_inj x)
  have al : lowerRegion ⊆ s.spine b := fun _ h => Or.inl (Or.inl h)
  obtain ⟨g, h⟩ := diffeoExtension (f := f) (lowerChart_closed (s := s) (b := b))
    (mem_of_superset s.large (image_mono al))
    (c.spine_conn.image _ s.lowerChart_cont.continuousOn)
    (by
      rintro _ ⟨x, hx, rfl⟩
      have : Nonempty openCylinder.X := ⟨x⟩
      have q := (s.lowerChart_loc x).of_left (g := (invFun s.lowerChart : ℂ → CylinderPoint))
        (Eventually.of_forall (leftInverse_invFun s.lowerChart_inj))
      refine LocalDiffeoAt.comp (C := ComplexPlane) (g := j) ?_ q
      rw [leftInverse_invFun s.lowerChart_inj x]
      exact p.loc x hx)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      rw [read, read] at e
      exact congrArg _ (p.inj hx hy e))
    (by
      filter_upwards [s.large]
      rintro _ ⟨x, hx, rfl⟩
      exact (read x).trans (w.foot x hx).eq_of_nhds)
  have k : AgreesNear (s.spine b) (g ∘ s.lowerChart) j := by
    intro z hz
    filter_upwards [s.lowerChart_cont.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.mp h _ ⟨z, hz, rfl⟩)]
      with x e using e.trans (read x)
  exact ⟨g, fun z hz => (k z (al hz)).trans (w.foot z hz),
    fun z hz => (k z (Or.inl (Or.inr hz))).trans (w.ray z hz),
    fun z hz => (k z (Or.inr hz)).trans (w.edge z hz)⟩

end AdmissibleHeight
end BoundaryCharts

end

end OAI.Geometry.Manifold.Surface.AnnulusParametrization

namespace OAI.Geometry.Manifold.Surface.AnnulusParametrization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing
open Set Function Filter _root_.Topology
open Skein.FramedFamily PlanarIsotopy

abbrev layer (b : ℝ) : Set CylinderPoint := Prod.snd ⁻¹' Ioc b 1

structure ChartExtension (s : BoundaryCharts) where
  height : ℝ
  admissibleHeight : s.AdmissibleHeight height
  chart : CylinderPoint → ℂ
  agrees : s.MatchesCharts height chart
  loc (z) : Skein.FramedFamily.LocalDiffeoAt openCylinder ComplexPlane chart z
  inj : Injective chart

lemma exists_extension (s : BoundaryCharts) :
    Nonempty (AnnulusParametrization.ChartExtension s) := by
  obtain ⟨b, c⟩ := s.exists_admissibleHeight
  obtain ⟨g, w⟩ := c.chartExtension
  exact ⟨⟨b, c, _, w, fun z => (localDiffeoAt_diffeo (A := ComplexPlane)
          (B := ComplexPlane) g _).comp (s.lowerChart_loc z),
    g.injective.comp s.lowerChart_inj⟩⟩

namespace ChartExtension
variable {s : BoundaryCharts} (g : AnnulusParametrization.ChartExtension s)

lemma cont : Continuous g.chart :=
  continuous_iff_continuousAt.mpr fun z => (g.loc z).continuous

def image := g.chart '' strip g.height

def truncatedRegion := s.region \ s.upperChart '' layer g.height

def ends := s.lowerChart '' level (-1) ∪ s.upperChart '' level g.height

lemma image_closed : IsClosed g.image :=
  ((compact_strip (-1) g.height).image g.cont).isClosed

lemma truncatedRegion_closed : IsClosed g.truncatedRegion := s.short _ g.admissibleHeight.pos

lemma lower_mem_truncatedRegion (z) (h : z.2 ≤ lowerHeight) :
    s.lowerChart z ∈ g.truncatedRegion ↔ -1 ≤ z.2 := by
  rw [truncatedRegion, Set.mem_sdiff, s.mem_iff z h]
  refine and_iff_left ?_
  rintro ⟨x, hx, e⟩
  exact g.admissibleHeight.safe x ⟨hx.1.le, hx.2⟩ ⟨z, h, e.symm⟩

lemma layer_upperStrip : layer g.height ⊆ upperStrip :=
  fun _ hz => ⟨g.admissibleHeight.pos.trans hz.1, hz.2⟩

lemma upper_mem_truncatedRegion {z} (hz : z ∈ upperStrip) :
    s.upperChart z ∈ g.truncatedRegion ↔ z.2 ≤ g.height := by
  rw [truncatedRegion, Set.mem_sdiff, and_iff_right (s.upperChart_maps hz)]
  constructor
  · intro h; by_contra! u; exact h ⟨z, ⟨u, hz.2⟩, rfl⟩
  rintro h ⟨y, hy, e⟩
  obtain rfl := s.upperChart_inj (g.layer_upperStrip hy) hz e
  exact hy.1.not_ge h

lemma mem_image (z) : g.chart z ∈ g.image ↔ -1 ≤ z.2 ∧ z.2 ≤ g.height :=
  g.inj.mem_set_image

lemma agrees_near_ends (x) (e : x ∈ g.ends) :
    ∀ᶠ y in 𝓝 x, y ∈ g.image ↔ y ∈ g.truncatedRegion := by
  rcases e with ⟨⟨x,_⟩,rfl,rfl⟩|⟨⟨x,_⟩,rfl,rfl⟩
  · apply (s.lowerChart_loc _).lift
    filter_upwards [continuousAt_snd (Iic_mem_nhds (show -1 <
            lowerHeight by norm_num [lowerHeight]))]
      with z hz
    change CylinderPoint at z
    change z.2 ≤ lowerHeight at hz
    rw [g.lower_mem_truncatedRegion _ hz, ← (g.agrees.foot z hz).eq_of_nhds, g.mem_image]
    exact and_iff_left (hz.trans g.admissibleHeight.lowerHeight_lt.le)
  apply (s.upperChart_loc _ ⟨g.admissibleHeight.pos, g.admissibleHeight.lt⟩).lift
  filter_upwards [continuousAt_snd (Ioc_mem_nhds g.admissibleHeight.pos g.admissibleHeight.lt),
    g.agrees.edge (x, g.height) rfl] with z hz h
  rw [g.upper_mem_truncatedRegion hz, ← h, g.mem_image]
  exact and_iff_right (le_trans (by norm_num : (-1 : ℝ) ≤ 0) hz.1.le)

lemma image_interior (x) (e : x ∉ g.ends) (h : x ∈ g.image) : g.image ∈ 𝓝 x := by
  obtain ⟨z, ⟨lo, hi⟩, rfl⟩ := h
  have l : -1 < z.2 := lt_of_le_of_ne lo (fun eq =>
    e (Or.inl ⟨z, eq.symm, (g.agrees.foot z (show z.2 ≤ lowerHeight from
      by rw [← eq]; norm_num [lowerHeight])).eq_of_nhds.symm⟩))
  have r : z.2 < g.height := lt_of_le_of_ne hi (fun eq =>
    e (Or.inr ⟨z, eq, (g.agrees.edge z eq).eq_of_nhds.symm⟩))
  rw [← (g.loc z).map]
  exact image_mem_map (continuousAt_snd (Icc_mem_nhds l r))

lemma truncatedRegion_interior (x) (e : x ∉ g.ends) (h : x ∈ g.truncatedRegion) :
    g.truncatedRegion ∈ 𝓝 x := by
  have full := s.inside x h.1 (fun z => e (Or.inl z)) (by
    rintro ⟨⟨_, _⟩, rfl, rfl⟩
    exact h.2 ⟨_, ⟨g.admissibleHeight.lt, le_rfl⟩, rfl⟩)
  have cl : IsClosed (s.upperChart '' topStrip g.height) :=
    ((compact_strip g.height 1).image_of_continuousOn (s.upperChart_cont.mono (top_upperStrip g.admissibleHeight.pos))).isClosed
  have no : x ∉ s.upperChart '' topStrip g.height := by
    rintro ⟨z, ⟨lo, hi⟩, eq⟩
    rcases lo.eq_or_lt with p|p
    · exact e (Or.inr ⟨z, p.symm, eq⟩)
    exact h.2 ⟨z, ⟨p, hi⟩, eq⟩
  exact sdiff_mem full (mem_of_superset (cl.isOpen_compl.mem_nhds no)
    (compl_subset_compl.mpr (image_mono (fun _ hz => ⟨hz.1.le, hz.2⟩))))

lemma agree_loc (x) :
    ∀ᶠ y in 𝓝 x, (x ∈ g.image ↔ x ∈ g.truncatedRegion) ↔ (y ∈ g.image ↔ y ∈ g.truncatedRegion) := by
  by_cases e : x ∈ g.ends
  · filter_upwards [g.agrees_near_ends _ e] with _ h using iff_of_true
      (g.agrees_near_ends _ e).self_of_nhds h
  have at_set (T : Set ℂ) (c : IsClosed T) (i : x ∈ T → T ∈ 𝓝 x) :
      ∀ᶠ y in 𝓝 x, x ∈ T ↔ y ∈ T := by
    by_cases h : x ∈ T
    · filter_upwards [i h] with _ k using iff_of_true h k
    filter_upwards [c.isOpen_compl.mem_nhds h] with _ k using iff_of_false h k
  filter_upwards [at_set _ g.image_closed (g.image_interior x e),
    at_set _ g.truncatedRegion_closed (g.truncatedRegion_interior x e)] with _ h k using iff_congr h k

lemma image_eq_truncatedRegion : g.image = g.truncatedRegion := by
  have c : IsClopen {x | x ∈ g.image ↔ x ∈ g.truncatedRegion} :=
    { right := isOpen_iff_mem_nhds.mpr fun x h =>
        (g.agree_loc x).mono fun _ e => e.mp h
      left := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x h =>
        (g.agree_loc x).mono fun _ e => mt e.mpr h) }
  have u :=
    c.eq_univ ⟨_, (g.agrees_near_ends (s.lowerChart (1, -1)) (Or.inl ⟨_, rfl, rfl⟩)).self_of_nhds⟩
  exact Set.ext fun x => u.ge (mem_univ x)

end ChartExtension

end

end OAI.Geometry.Manifold.Surface.AnnulusParametrization

/-! ## Cylinder parametrization -/

namespace OAI.Geometry.Manifold.Surface.AnnulusParametrization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing
open Set Function Filter _root_.Topology
open Skein.FramedFamily PlanarIsotopy

namespace ChartExtension
variable {s : BoundaryCharts} (g : AnnulusParametrization.ChartExtension s)

def glueCharts (z : CylinderPoint) := if z.2 ≤ g.height then g.chart z else s.upperChart z

lemma lower_germ {z : CylinderPoint} (h : z.2 ≤ g.height) : g.glueCharts =ᶠ[𝓝 z] g.chart := by
  rcases h.eq_or_lt with e|l
  · filter_upwards [g.agrees.edge z e] with y f; rw [glueCharts, f, ite_self]
  filter_upwards [continuousAt_snd (Iic_mem_nhds l)]
    with y p using ite_eq_left (show y.2 ≤ g.height from p)

lemma upper_germ {z : CylinderPoint} (h : g.height < z.2) : g.glueCharts =ᶠ[𝓝 z] s.upperChart := by
  filter_upwards [continuousAt_snd (Ioi_mem_nhds h)]
    with y p using ite_eq_right (show g.height < y.2 from p).not_ge

lemma piece {z} (h : z ∈ closedStrip) :
    (z ∈ strip g.height ∧ g.glueCharts z = g.chart z ∧ g.glueCharts z ∈ g.truncatedRegion) ∨
    (z ∈ layer g.height ∧ g.glueCharts z = s.upperChart z ∧ g.glueCharts z ∉
        g.truncatedRegion) := by
  rcases le_or_gt z.2 g.height with l|r
  · left; rw [(g.lower_germ l).eq_of_nhds, ← g.image_eq_truncatedRegion, g.mem_image]
    exact ⟨⟨h.1, l⟩, rfl, h.1, l⟩
  right; rw [(g.upper_germ r).eq_of_nhds, g.upper_mem_truncatedRegion (g.layer_upperStrip ⟨r, h.2⟩)]
  exact ⟨⟨r, h.2⟩, rfl, r.not_ge⟩

lemma layer_closedStrip : layer g.height ⊆ closedStrip :=
  fun _ hz => ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (g.admissibleHeight.pos.trans hz.1).le, hz.2⟩

lemma parametrizes : Parametrizes s g.glueCharts where
  cont z hz := by
    rcases le_or_gt z.2 g.height with l|r
    · exact (g.cont.continuousAt.congr (g.lower_germ l).symm).continuousWithinAt
    have p := g.admissibleHeight.pos.trans r
    have e : 𝓝[closedStrip] z ≤ 𝓝[upperStrip] z := by
      apply nhdsWithin_le_of_mem
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (continuousAt_snd (Ioi_mem_nhds p))]
        with y h k using ⟨k, h.2⟩
    exact ((s.upperChart_cont z ⟨p, hz.2⟩).mono_of_mem_nhdsWithin
      (e self_mem_nhdsWithin)).congr_of_eventuallyEq_of_mem
        ((g.upper_germ r).filter_mono nhdsWithin_le_nhds) hz
  image := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases g.piece hx with h|h
      · exact h.2.2.1
      rw [h.2.1]
      exact s.upperChart_maps (g.layer_upperStrip h.1)
    intro x hx
    by_cases h : x ∈ s.upperChart '' layer g.height
    · obtain ⟨z, hz, rfl⟩ := h
      exact ⟨z, g.layer_closedStrip hz, (g.upper_germ hz.1).eq_of_nhds⟩
    obtain ⟨z, hz, rfl⟩ := g.image_eq_truncatedRegion.ge ⟨hx, h⟩
    exact ⟨z, ⟨hz.1, hz.2.trans g.admissibleHeight.lt.le⟩, (g.lower_germ hz.2).eq_of_nhds⟩
  inj := by
    intro z hz w hw e
    rcases g.piece hz with h|h <;> rcases g.piece hw with k|k
    · rw [h.2.1, k.2.1] at e; exact g.inj e
    · exact absurd (e ▸ h.2.2) k.2.2
    · exact absurd (e.symm ▸ k.2.2) h.2.2
    rw [h.2.1, k.2.1] at e
    exact s.upperChart_inj (g.layer_upperStrip h.1) (g.layer_upperStrip k.1) e
  loc z hz := by
    rcases le_or_gt z.2 g.height with l|r
    · exact (g.loc z).congr (g.lower_germ l).symm
    exact (s.upperChart_loc z ⟨g.admissibleHeight.pos.trans r, hz.2⟩).congr (g.upper_germ r).symm
  lowerRegion z hz := (g.lower_germ (hz.trans g.admissibleHeight.lowerHeight_lt.le)).trans (g.agrees.foot z hz)
  upper_germ _ := g.upper_germ g.admissibleHeight.lt
  radialSegment t ht := by
    rcases le_or_gt t g.height with l|r
    · exact ((g.lower_germ l).trans (g.agrees.ray (s.ray, t) ⟨rfl, ht.1, l⟩)).filter_mono
        nhdsWithin_le_nhds
    exact ((g.upper_germ r).filter_mono nhdsWithin_le_nhds).trans (g.admissibleHeight.germ t
        ⟨r.le, ht.2⟩).symm

end ChartExtension

theorem exists_parametrization (s : BoundaryCharts) : ∃ f, Parametrizes s f :=
  let ⟨g⟩ := exists_extension s
  ⟨_, g.parametrizes⟩

end

end OAI.Geometry.Manifold.Surface.AnnulusParametrization
