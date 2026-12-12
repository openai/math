import OAI.Geometry.Skein.Cylinder.InputRectangles
import OAI.Geometry.Skein.CylinderDecorations
import OAI.Geometry.Skein.TransverseSlice.Regularity

/-!
An ordered layout specifies the slots of a family of operations and the gaps between them.
-/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open _root_.CategoryTheory

variable {P : Topology.Prism}

abbrev tileCoords (q : Topology.AffinePlot.Piece P.s) : TestPlot P :=
  ⟨_, vec P.E, q.v, q.cell.compact, q.i ∘ (exists_retract q.cell.nonempty).choose⟩

lemma tileCoords_eq {q : Topology.AffinePlot.Piece P.s} {p : P} (hp : p.val ∈ q.v) :
    (tileCoords q).r p.val = p :=
  Subtype.ext ((exists_retract q.cell.nonempty).choose_spec.fix hp)

lemma plotFilter_cover {G : TestPlot P → Prop} (h : ∀ᶠ q in plotFilter P.s, G q) :
    ∃ a : Set (Topology.AffinePlot.Piece P.s), a.Finite ∧ (∀ q ∈ a, G (tileCoords q)) ∧
      ∀ p : P, ∃ q ∈ a, p.val ∈ q.v := by
  obtain ⟨a, ha, hg, hc⟩ := Topology.AffinePlot.cover_finite P.cell (plotFilter_iff.mp h)
  refine ⟨_, ha, fun q hq => hg q hq _ (plotFilter_std
        (exists_retract q.cell.nonempty).choose_spec), fun p => ?_⟩
  have hp : p.val ∈ ⋃ q ∈ a, q.v := by rw [hc]; exact p.prop
  obtain ⟨q, hq, h⟩ := mem_iUnion₂.mp hp
  exact ⟨q, hq, h⟩

lemma plotFilter_uniform {A : Type*} {l : Filter A} {G : P → A → Prop}
    (h : ∀ᶠ q in plotFilter P.s, ∀ᶠ x in l, ∀ p ∈ q.s, G (q.r p) x) :
    ∀ᶠ x in l, ∀ p, G p x := by
  obtain ⟨a, ha, hg, hc⟩ := plotFilter_cover h
  filter_upwards [(eventually_all_finite ha).mpr hg] with x hx p
  obtain ⟨q, hq, hp⟩ := hc p
  exact tileCoords_eq hp ▸ hx q hq _ hp

lemma plotFilter_near {X : Type} [TopologicalSpace X] {p : P} {x : X} {G : P × X → Prop}
    (h : ∀ᶠ q in plotFilter P.s, ∀ y ∈ q.s, q.r y = p →
      ∀ᶠ z in 𝓝[Prod.fst ⁻¹' q.s] (y, x), G (q.r z.1, z.2)) :
    ∀ᶠ z in 𝓝 (p, x), G z := by
  obtain ⟨a, ha, hg, hc⟩ := plotFilter_cover h
  suffices H : ∀ᶠ z in 𝓝 (p, x), ∀ q ∈ a, z.1.val ∈ q.v → G z by
    filter_upwards [H] with z hz
    obtain ⟨q, hq, hp⟩ := hc z.1
    exact hz q hq hp
  refine (eventually_all_finite ha).mpr fun q hq => ?_
  have cf : Continuous (fun z : P × X => z.1.val) :=
    continuous_subtype_val.comp continuous_fst

  by_cases hp : p.val ∈ q.v
  · filter_upwards [((cf.prodMk continuous_snd).tendsto (p, x)).eventually
      (eventually_nhdsWithin_iff.mp (hg q hq p.val hp (tileCoords_eq hp)))] with z hz hp
    have h : G ((tileCoords q).r z.1.val, z.2) := hz hp
    rwa [tileCoords_eq hp] at h
  · exact ((cf.tendsto (p, x)).eventually
      (q.cell.compact.isClosed.isOpen_compl.mem_nhds hp)).mono fun z hz hp => (hz hp).elim

lemma plotFilter_ct_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : P × X → Y}
    (h : ∀ᶠ q in plotFilter P.s,
      ContinuousOn (fun z => f (q.r z.1, z.2)) (Prod.fst ⁻¹' q.s)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, x⟩ S hS
  apply plotFilter_near
  exact h.mono fun q h y hy e => @h (y, x) hy S (by simpa only [e])

lemma plotFilter_ct {Y : Type} [TopologicalSpace Y] {f : P → Y}
    (h : ∀ᶠ q in plotFilter P.s, ContinuousOn (fun x => f (q.r x)) q.s) :
    Continuous f := by
  have hf : Continuous (f ∘ (Prod.fst : P × Unit → _)) :=
    plotFilter_ct_prod (h.mono fun _ k => k.comp continuous_fst.continuousOn (fun _ => id))
  exact hf.comp (continuous_id.prodMk (continuous_const (y := ())))

lemma plotFilter_control :
    ∀ᶠ q in plotFilter P.s, ContinuousOn q.r q.s :=
  plotFilter_iff.mpr (.of_forall fun _ _ t =>
    fun _ hx => tendsto_subtype_rng.mpr ((t.smooth _ hx).continuous hx))

lemma place_ct {n : ℕ} {A B : Manifold.Collars.OrientedManifold n}
    {f : P → Manifold.Collars.OrientedEmbedding A B} (h : PlacementPiecewiseSmooth f) :
    Continuous (fun z : P × A.X => (f z.1).f z.2) :=
  plotFilter_ct_prod (h.mono fun _ hw => fun z hz => (hw z hz).continuous hz)

lemma place_embedding {n : ℕ} {A B : Manifold.Collars.OrientedManifold n}
    {f : P → Manifold.Collars.OrientedEmbedding A B} (h : PlacementPiecewiseSmooth f) :
    IsOpenEmbedding (fun z : P × A.X => (z.1, (f z.1).f z.2)) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_fst.prodMk (place_ct h)) ?_ ?_
  · rintro ⟨p, x⟩ ⟨q, y⟩ he
    obtain rfl : p = q := congrArg Prod.fst he
    exact Prod.ext rfl ((f p).inj (congrArg Prod.snd he))
  intro U hopen
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨p, x⟩, hu, rfl⟩
  apply plotFilter_near
  filter_upwards [h, plotFilter_control] with q hw hc y hy e
  subst p
  apply (hw.fiber (z := (y, x)) hy).lift

  have ct : ContinuousOn (fun z : q.P.X × A.X => (q.r z.1, z.2)) (Prod.fst ⁻¹' q.s) :=
    (hc.comp continuous_fst.continuousOn (fun _ => id)).prodMk continuous_snd.continuousOn
  exact ((ct (y, x) hy).tendsto.eventually (hopen.mem_nhds hu)).mono fun z hz => ⟨_, hz, rfl⟩

open LittleDisks

lemma height_radius (x : CouponArray.Height P) :
    Continuous (fun p => (x.get p).r) :=
  plotFilter_ct ((height_plotFilter x).mono fun _ h => fun _ hp => (h _ hp).r.continuous hp)

lemma height_center (x : CouponArray.Height P) :
    Continuous (fun p => (x.get p).c) :=
  plotFilter_ct ((height_plotFilter x).mono fun _ h => fun _ hp => (h _ hp).c.continuous hp)

variable {D : Type} {X : D → Manifold.Collars.OrientedManifold 2}
  {Y : Manifold.Collars.OrientedManifold 2} {Q : Topology.Prism}
  {p : P} {t : ℝ}

abbrev SlotTile (P : Topology.Prism) {D : Type} (X : D → Manifold.Collars.OrientedManifold 2)
    (Y : Manifold.Collars.OrientedManifold 2) :=
  InputRect P X Y

namespace SlotTile

variable (r s : SlotTile P X Y)

def interval (p : P) : LittleDisk ℝ := r.box.height.get p

def lo (p : P) := (r.interval p).lo

def hi (p : P) := (r.interval p).hi

abbrev body (p : P) := Icc (r.lo p) (r.hi p)

abbrev core (p : P) := Ioo (r.lo p) (r.hi p)

def place (p : P) := r.box.placementPrism.atPt p

def image (p : P) := range (r.place p).f

def Before (r s : SlotTile P X Y) := ∀ p, r.hi p ≤ s.lo p

def Inside (r s : SlotTile P X Y) :=
  ∀ p, r.body p ⊆ s.body p ∧ r.image p ⊆ s.image p

lemma left (p : P) : -1 ≤ r.lo p := (r.interval p).neg_one_le_lo

lemma right (p : P) : r.hi p ≤ 1 := (r.interval p).hi_le_one

lemma lt (p : P) : r.lo p < r.hi p := (r.interval p).lo_lt_hi

lemma lo_body (p : P) : r.lo p ∈ r.body p := ⟨le_rfl, (r.lt p).le⟩

lemma hi_body (p : P) : r.hi p ∈ r.body p := ⟨(r.lt p).le, le_rfl⟩

lemma ne_core (p : P) : (r.core p).Nonempty := exists_between (r.lt p)

lemma not_before : ¬ Before r r := fun h => (r.lt P.point).not_ge (h P.point)

lemma ct_lo : Continuous r.lo := by
  unfold lo; simp_rw [Homothety.lo_eq]
  exact (height_center _).sub (height_radius _)

lemma ct_hi : Continuous r.hi := by
  unfold hi; simp_rw [Homothety.hi_eq]
  exact (height_center _).add (height_radius _)

lemma core_open : IsOpen {z : P × ℝ | z.2 ∈ r.core z.1} :=
  (isOpen_lt (r.ct_lo.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd (r.ct_hi.comp continuous_fst))

lemma image_open : IsOpen {z : P × Y.X | z.2 ∈ r.image z.1} := by
  refine Eq.mp (congrArg IsOpen ?_)
    (place_embedding r.box.placementPrism.piecewiseSmooth).isOpen_range
  ext ⟨p, y⟩
  constructor
  · rintro ⟨⟨p, x⟩, h⟩
    cases h
    exact ⟨x, rfl⟩
  · rintro ⟨x, h⟩
    exact ⟨(p, x), Prod.ext rfl h⟩

lemma Inside.refl : Inside r r := fun _ => ⟨Subset.rfl, Subset.rfl⟩

variable {r s} {q : SlotTile P X Y}

lemma Inside.trans (h : Inside r s) (j : Inside s q) : Inside r q :=
  fun p => ⟨(h p).1.trans (j p).1, (h p).2.trans (j p).2⟩

lemma Inside.pull (h : Inside r s) (f : Q ⟶ P) :
    Inside (r.pull f) (s.pull f) := fun p => h (f p)

end SlotTile

structure Layout (P : Topology.Prism) {D : Type} (X : D → Manifold.Collars.OrientedManifold 2)
    (Y : Manifold.Collars.OrientedManifold 2) where
  rows : List (SlotTile P X Y)
  sorted : rows.Pairwise SlotTile.Before
  pins : Finset ℝ
  hi_pin : ∀ t ∈ pins, ∃ r ∈ rows, ∀ p, r.hi p = t
  lo_pin : ∀ t ∈ pins, ∃ r ∈ rows, ∀ p, r.lo p = t

namespace Layout

variable {r s : SlotTile P X Y}

def basic (l : List (SlotTile P X Y)) (h : l.Pairwise SlotTile.Before) : Layout P X Y :=
  ⟨l, h,∅, by simp, by simp⟩

lemma ext {a b : Layout P X Y} (h : a.rows = b.rows) (i : a.pins = b.pins) : a = b := by
  cases a; cases b; congr

variable (a : Layout P X Y)

def pull (f : Q ⟶ P) : Layout Q X Y where
  rows := a.rows.map (InputRect.pull f)
  sorted := List.pairwise_map.mpr (a.sorted.imp fun h p => h (f p))
  pins := a.pins
  hi_pin t ht :=
    let ⟨_, hr, h⟩ := a.hi_pin t ht
    ⟨_, List.mem_map.mpr ⟨_, hr, rfl⟩, fun p => h (f p)⟩
  lo_pin t ht :=
    let ⟨_, hr, h⟩ := a.lo_pin t ht
    ⟨_, List.mem_map.mpr ⟨_, hr, rfl⟩, fun p => h (f p)⟩

lemma pull_id : a.pull (𝟙 P) = a := ext (List.map_id ..) rfl

lemma pull_comp {R : Topology.Prism} (f : Q ⟶ P) (g : R ⟶ Q) :
    (a.pull f).pull g = a.pull (g ≫ f) :=
  ext (List.map_map ..) rfl

instance : Preorder (Layout P X Y) where
  le a b := ∀ r ∈ a.rows, ∃ s ∈ b.rows, r.Inside s
  le_refl _ r hr := ⟨r, hr, .refl r⟩
  le_trans _ _ _ h j r hr :=
    let ⟨_, hs, hs'⟩ := h r hr
    let ⟨_, ht, ht'⟩ := j _ hs
    ⟨_, ht, hs'.trans ht'⟩

lemma pull_mono (f : Q ⟶ P) : Monotone (fun a : Layout P X Y => a.pull f) := by
  intro a b h r hr₀
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr₀
  obtain ⟨s, hs, j⟩ := h r hr
  exact ⟨_, List.mem_map.mpr ⟨_, hs, rfl⟩, j.pull f⟩

lemma strictlyOrdered (hr : r ∈ a.rows) (hs : s ∈ a.rows) (ne : r ≠ s) :
    r.Before s ∨ s.Before r := by
  let rel (r s : SlotTile P X Y) := r.Before s ∨ s.Before r
  have : a.rows.Pairwise rel := a.sorted.imp Or.inl
  let hs' : Std.Symm rel := ⟨fun _ _ => Or.symm⟩
  exact this.forall hr hs ne

lemma disjoint (hr : r ∈ a.rows) (hs : s ∈ a.rows)
    (tr : t ∈ r.body p) (ts : t ∈ s.core p) : r = s := by
  by_contra ne
  rcases a.strictlyOrdered hr hs ne with h|h
  · exact ts.1.not_ge (tr.2.trans (h p))
  · exact ts.2.not_ge ((h p).trans tr.1)

lemma unique (hr : r ∈ a.rows) (hs : s ∈ a.rows)
    (tr : t ∈ r.core p) (ts : t ∈ s.core p) : r = s :=
  a.disjoint hr hs (Ioo_subset_Icc_self tr) ts

def Gap (p : P) (t : ℝ) := ∀ r ∈ a.rows, t ∉ r.core p

lemma gap_pull (f : Q ⟶ P) (p : Q) : (a.pull f).Gap p t ↔ a.Gap (f p) t := by
  constructor
  · intro h r hr
    exact h _ (List.mem_map.mpr ⟨_, hr, rfl⟩)
  · intro h r hr₀
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr₀
    exact h r hr

lemma slotTile (h : ¬ a.Gap p t) : ∃ r ∈ a.rows, t ∈ r.core p := by
  unfold Gap at h; push Not at h; exact h

lemma gap_lo (hr : r ∈ a.rows) (p : P) : a.Gap p (r.lo p) := by
  intro s hs t
  obtain rfl := a.disjoint hr hs (r.lo_body p) t
  exact lt_irrefl _ t.1

lemma gap_hi (hr : r ∈ a.rows) (p : P) : a.Gap p (r.hi p) := by
  intro s hs t
  obtain rfl := a.disjoint hr hs (r.hi_body p) t
  exact lt_irrefl _ t.2

lemma gap_pin (h : t ∈ a.pins) (p : P) : a.Gap p t :=
  let ⟨_, hr, j⟩ := a.hi_pin _ h
  j p ▸ a.gap_hi hr p

lemma pin_middle (h : t ∈ a.pins) : t ∈ Ioo (-1 : ℝ) 1 :=
  let ⟨r, _, hr⟩ := a.hi_pin _ h
  let ⟨s, _, hs⟩ := a.lo_pin _ h
  ⟨hr P.point ▸ (r.left _).trans_lt (r.lt _), hs P.point ▸ (s.lt _).trans_le (s.right _)⟩

lemma closed_gap : IsClosed {z : P × ℝ | a.Gap z.1 z.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨r, hr, h⟩ := a.slotTile hz
  exact mem_of_superset (r.core_open.mem_nhds h) fun _ h' g => g r hr h'

lemma persist (h : a.Gap p t) {U : Set ℝ} (hu : U ∈ 𝓝 t) :
    ∀ᶠ q in 𝓝 p, ∃ t ∈ U, a.Gap q t := by
  by_cases hb : ∃ r ∈ a.rows, t ∈ r.body p
  · obtain ⟨r, hr, ht⟩ := hb
    rcases eq_or_lt_of_le ht.1 with rfl|lt
    · filter_upwards [(r.ct_lo.tendsto p).eventually hu] with q hq
      exact ⟨_, hq, a.gap_lo hr q⟩

    rcases eq_or_lt_of_le ht.2 with rfl|gt
    · filter_upwards [(r.ct_hi.tendsto p).eventually hu] with q hq
      exact ⟨_, hq, a.gap_hi hr q⟩
    exact (h r hr ⟨lt, gt⟩).elim
  · suffices ht : ∀ᶠ q in 𝓝 p, a.Gap q t from
      ht.mono fun _ h => ⟨_, mem_of_mem_nhds hu, h⟩
    refine (eventually_all_finite a.rows.finite_toSet).mpr fun r hr => ?_
    have cl : IsClosed {q | t ∈ r.body q} :=
      (isClosed_le r.ct_lo continuous_const).inter (isClosed_le continuous_const r.ct_hi)
    exact mem_of_superset (cl.isOpen_compl.mem_nhds (show t ∉ r.body p from
      fun h => hb ⟨r, hr, h⟩)) (fun _ hf ht => hf ⟨ht.1.le, ht.2.le⟩)

end Layout

end

end OAI.Geometry.Skein.DiskDensity

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open _root_.CategoryTheory TransverseSlice

variable {ι : Type} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : Topology.Prism}
  {D : Type} {X : D → Manifold.Collars.OrientedManifold 2}
  {e : P → Cylinder.Boundary h Y} {p : P} {t : ℝ} {K U : Set ℝ}

/-! Straight & transverse levels. -/

abbrev Frame (Y : Manifold.Collars.OrientedManifold 2) := TangleCategory.Frame (infiniteCylinder Y)

abbrev sliceW (w : DiskDensity.Frame Y) (t : ℝ) := sliceBack Y.toOpenManifold w t

def Transverse (w : DiskDensity.Frame Y) (t : ℝ) :=
  ∀ y, TransverseSlice.Regular Y.toOpenManifold w (y, t)

def SameOn (w v : DiskDensity.Frame Y) (K : Set ℝ) :=
  ∀ t ∈ K, ∀ y, w (y, t) = v (y, t)

variable {w v : DiskDensity.Frame Y}

lemma Transverse.congr (h : Transverse w t) (he : ∀ y, w (y, t) = v (y, t)) :
    Transverse v t :=
  fun y => (h y).congr (he y)

lemma slice_eq (he : ∀ y, w (y, t) = v (y, t)) :
    sliceW w t = sliceW v t :=
  funext fun y => pullFrame_mono (he y)

lemma slice_through {d : TangleCategory.Frame Y.toOpenManifold}
    (he : ∀ y, w (y, t) = productFrame Y.toOpenManifold d (y, t)) :
    sliceW w t = d :=
  (slice_eq he).trans (sliceBack_productFrame d t)

/-- Pulled back from a single horizontal frame on this entire set of heights. -/
def Straight (w : DiskDensity.Frame Y) (K : Set ℝ) :=
  ∃ d : TangleCategory.Frame Y.toOpenManifold, SameOn w (productFrame Y.toOpenManifold d) K

namespace Straight

lemma mono (h : DiskDensity.Straight w K) (i : U ⊆ K) : DiskDensity.Straight w U :=
  let ⟨_, e⟩ := h
  ⟨_, fun _ ht => e _ (i ht)⟩

lemma congr (h : DiskDensity.Straight w K) (he : SameOn w v K) : DiskDensity.Straight v K :=
  let ⟨_, e⟩ := h
  ⟨_, fun _ ht y => (he _ ht y).symm.trans (e _ ht y)⟩

lemma transverse (h : DiskDensity.Straight w K) (ht : t ∈ K)
    (nice : ∀ y, RegularFrameAt (infiniteCylinder Y) w (y, t)) :
    Transverse w t :=
  let ⟨_, e⟩ := h
  fun y => Regular.eq_productFrame (nice y) (e _ ht y)

lemma matches_height (h : DiskDensity.Straight w K) (ht : t ∈ K) :
    SameOn w (productFrame Y.toOpenManifold (sliceW w t)) K := by
  obtain ⟨d, e⟩ := h
  rwa [slice_through (e _ ht)]

lemma eq (h : DiskDensity.Straight w K) {r : ℝ} (ht : t ∈ K) (hr : r ∈ K) :
    sliceW w t = sliceW w r :=
  slice_through (h.matches_height hr t ht)

lemma fixed (h : DiskDensity.Straight w K) {g : Y.X × ℝ → Y.X × ℝ} {z : Y.X × ℝ}
    (hg : SmoothAt (infiniteCylinder Y) (infiniteCylinder Y) g z) (base : ∀ x, (g x).1 = x.1)
    (hz : z.2 ∈ K) (near : (g z).2 ∈ K) :
    w z = pullFrame (infiniteCylinder Y) (B := infiniteCylinder Y) g w z :=
  let ⟨d, e⟩ := h
  (e _ hz z.1).trans (((pullFrame_mono (e _ near (g z).1)).trans
    (productFrame_back hg (.of_forall base) d)).symm)

end Straight

lemma flat_small {a : ∀ p, ExtendedDecoration (e p)} (h : ExtendedDecorationPiecewiseSmooth a) :
    ∀ᶠ y in cocompact Y.X, ∀ p t, (a p).field (y, t) = 0 :=
  plotFilter_uniform ((extendedDecoration_plotFilter.mp h).mono fun _ hw => hw.small)

lemma flat_collars {a : ∀ p, ExtendedDecoration (e p)} (h : ExtendedDecorationPiecewiseSmooth a) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ p, ConstantEnds (e p) (a p).field d := by
  apply plotFilter_uniform
  filter_upwards [extendedDecoration_plotFilter.mp h] with q hw
  obtain ⟨_, _, ht, hs⟩ := hw.constantEnds
  filter_upwards [Ioo_mem_nhdsLT ht] with d hd p hp
  exact (hs p hp).mono hd.1.le

lemma flat_stops {a : ∀ p, ExtendedDecoration (e p)} (h : ExtendedDecorationPiecewiseSmooth a) :
    ∃ d, 0 < d ∧ d < 1 ∧ ∀ p, ConstantEnds (e p) (a p).field d :=
  ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).and (flat_collars h)).exists.imp
    fun _ hd => ⟨hd.1.1, hd.1.2, hd.2⟩

lemma flat_support {a : ∀ p, ExtendedDecoration (e p)} (h : ExtendedDecorationPiecewiseSmooth a) :
    IsClosed {z : P × (Y.X × ℝ) | z.2 ∈ TangleCategory.support (a z.1).field.frame} := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  rintro ⟨p, x⟩ hx
  apply plotFilter_near
  filter_upwards [extendedDecoration_plotFilter.mp h] with q hw v hv e
  subst p
  exact (hw.phaseCondition (v, x) hv).regularFrame.off hv hx

structure Slots (h : PhaseMode) (ι : Type) where
  chamber : ι → Manifold.Collars.CollaredPiece 2
  sig (i : ι) : Background h (chamber i)
  label (i : ι) : DecoratedTangle (sig i)

abbrev Slots.space (s : Slots h ι) (i : ι) := (s.chamber i).inside.X

def Slots.restrict (s : Slots h ι) {κ : Type} (f : κ → ι) : Slots h κ :=
  ⟨s.chamber ∘ f, fun i => s.sig (f i), fun i => s.label (f i)⟩

structure PlacementFamily (s : Slots h ι) (P : Topology.Prism)
    {Y : Manifold.Collars.OrientedManifold 2} (e : P → Cylinder.Boundary h Y) where
  op (p : P) : Insertion s.sig (e p).signature
  plotwiseRegular : InsertionPlot op

variable {s : Slots h ι}

namespace PlacementFamily

lemma ext {f g : DiskDensity.PlacementFamily s P e} (h : ∀ p, f.op p = g.op p) : f = g := by
  cases f; cases g; congr; exact funext h

variable (f : DiskDensity.PlacementFamily s P e)

def pull (r : Q ⟶ P) : DiskDensity.PlacementFamily s Q (fun p => e (r p)) :=
  ⟨fun p => f.op (r p), f.plotwiseRegular.reindex (Topology.Prism.piecewiseLinear r)⟩

def flat (p : P) : ExtendedDecoration (e p) := ((f.op p).insert s.label).flat

def frame (p : P) : DiskDensity.Frame Y := (f.flat p).field.frame

def placement (p : P) (i : ι) : s.space i → Y.X × ℝ :=
  bandIncl ∘ ((f.op p).placements i).f

/-- Union of slot images. -/
def slotRegion (p : P) : Set (Y.X × ℝ) := {z | ∃ i x, f.placement p i x = z}

def contents (p : P) : Set (Y.X × ℝ) := TangleCategory.support (f.frame p) ∪ f.slotRegion p

lemma placement_in (p : P) (i x) : f.placement p i x ∈ f.slotRegion p := ⟨i, x, rfl⟩

lemma placement_height (p : P) (i x) : (f.placement p i x).2 ∈ Ioo (-1 : ℝ) 1 :=
  (((f.op p).placements i).f x).2.property

lemma op_placePlotwiseRegular (i : ι) : PlacementPiecewiseSmooth (fun p => (f.op p).placements i) :=
  (op_plotFilter.mp f.plotwiseRegular).mono fun _ hw => hw.smooth i

lemma ct_placement (i : ι) :
    Continuous (fun z : P × s.space i => f.placement z.1 i z.2) :=
  (continuous_iff_continuousAt.mpr (fun z => (bandIncl_here z).continuous)).comp
    (place_ct (f.op_placePlotwiseRegular i))

lemma realize (p : P) : (f.flat p).act = (f.op p).insert s.label :=
  DecoratedTangle.flat_decoratedTangle _

lemma regularAt (p : P) (x) : RegularFrameAt (infiniteCylinder Y) (f.frame p) x :=
  ((f.flat p).phaseCondition x).regularFrame

variable [Finite ι]

lemma flatPlotwiseRegular : ExtendedDecorationPiecewiseSmooth f.flat :=
  (f.plotwiseRegular.insert_plot (fun _ => s.label) (fun _ => .const _)).flat

lemma collars :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ p,
      DiskDensity.Straight (f.frame p) (Iic (-d)) ∧ DiskDensity.Straight (f.frame p) (Ici d) :=
  let ⟨d, hd, h₁, c⟩ := flat_stops f.flatPlotwiseRegular
  ⟨d, hd, h₁, fun p =>
    ⟨⟨(e p).src.field.frame, fun _ ht y => congrArg Fiber.frame ((c p).west (y, _) ht)⟩,
     ⟨(e p).tgt.field.frame, fun _ ht y => congrArg Fiber.frame ((c p).east (y, _) ht)⟩⟩⟩

lemma small :
    ∃ K : Set Y.X, IsCompact K ∧ ∀ p x, x ∈ TangleCategory.support (f.frame p) → x.1 ∈ K := by
  obtain ⟨_, hk, j⟩ := mem_cocompact.mp (flat_small f.flatPlotwiseRegular)
  exact ⟨_, hk, fun p x hx => not_not.mp fun hn => hx (congrArg Fiber.frame (j hn p x.2))⟩

lemma for_support {G : P × ℝ → Y.X → Prop} {z : P × ℝ}
    (h : ∀ y, (y, z.2) ∈ TangleCategory.support (f.frame z.1) → ∀ᶠ v in 𝓝 (z, y), G v.1 v.2) :
    ∀ᶠ z in 𝓝 z, ∀ y, (y, z.2) ∈ TangleCategory.support (f.frame z.1) → G z y := by
  obtain ⟨K, hk, hk'⟩ := f.small
  suffices g : ∀ᶠ z in 𝓝 z, ∀ y ∈ K, (y, z.2) ∈ TangleCategory.support (f.frame z.1) → G z y from

    g.mono fun _ h y hy => h y (hk' _ _ hy) hy
  refine hk.eventually_forall_of_forall_eventually fun y _ => ?_
  by_cases hy : (y, z.2) ∈ TangleCategory.support (f.frame z.1)
  · exact (h y hy).mono fun _ h _ => h
  filter_upwards [((continuous_fst.fst.prodMk
    (continuous_snd.prodMk continuous_fst.snd)).tendsto (z, y)).eventually
      ((flat_support f.flatPlotwiseRegular).isOpen_compl.mem_nhds hy)] with v h hy using (h hy).elim

lemma transverse_near {z : P × ℝ} (h : Transverse (f.frame z.1) z.2) :
    ∀ᶠ z in 𝓝 z, Transverse (f.frame z.1) z.2 := by
  have g : ∀ᶠ z in 𝓝 z, ∀ y, (y, z.2) ∈ TangleCategory.support (f.frame z.1) →
      TransverseSlice.Regular Y.toOpenManifold (f.frame z.1) (y, z.2) := by
    refine f.for_support fun y _ => ?_
    have reg :
        ∀ᶠ v in 𝓝 (z.1, y, z.2), TransverseSlice.Regular Y.toOpenManifold (f.frame v.1) v.2 := by
      apply plotFilter_near
      filter_upwards [extendedDecoration_plotFilter.mp f.flatPlotwiseRegular] with q hw x hx e
      have t := h y
      rw [← e] at t
      exact t.near (hw.phaseCondition (x, _) hx).regularFrame hx
    exact ((continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)).tendsto
        (z, y)).eventually reg
  exact g.mono fun _ h y hy => h y hy hy

end PlacementFamily

def SliceFinite (w : DiskDensity.Frame Y) := ∀ z, LocallyFiniteSlice Y.toOpenManifold w z

variable {f g : DiskDensity.PlacementFamily s P e}

lemma SliceFinite.level [Finite ι] (h : SliceFinite (f.frame p)) (t : ℝ) :
    {y | (y,t) ∈ TangleCategory.support (f.frame p)}.Finite :=
  let ⟨_, hk, hk'⟩ := f.small
  (finite_supp hk t (fun _ _ => h _)).subset fun _ hy => ⟨hk' _ _ hy, hy⟩

lemma PlacementFamily.small_critical [Finite ι] (f : DiskDensity.PlacementFamily s P e) :
    ∃ K : Set (Y.X × ℝ), IsCompact K ∧ K ⊆ Prod.snd ⁻¹' Ioo (-1 : ℝ) 1 ∧
      ∀ p x, x ∉ K → TransverseSlice.Regular Y.toOpenManifold (f.frame p) x := by
  obtain ⟨_, hk, hk'⟩ := f.small
  obtain ⟨d, _, hd, c⟩ := f.collars
  refine ⟨_, hk.prod (isCompact_Icc (a := -d) (b := d)),
    fun _ hx => ⟨(neg_lt_neg hd).trans_le hx.2.1, hx.2.2.trans_lt hd⟩, fun p x hx => ?_⟩
  rcases le_total x.2 (-d) with ht|l
  · exact (c p).1.transverse ht (fun _ => f.regularAt ..) _
  rcases le_total d x.2 with ht|r
  · exact (c p).2.transverse ht (fun _ => f.regularAt ..) _
  exact Regular.off (fun hw => hx ⟨hk' _ _ hw, l, r⟩)

lemma SliceFinite.critical [Finite ι] (h : SliceFinite (f.frame p)) :
    {t | ¬Transverse (f.frame p) t}.Finite := by
  obtain ⟨_, hk, _, hk'⟩ := f.small_critical
  refine ((finite_critical hk (fun _ _ => h _)).image Prod.snd).subset ?_
  intro t ht
  obtain ⟨y, hy⟩ := not_forall.mp ht
  exact ⟨(y, t), ⟨not_not.mp fun m => hy (hk' p _ m), hy⟩, rfl⟩

abbrev widths := 𝓝[>] (0 : ℝ)

abbrev strip (t ε : ℝ) := Metric.ball t ε

lemma widths_small {d : ℝ} (hd : 0 < d) : ∀ᶠ ε in widths, ε < d :=
  mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)

lemma widths_pos : ∀ᶠ ε in widths, 0 < ε := self_mem_nhdsWithin

lemma widths_exists {G : ℝ → Prop} (h : ∀ᶠ ε in widths, G ε) :
    ∃ ε : ℝ, 0 < ε ∧ G ε := (widths_pos.and h).exists

lemma strip_self {ε : ℝ} (hε : 0 < ε) : t ∈ strip t ε := Metric.mem_ball_self hε

lemma strip_mono {ε δ : ℝ} (h : ε ≤ δ) : strip t ε ⊆ strip t δ :=
  Metric.ball_subset_ball h

lemma strip_add {ε δ d u v : ℝ} (h : ε + δ ≤ d)
    (hu : u ∈ strip t δ) (hv : v ∈ strip u ε) :
    v ∈ strip t d :=
  (dist_triangle v u t).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hv) (Metric.mem_ball.mp hu)).trans_le h)

def AvoidsSlots (f : DiskDensity.PlacementFamily s P e) (p : P) (K : Set ℝ) :=
  ∀ z ∈ f.slotRegion p, z.2 ∉ K

lemma AvoidsSlots.mono (h : AvoidsSlots f p K) (i : U ⊆ K) : AvoidsSlots f p U :=
  fun z hz ht => h z hz (i ht)

def Packs (a : Layout P X Y) (f : DiskDensity.PlacementFamily s P e) :=
  ∀ r ∈ a.rows, ∀ p z, z.2 ∈ r.body p → z ∈ f.contents p → z.1 ∈ r.image p

/-- Holds relative to allowed seams J. -/
structure CompatibleExcept (a : Layout P X Y) (f : DiskDensity.PlacementFamily s P e) (J : Set ℝ) :
    Prop where
  packs : Packs a f
  avoids : ∀ p z, z ∈ f.slotRegion p → ¬ a.Gap p z.2
  transverse : ∀ p t, a.Gap p t → Transverse (f.frame p) t
  straight : ∀ᶠ ε in widths, ∀ p t, a.Gap p t → t ∉ J → DiskDensity.Straight (f.frame p) (strip t ε)

abbrev StrictlyCompatible (a : Layout P X Y) (f : DiskDensity.PlacementFamily s P e) :=
  CompatibleExcept a f ∅

abbrev CompatibleAwayFromSeams (a : Layout P X Y) (f : DiskDensity.PlacementFamily s P e) :=
  CompatibleExcept a f a.pins

def UniformSeparation (a : Layout P X Y) (f : DiskDensity.PlacementFamily s P e) :=
  ∀ᶠ ε in widths, ∀ p t, a.Gap p t → AvoidsSlots f p (strip t ε)

variable {a : Layout P X Y} {J : Set ℝ}

lemma UniformSeparation.avoids (h : UniformSeparation a f) (p z) (hz : z ∈ f.slotRegion p) :
    ¬ a.Gap p z.2 :=
  let ⟨_, hε, k⟩ := widths_exists h
  fun gap => k _ _ gap z hz (strip_self hε)

lemma CompatibleExcept.weaken (h : StrictlyCompatible a f) : CompatibleExcept a f J where
  packs := h.packs
  avoids := h.avoids
  transverse := h.transverse
  straight := h.straight.mono fun _ k p t gap _ => k p t gap (notMem_empty _)

lemma strictlyCompatible_of (pack : Packs a f)
    (avoid : ∀ p z, z ∈ f.slotRegion p → ¬ a.Gap p z.2)
    (st : ∀ᶠ ε in widths, ∀ p t, a.Gap p t → DiskDensity.Straight (f.frame p) (strip t ε)) :
    StrictlyCompatible a f where
  packs := pack
  avoids := avoid
  transverse _ _ gap :=
    let ⟨_, hε, k⟩ := widths_exists st
    (k _ _ gap).transverse (strip_self hε) (fun _ => f.regularAt ..)
  straight := st.mono fun _ k _ _ gap _ => k _ _ gap

lemma CompatibleExcept.pull (h : CompatibleExcept a f J) (r : Q ⟶ P) :
    CompatibleExcept (a.pull r) (f.pull r) J where
  packs := by
    intro r' hr'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'
    exact fun p => h.packs t ht (r p)
  avoids p z hz gap := h.avoids (r p) z hz ((a.gap_pull r p).mp gap)
  transverse p t gap := h.transverse _ _ ((a.gap_pull r p).mp gap)
  straight := h.straight.mono fun _ k p _ gap => k _ _ ((a.gap_pull r p).mp gap)

lemma UniformSeparation.pull (h : UniformSeparation a f) (r : Q ⟶ P) :
    UniformSeparation (a.pull r) (f.pull r) :=
  h.mono fun _ k p _ gap => k _ _ ((a.gap_pull r p).mp gap)

end

end OAI.Geometry.Skein.DiskDensity
