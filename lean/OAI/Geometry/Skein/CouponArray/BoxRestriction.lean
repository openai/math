import OAI.Geometry.Skein.CouponArray.DiskDecomposition

/-!
Collar control lets a framed diagram be cut out and restricted to a smaller box.
-/

/-! Endpoint slices and extension from the central slab. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

/-- Restrict a thread at a height. -/
def sliceFrame (t : WireFrame) (z : ℝ) : DiskFrame :=
  pullFrame smoothPlane (B := smoothBox) (fun y => (y, z)) t

lemma sliceFrame_value (t : WireFrame) (z : ℝ) (y v : Diagram.Plane) :
    sliceFrame t z y v = t (y, z) (v, 0) := by
  change t (y, z) (derivAt smoothPlane smoothBox (fun a => (a, z)) y v) = _
  erw [(smoothAt_id (A := smoothPlane)).d_pair (smoothAt_const (B := R) z), d_id, d_const]
  rfl

lemma straight_value (m : DiskFrame) (x v : BoxCoordinates) :
    straight m x v = m x.1 v.1 := by
  change m x.1 (derivAt smoothBox smoothPlane Prod.fst x v) = _
  erw [d_fst]; rfl

lemma sliceFrame_straight {t : WireFrame} {m : DiskFrame} {y z}
    (h : t (y, z) = straight m (y, z)) :
    sliceFrame t z y = m y := by
  apply ContinuousLinearMap.ext
  intro v; rw [sliceFrame_value, h, straight_value]

section
variable {S : Type} [TopologicalSpace S] {p : S} {t : S → WireFrame} {x : BoxCoordinates}

lemma LocallyVertical.regularHeight (h : LocallyVertical t p x) (v : BoxCoordinates) :
    t p x v = sliceFrame (t p) x.2 x.1 v.1 := by
  obtain ⟨m, eq⟩ := h
  have e := eq.self_of_nhds
  rw [sliceFrame_straight (y := x.1) e, e, straight_value]

lemma straight_flat (m : DiskFrame) (y : Diagram.Plane) (z z' : ℝ) :
    straight m (y, z) = straight m (y, z') :=
  ContinuousLinearMap.ext fun _ => by rw [straight_value,straight_value]

lemma LocallyVertical.switch (h : LocallyVertical t p x)
    {u : S × BoxCoordinates → ℝ} (k : Tendsto u (𝓝 (p, x)) (𝓝 x.2)) :
    ∀ᶠ r in 𝓝 (p, x), t r.1 (r.2.1, u r) = t r.1 r.2 := by
  obtain ⟨m, eq⟩ := h
  have k' : Tendsto (fun r => (r.1, r.2.1, u r)) (𝓝 (p, x)) (𝓝 (p, x)) :=
    (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.fst.tendsto _).prodMk_nhds k)
  filter_upwards [eq, k'.eventually eq] with r e e'
  exact e'.trans ((straight_flat _ _ _ r.2.2).trans e.symm)

lemma LocallyVertical.sliceFrame (h : LocallyVertical t p x)
    {u : S → ℝ} (k : Tendsto u (𝓝 p) (𝓝 x.2)) :
    ∀ᶠ r in 𝓝 (p, x), t r.1 r.2 = straight (sliceFrame (t r.1) (u r.1)) r.2 := by
  obtain ⟨m, eq⟩ := h
  have k' : Tendsto (fun r => (r.1, r.2.1, u r.1)) (𝓝 (p, x)) (𝓝 (p, x)) :=
    (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.fst.tendsto _).prodMk_nhds
      (k.comp (continuous_fst.tendsto _)))
  filter_upwards [eq, k'.eventually eq] with r e e'
  exact e.trans ((straight_eq ..).mpr (sliceFrame_straight e').symm)

end

lemma niceSliceFrame {n : ℕ} {T : OpenManifold n} {s : Set T.X}
    {t : T.X → WireFrame} {p y z}
    (hp : p ∈ s)
    (nice : RegularFamilyAt T smoothBox s t (p, y, z))
    (tr : ∀ v, t p (y, z) v = sliceFrame (t p) z y v.1) :
    RegularFamilyAt T smoothPlane s (fun q => sliceFrame (t q) z) (p, y) := by
  refine RegularFamilyAt.pull (A := smoothPlane) (B := smoothBox) (F := fun a => (a.2, z))
    (z := (p, y)) nice hp
    ((smoothAt_snd.pair (smoothAt_const (B := R) z)).smoothGermWithin) ?_
  intro live u
  obtain ⟨v, hv⟩ := nice.surjective hp live u
  exact ⟨v.1, (tr v).symm.trans hv⟩

def frameClamp (z : ℝ) := min 1 (max (-1) z)

def extendField (t : WireFrame) (x : BoxCoordinates) := t (x.1, frameClamp x.2)

lemma clamp_continuous : Continuous frameClamp :=
  continuous_const.min (continuous_const.max continuous_id)

lemma clamp_id {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    frameClamp z = z := by rw [frameClamp,max_eq_right hz.1,min_eq_right hz.2]

lemma clamp_mem (z) : frameClamp z ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left ..⟩

def BoundaryHeight (z : ℝ) := z = -1 ∨ z = 1

lemma BoundaryHeight.mem {z} (h : BoundaryHeight z) : z ∈ Icc (-1 : ℝ) 1 := by
  rcases h with rfl|rfl <;> norm_num

lemma BoundaryHeight.not {z} (h : BoundaryHeight z) : z ∉ Ioo (-1 : ℝ) 1 := by
  rcases h with rfl|rfl <;> norm_num

variable {P : Topology.Prism}

structure FramedCylinder (t : P → WireFrame) (G : P → Set Slot) : Prop where
  slotSetFamily : SlotSetFamily G
  regular : ∀ᶠ q in Cylinder.plotFilter P.s, ∀ y ∈ q.s, ∀ x : BoxCoordinates,
    x.2 ∈ Icc (-1 : ℝ) 1 → SlotFamily.Clear (G (q.r y)) x →
      RegularFamilyAt q.P smoothBox q.s (t ∘ q.r) (y, x)
  collar (p : P) (x : BoxCoordinates) (h : ¬ SlotFamily.Clear (G p) x) :
    ∀ᶠ z in 𝓝 (p, x, x), ∀ a ∈ G z.1,
      z.2.1 ∈ a.block → t z.1 z.2.2 = a.collarWires z.2.2
  side (p : P) (x : BoxCoordinates) : x.2 ∈ Icc (-1 : ℝ) 1 → 1 ≤ ‖x.1‖ → t p x = 0
  locallyVertical_at_end (p : P) (x : BoxCoordinates) : BoundaryHeight x.2 → LocallyVertical t p x

namespace FramedCylinder

variable {t : P → WireFrame} {G : P → Set Slot} (H : FramedCylinder t G)
include H

lemma sliceFrame_family {z} (hz : BoundaryHeight z) :
    ∀ᶠ q in Cylinder.plotFilter P.s, RegularFamily q.P smoothPlane q.s (fun y => sliceFrame
        (t (q.r y)) z) := by
  filter_upwards [H.regular] with q k

  rintro ⟨y, a⟩ hy
  have clear : SlotFamily.Clear (G (q.r y)) (a, z) :=
    fun g _ e => hz.not (g.box.safe_mem g.safe e)
  exact niceSliceFrame hy (k y hy _ hz.mem clear)
    ((H.locallyVertical_at_end (q.r y) (a, z) hz).regularHeight)

def boundaryConfig {z} (hz : BoundaryHeight z) (p : P) : DiskConfig where
  frame := sliceFrame (t p) z
  regular := by
    obtain ⟨_, _, k, c⟩ := DiskDensity.plotFilter_cover (H.sliceFrame_family hz)
    obtain ⟨q, hq, hp⟩ := c p
    rw [← DiskDensity.tileCoords_eq hp]
    intro y
    exact (k q hq (p.val, y) hp).slice hp
  inside := by
    intro y n
    refine lt_of_not_ge fun l => n (ContinuousLinearMap.ext ?_)
    intro v
    rw [sliceFrame_value, H.side p (y, z) hz.mem l]; rfl

lemma boundaryConfig_isPlot {z} (hz : BoundaryHeight z) :
    DiskConfig.plot.IsPlot (H.boundaryConfig hz) :=
  (DiskConfig.cover_iff P.cell).mpr (H.sliceFrame_family hz)

def diagram (p : P) : DiagramData where
  bot := H.boundaryConfig (.inl rfl) p
  top := H.boundaryConfig (.inr rfl) p
  wire := extendField (t p)
  slots := G p

lemma end_near {z} (hz : BoundaryHeight z) (p : P) (x : BoxCoordinates) (h : frameClamp x.2 = z) :
    ∀ᶠ r in 𝓝 (p, x),
      (H.diagram r.1).wire r.2 = straight (H.boundaryConfig hz r.1).frame r.2 := by
  have k : Tendsto (fun r => (r.1, r.2.1, frameClamp r.2.2)) (𝓝 (p, x)) (𝓝 (p, x.1, z)) := by
    rw [← h]
    exact (continuous_fst.prodMk
      (continuous_snd.fst.prodMk (clamp_continuous.comp continuous_snd.snd))).tendsto _
  filter_upwards [k.eventually ((H.locallyVertical_at_end p (x.1, z) hz).sliceFrame
        tendsto_const_nhds)] with r e
  exact e.trans (straight_flat ..)

omit H in
lemma low {z : ℝ} (h : z ≤ -1) : frameClamp z = -1 := by
  rw [frameClamp, max_eq_left h]; norm_num

omit H in
lemma high {z : ℝ} (h : 1 ≤ z) : frameClamp z = 1 :=
  min_eq_left (h.trans (le_max_right ..))

lemma inside_near (p : P) (x : BoxCoordinates) (hx : x.2 ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ r in 𝓝 (p, x), t r.1 r.2 = (H.diagram r.1).wire r.2 := by
  filter_upwards [(continuous_snd.snd.tendsto (p, x))
    (isOpen_Ioo.mem_nhds hx)] with r hr
  change _ = t _ (_, frameClamp r.2.2)
  rw [clamp_id (Ioo_subset_Icc_self hr)]

lemma diagramFamily : DiagramFamily H.diagram := by
  have edge : DiagramFamily.BoundaryConditions H.diagram := {
    bot := H.boundaryConfig_isPlot (.inl rfl)
    top := H.boundaryConfig_isPlot (.inr rfl)
    side := fun p x l => H.side p (x.1, frameClamp x.2) (clamp_mem x.2) l
    low := fun p x l => H.end_near (.inl rfl) p x (low l)
    high := fun p x l => H.end_near (.inr rfl) p x (high l)
  }
  refine DiagramFamily.mk edge H.slotSetFamily ?_ ?_
  · filter_upwards [H.regular, DiskDensity.plotFilter_control,
      (DiskConfig.cover_iff P.cell).mp edge.bot, (DiskConfig.cover_iff P.cell).mp edge.top]
      with q a b c d y hy x clear
    rcases le_or_gt x.2 (-1) with l|l
    · exact (regular_straight (x := x) (c _ hy) hy).congr
        ((tendsto_prod_restriction b hy).eventually ((edge.low _ x l).mono fun _ => Eq.symm))
    rcases le_or_gt 1 x.2 with h|h
    · exact (regular_straight (x := x) (d _ hy) hy).congr
        ((tendsto_prod_restriction b hy).eventually ((edge.high _ x h).mono fun _ => Eq.symm))
    exact (a _ hy x ⟨l.le, h.le⟩ clear).congr
      ((tendsto_prod_restriction b hy).eventually (H.inside_near _ x ⟨l, h⟩))
  · intro p x
    by_cases c : SlotFamily.Clear (G p) x
    · filter_upwards [((continuous_fst.prodMk continuous_snd.fst).tendsto (p, x, x)).eventually
        (H.slotSetFamily.off c)]
      exact fun _ a _ b m => (a _ b m).elim
    · have hx : x.2 ∈ Ioo (-1 : ℝ) 1 :=
        by_contra fun n => c (fun g _ e => n (g.box.safe_mem g.safe e))
      filter_upwards [H.collar p x c,
        ((continuous_fst.prodMk continuous_snd.snd).tendsto (p, x, x)).eventually
          (H.inside_near _ _ hx)]
      exact fun _ k e _ a b => e.symm.trans (k _ a b)

end FramedCylinder

lemma stableLow (v : WiredDiagram) (y : Diagram.Plane) {z} (h : z ≤ -1) :
    v.wire (y, -1) = v.wire (y, z) := by
  rw [v.low (x := (y, -1)) le_rfl, v.low (x := (y, z)) h]
  exact straight_flat ..

lemma stableHigh (v : WiredDiagram) (y : Diagram.Plane) {z} (h : 1 ≤ z) :
    v.wire (y, 1) = v.wire (y, z) := by
  rw [v.high (x := (y, 1)) le_rfl, v.high (x := (y, z)) h]
  exact straight_flat ..

lemma stableField (v : WiredDiagram) (y : Diagram.Plane) (z) :
    v.wire (y, frameClamp z) = v.wire (y, z) := by
  rcases le_total z (-1) with l|l
  · rw [FramedCylinder.low l]; exact stableLow _ _ l
  rcases le_total 1 z with h|h
  · rw [FramedCylinder.high h]; exact stableHigh _ _ h
  rw [clamp_id ⟨l, h⟩]

lemma stableFloor (v : WiredDiagram) (d : LittleDisk Diagram.Plane) (y : Diagram.Plane) (z) :
    (diskPlacement d).productScale.push v.wire (y, frameClamp z) =
    (diskPlacement d).productScale.push v.wire (y, z) :=
  stableField ⟨DiagramData.place d v.toDiagramData,
    v.isRegularFamily.place (d := fun _ => d) (fun _ _ => Homothety.smoothFamilyAt_const _)⟩ y z

lemma clamp_body (z) : frameClamp z ∈ (1 : LittleDisk ℝ).closedBall := by
  rw [Homothety.closedBall_real, LittleDisk.one_lo, LittleDisk.one_hi]
  exact clamp_mem z

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {P : Topology.Prism} {K : Type} {ν : K → BoundaryPair}

structure RestrictibleBox (v : P → LabeledDiagram ν) (r : P → Diagram.BoxPlacement) : Prop where
  valid : (LabeledDiagram.plot ν).IsPlot v
  motion : BoxPlacement.plot.IsPlot r
  containsIntersectingSlots (p) : ContainsIntersectingSlots (r p) (v p).slots
  side (p) : ∀ x ∈ (r p).body, (v p).wire x ≠ 0 → x.1 ∈ (r p).disk.openBall
  low (p) : VerticalSlice (diagramData v) p (r p).strip.lo
  high (p) : VerticalSlice (diagramData v) p (r p).strip.hi

structure BoxRestriction (v : LabeledDiagram ν) (r : Diagram.BoxPlacement) (w : LabeledDiagram ν) :
    Prop where
  inside : EqOn v.wire (r.productScale.push w.wire) r.body
  mem_labels (a k) : Slot.put r a ∈ v.slotsOfLabel k ↔ a ∈ w.slotsOfLabel k

lemma mem_f_body (r : Diagram.BoxPlacement) (x : BoxCoordinates) :
    r.productScale.f x ∈ r.body ↔ ‖x.1‖ ≤ 1 ∧ x.2 ∈ Icc (-1 : ℝ) 1 :=
  and_congr (Homothety.closedBall_f _ _) ((Homothety.closedBall_f ..).trans (by rw [Real.norm_eq_abs, abs_le]; rfl))

lemma mem_back_body (r : Diagram.BoxPlacement) (x : BoxCoordinates) :
    x ∈ r.body ↔ ‖(r.productScale⁻¹.f x).1‖ ≤ 1 ∧ (r.productScale⁻¹.f x).2 ∈ Icc (-1 : ℝ) 1 := by
  rw [← mem_f_body, ProductScale.f_inv]

lemma block_f (r : Diagram.BoxPlacement) (a : Slot) (x : BoxCoordinates) :
    r.productScale.f x ∈ (Slot.put r a).block ↔ x ∈ a.block := by
  rw [Slot.block_put, ProductScale.inv_cancel]

lemma slot_bound (a : Slot) {x : BoxCoordinates} (hx : x ∈ a.block) :
    ‖x.1‖ ≤ 1 ∧ x.2 ∈ Icc (-1 : ℝ) 1 :=
  ⟨a.box.disk.fits_closedBall hx.1, Ioo_subset_Icc_self (a.box.safe_mem a.safe hx)⟩

namespace BoxRestriction

variable {v w w' : LabeledDiagram ν} {r : Diagram.BoxPlacement}

lemma uniq (h : BoxRestriction v r w) (h' : BoxRestriction v r w') : w = w' := by
  apply tile_ext
  · intro x hx
    rcases le_total 1 ‖x.1‖ with l|l
    · rw [w.side l, w'.side l]
    have m := (mem_f_body r x).mpr ⟨l, hx⟩
    have e := (h.inside m).symm.trans (h'.inside m)
    rwa [ProductScale.cancel, ProductScale.inv_cancel] at e
  · exact funext fun _ => Set.ext fun _ => (h.mem_labels ..).symm.trans (h'.mem_labels ..)

lemma diskRestriction {d : LittleDisk Diagram.Plane} (h : BoxRestriction v (diskPlacement d) w) :
    DiskRestriction v d w := by
  refine ⟨?_, h.mem_labels⟩
  rintro ⟨y, z⟩ hy
  rw [← stableField v.toWiredDiagram y z, ← stableFloor w.toWiredDiagram d y z]
  exact h.inside ⟨hy, clamp_body z⟩

end BoxRestriction

lemma push_unwind (a : ProductScale) (t u : WireFrame) (x : BoxCoordinates) :
    a⁻¹.push t x = u x ↔ t (a.f x) = a.push u (a.f x) := by
  have h := @ProductScale.cancel a⁻¹ t (a.push u) x
  rw [← ProductScale.push_mul, inv_mul_cancel, ProductScale.push_one, inv_inv] at h
  exact h

def rawField (v : DiagramData) (r : Diagram.BoxPlacement) : WireFrame :=
  r.productScale⁻¹.push v.wire

def trimField (v : DiagramData) (r : Diagram.BoxPlacement) : WireFrame := fun x =>
  if ‖x.1‖ ≤ 1 then rawField v r x else 0

lemma raw_blank (v : DiagramData) (r : Diagram.BoxPlacement) (x : BoxCoordinates) :
    rawField v r x = 0 ↔ v.wire (r.productScale.f x) = 0 := by
  rw [rawField, ProductScale.push_eq_zero_iff, inv_inv]

lemma raw_collarWires (v : DiagramData) (r : Diagram.BoxPlacement) (x : BoxCoordinates) (a : Slot) :
    rawField v r x = a.collarWires x ↔
    v.wire (r.productScale.f x) = (Slot.put r a).collarWires (r.productScale.f x) := by
  rw [Slot.collarWires_put]
  exact push_unwind ..

namespace RestrictibleBox
variable {v : P → LabeledDiagram ν} {r : P → Diagram.BoxPlacement} (H : RestrictibleBox v r)
include H

lemma diagramFamily : DiagramFamily (diagramData v) := (tile_iff.mp H.valid).1

lemma continuous : Continuous (BoxPlacement.productScale ∘ r) :=
  Continuity.warp.comp (Continuity.rect H.motion)

lemma blank {p : P} {x : BoxCoordinates} (hx : x.2 ∈ Icc (-1 : ℝ) 1) (edge : ‖x.1‖ = 1) :
    ∀ᶠ z in 𝓝 (p, x), rawField (diagramData v z.1) (r z.1) z.2 = 0 := by
  have b : (v p).wire ((r p).productScale.f x) = 0 := by
    by_contra n
    have m := H.side p _ ((mem_f_body ..).mpr ⟨edge.le, hx⟩) n
    exact edge.not_lt (((r p).disk.openBall_f _).mp m)
  have k : Continuous (fun z : P × BoxCoordinates => (z.1, (r z.1).productScale.f z.2)) :=
    continuous_fst.prodMk (Continuity.wf (H.continuous.comp continuous_fst) continuous_snd)
  filter_upwards [(k.tendsto (p, x)).eventually (H.diagramFamily.off b)]
  exact fun _ m => (raw_blank ..).mpr m

lemma inside {p : P} {x : BoxCoordinates} (hx : x.2 ∈ Icc (-1 : ℝ) 1) (hy : ‖x.1‖ ≤ 1) :
    ∀ᶠ z in 𝓝 (p, x),
      rawField (diagramData v z.1) (r z.1) z.2 = trimField (diagramData v z.1) (r z.1) z.2 := by
  rcases lt_or_eq_of_le hy with l|e
  · filter_upwards [(continuous_snd.fst.norm.tendsto (p, x)).eventually
      (gt_mem_nhds l)] with z m
    have m' : ‖z.2.1‖ < 1 := m
    rw [trimField, ite_eq_left m'.le]
  · filter_upwards [H.blank (p := p) hx e] with z k
    rw [trimField, k, ite_self]

lemma outer {p : P} {x : BoxCoordinates} (hx : x.2 ∈ Icc (-1 : ℝ) 1) (hy : 1 ≤ ‖x.1‖) :
    ∀ᶠ z in 𝓝 (p, x), trimField (diagramData v z.1) (r z.1) z.2 = 0 := by
  rcases lt_or_eq_of_le hy with l|e
  · filter_upwards [(continuous_snd.fst.norm.tendsto (p, x)).eventually
      (lt_mem_nhds l)] with z m
    have m' : 1 < ‖z.2.1‖ := m
    rw [trimField, ite_eq_right m'.not_ge]
  · filter_upwards [H.blank (p := p) hx e.symm] with z k
    rw [trimField, k, ite_self]

lemma locallyVertical {p : P} {x : BoxCoordinates} (e : BoundaryHeight x.2) :
    LocallyVertical (fun q => trimField (diagramData v q) (r q)) p x := by
  rcases le_total 1 ‖x.1‖ with l|l
  · exact LocallyVertical.zero (H.outer e.mem l)
  refine LocallyVertical.copy (t := fun q => rawField (diagramData v q) (r q)) ?_
    ((H.inside e.mem l).mono fun _ => Eq.symm)
  apply LocallyVertical.push (a := fun p => (r p).productScale⁻¹) (t := DiagramData.wire ∘
      diagramData v)
    (Continuity.winv.comp H.continuous)
  rw [inv_inv]
  rcases x with ⟨y, z⟩
  rcases e with e|e
  · change z = -1 at e; subst z; exact H.low p ((r p).disk.f y)
  · change z = 1 at e; subst z; exact H.high p ((r p).disk.f y)

lemma outsideSlots {p : P} {x : BoxCoordinates} (hx : x.2 ∈ Icc (-1 : ℝ) 1) (hy : ‖x.1‖ ≤ 1)
    (c : SlotFamily.Clear (Slot.put (r p) ⁻¹' (v p).slots) x) :
    SlotFamily.Clear (v p).slots ((r p).productScale.f x) := by
  intro g hg m
  obtain ⟨a, rfl⟩ := H.containsIntersectingSlots p g hg _ ((mem_f_body ..).mpr ⟨hy, hx⟩) m
  exact c a hg ((block_f ..).mp m)

lemma framedCylinder :
    FramedCylinder (fun q => trimField (diagramData v q) (r q))
      (fun q => Slot.put (r q) ⁻¹' (v q).slots) := by
  refine ⟨H.diagramFamily.slotMembership.descend H.motion H.containsIntersectingSlots, ?_, ?_,
    fun p x hx hy => (H.outer (p := p) hx hy).self_of_nhds,
    fun _ _ => H.locallyVertical⟩
  · filter_upwards [DiskDensity.plotFilter_control, H.diagramFamily.regular,
      BoxPlacement.valid_cover_iff.mp H.motion] with q k m mo y hy x hx c
    rcases le_total 1 ‖x.1‖ with l|l
    · exact regularFamilyAt_zero.congr (((tendsto_prod_restriction k hy).eventually
            (H.outer hx l)).mono
        fun _ e => e.symm)
    · have nice : RegularFamilyAt q.P smoothBox q.s
          (fun z => rawField (diagramData v (q.r z)) (r (q.r z))) (y, x) := by
        apply ProductScale.IsSmoothFamily.regular (t := fun z => (diagramData v (q.r z)).wire)
          (a := fun z => (r (q.r z)).productScale⁻¹) ((mo y hy).inv hy) hy
        rw [inv_inv]
        exact m y hy _ (H.outsideSlots hx l c)
      exact nice.congr ((tendsto_prod_restriction k hy).eventually (H.inside hx l))
  · intro p x n
    have b : ‖x.1‖ ≤ 1 ∧ x.2 ∈ Icc (-1 : ℝ) 1 :=
      by_contra fun k => n (fun a _ m => k (slot_bound a m))
    have ct : Continuous (fun z : P × BoxCoordinates × BoxCoordinates =>
        (z.1, (r z.1).productScale.f z.2.1, (r z.1).productScale.f z.2.2)) :=
      continuous_fst.prodMk
        ((Continuity.wf (H.continuous.comp continuous_fst) continuous_snd.fst).prodMk
          (Continuity.wf (H.continuous.comp continuous_fst) continuous_snd.snd))
    filter_upwards [((continuous_fst.prodMk continuous_snd.snd).tendsto (p, x, x)).eventually
        (H.inside b.2 b.1), (ct.tendsto (p, x, x)).eventually
        (H.diagramFamily.collar p ((r p).productScale.f x))] with z k e a ha m
    exact k.symm.trans ((raw_collarWires ..).mpr
      (e (Slot.put (r z.1) a) ha ((block_f ..).mpr m)))

def crop (p : P) : LabeledDiagram ν where
  toWiredDiagram := H.framedCylinder.diagramFamily.diagram p
  slotsOfLabel k := Slot.put (r p) ⁻¹' (v p).slotsOfLabel k
  mem_slots_iff _ := (v p).mem_slots_iff _
  slot_boundary {g k} h := (v p).slot_boundary (g := Slot.put (r p) g) (k := k) h
  label_unique := fun h e => (v p).label_unique h e

lemma crop_isPlot : (LabeledDiagram.plot ν).IsPlot H.crop :=
  tile_iff.mpr ⟨H.framedCylinder.diagramFamily, fun k =>
    ((tile_iff.mp H.valid).2 k).descend H.motion
      (fun p _ hg => H.containsIntersectingSlots p _ ((v p).sub k hg))⟩

lemma boxRestriction (p) : BoxRestriction (v p) (r p) (H.crop p) := by
  refine ⟨?_, fun _ _ => Iff.rfl⟩
  intro x hx
  let y := (r p).productScale⁻¹.f x
  have b := (mem_back_body ..).mp hx
  have e : rawField (diagramData v p) (r p) y = (H.crop p).wire y := by
    change _ = extendField (trimField (diagramData v p) (r p)) y
    rw [extendField, clamp_id b.2]
    exact (H.inside (p := p) b.2 b.1).self_of_nhds
  have g := (push_unwind (r p).productScale (v p).wire (H.crop p).wire y).mp e
  rwa [show (r p).productScale.f y = x from ProductScale.f_inv ..] at g

end RestrictibleBox

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {P : Topology.Prism} {K : Type} {ν : K → BoundaryPair}

lemma one_body : (1 : LittleDisk ℝ).closedBall = Icc (-1 : ℝ) 1 := by
  rw [Homothety.closedBall_real, LittleDisk.one_lo, LittleDisk.one_hi]

lemma intersectingSlots_one (s : DiagramData) :
    intersectingSlots s (1 : LittleDisk ℝ).closedBall = s.slots := by
  rw [one_body]
  apply Set.ext; intro g
  exact ⟨fun h => h.1, fun h =>
    ⟨h, _, (slot_bound g (BoxPlacement.center _)).2, Homothety.center _⟩⟩

lemma floor_motion (d : Disk P) :
    BoxPlacement.plot.IsPlot (fun p => diskPlacement (d.get p)) :=
  BoxPlacement.valid.mpr ⟨d.pp, (1 : Height P).pp⟩

lemma mem_range_put_diskPlacement {g : Slot} {d : LittleDisk Diagram.Plane} (h : g.box.disk = d) :
    g ∈ range (Slot.put (diskPlacement d)) := by
  let a : Slot := ⟨g.boundaryPair, ⟨1, g.box.strip⟩, g.safe⟩
  refine ⟨a, Slot.ext rfl ?_⟩
  have hd : (Slot.put (diskPlacement d) a).box.disk = g.box.disk := by
    rw [floor_disk, h]; exact mul_one d
  exact congrArg₂ BoxPlacement.mk hd (floor_strip d a)

lemma open_lateral {I : Type} {atomic : Prop}
    {v : P → LabeledDiagram ν} (valid : (LabeledDiagram.plot ν).IsPlot v)
    (d : I → Disk P)
    (sep : ∀ p, Pairwise (fun i j => Disjoint ((d i).get p).closedBall ((d j).get p).closedBall))
    (test : ∀ p, SlabCover atomic (diagramData v p) (1 : LittleDisk ℝ).closedBall
      (range (fun i => (d i).get p))) :
    ∃ w : I → P → LabeledDiagram ν, (∀ i, (LabeledDiagram.plot ν).IsPlot (w i)) ∧
      ∀ p, DiskDecomposition (v p) (fun i => (d i).get p) (fun i => w i p) := by
  have owns p g (hg : g ∈ (v p).slots) : ∃ i, (d i).get p = g.box.disk :=
    (test p).owns g (by rw [intersectingSlots_one]; exact hg)
  have eq (p y) {i j} (u : y ∈ ((d i).get p).closedBall) (v : y ∈ ((d j).get p).closedBall) :
      i = j := by_contra fun ne => disjoint_left.mp (sep p ne) u v
  have view (i) : RestrictibleBox v (fun p => diskPlacement ((d i).get p)) := by
    refine ⟨valid, floor_motion (d i), ?_, ?_, ?_, ?_⟩
    · intro p g hg x hx m
      obtain ⟨j, e⟩ := owns p g hg
      obtain rfl : i = j := eq p x.1 hx.1 (by rw [e]; exact m.1)
      exact mem_range_put_diskPlacement e.symm
    · intro p x hx w
      obtain ⟨_, ⟨j, rfl⟩, u⟩ := (test p).cover x.2 hx.2 x.1 w
      obtain rfl : i = j := eq p x.1 hx.1 (openBall_subset_closedBall u)
      exact u
    · intro p
      apply DiagramFamily.verticalSlice_end (tile_iff.mp valid).1
      change (1 : LittleDisk ℝ).lo ∉ _
      rw [LittleDisk.one_lo]; exact BoundaryHeight.not (.inl rfl)
    · intro p
      apply DiagramFamily.verticalSlice_end (tile_iff.mp valid).1
      change (1 : LittleDisk ℝ).hi ∉ _
      rw [LittleDisk.one_hi]; exact BoundaryHeight.not (.inr rfl)

  refine ⟨_, fun i => (view i).crop_isPlot, ?_⟩
  intro p
  refine ⟨sep p, ?_, fun i => ((view i).boxRestriction p).diskRestriction.inside, ?_⟩
  · rintro ⟨y, z⟩ n
    rw [← stableField (v p).toWiredDiagram y z] at n
    obtain ⟨_, ⟨i, rfl⟩, m⟩ := (test p).cover _ (clamp_body z) y n
    exact ⟨i, m⟩
  · intro g k
    constructor
    · intro hg
      obtain ⟨i, e⟩ := owns p g ((v p).sub k hg)
      obtain ⟨a, rfl⟩ := mem_range_put_diskPlacement e.symm
      exact ⟨i, a, (((view i).boxRestriction p).mem_labels a k).mp hg, rfl⟩
    · rintro ⟨i, a, m, rfl⟩
      exact (((view i).boxRestriction p).mem_labels a k).mpr m

lemma Columns.split {m n : ℕ} {atomic : Prop}
    (c : HorizontalBar (Disk P) m n) (full : c.Full)
    {y : GridFamily ν P (n, 1)} {x : GridPartition P (m, 1)}
    (hwhole : GridPartition.IsWhole x)
    (test : AdmissibleGrid atomic y (Columns.composePacking c x)) :
    y ∈ range (Columns.composeColumns c) := by
  have e : x = GridPartition.whole _ _ := hwhole
  subst x
  exact Columns.lift c full y (fun _ =>
    open_lateral (track_valid _ _) _ (Columns.sep c _) (Columns.whole_slabCover c test _ _))

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
