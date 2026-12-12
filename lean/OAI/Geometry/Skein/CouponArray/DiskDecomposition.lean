import OAI.Geometry.Skein.CouponArray.GridPartitions
import OAI.Geometry.Skein.CouponArray.SlabDecomposition

/-!
Local verticality and separated disk placements characterize admissible decompositions of a diagram.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

/-- A germ of straight strands. -/
def LocallyVertical {S : Type} [TopologicalSpace S] (t : S → WireFrame) (p : S)
    (x : BoxCoordinates) :=
  ∃ m : S → DiskFrame, ∀ᶠ r in 𝓝 (p, x), t r.1 r.2 = straight (m r.1) r.2

namespace LocallyVertical
variable {S : Type} [TopologicalSpace S] {p : S} {x : BoxCoordinates} {t u : S → WireFrame}

lemma pull {R : Type} [TopologicalSpace R] {f : R → S} (hf : Continuous f)
    {q} (h : LocallyVertical t (f q) x) : LocallyVertical (t ∘ f) q x :=
  let ⟨m, k⟩ := h
  ⟨m ∘ f, (((hf.comp continuous_fst).prodMk continuous_snd).tendsto (q, x)).eventually k⟩

lemma eventually (h : LocallyVertical t p x) :
    ∀ᶠ r in 𝓝 (p, x), LocallyVertical t r.1 r.2 := by
  obtain ⟨m, k⟩ := h
  filter_upwards [k.eventually_nhds] with r kr
  exact ⟨m, kr⟩

lemma copy (h : LocallyVertical t p x) (e : ∀ᶠ r in 𝓝 (p, x), u r.1 r.2 = t r.1 r.2) :
    LocallyVertical u p x := by
  obtain ⟨m, k⟩ := h
  exact ⟨m, (e.and k).mono fun _ r => r.1.trans r.2⟩

lemma zero (h : ∀ᶠ r in 𝓝 (p, x), t r.1 r.2 = 0) : LocallyVertical t p x :=
  ⟨fun _ => 0, h.mono fun _ e => by rw [map_zero, e]; rfl⟩

variable {a : S → ProductScale}

lemma push (ha : Continuous a) (h : LocallyVertical t p ((a p)⁻¹.f x)) :
    LocallyVertical (fun q => (a q).push (t q)) p x := by
  obtain ⟨m, k⟩ := h
  refine ⟨fun q => pushMark (a q).horizontal (m q), ?_⟩
  filter_upwards [((continuous_fst.prodMk
    (Continuity.wf (Continuity.winv.comp (ha.comp continuous_fst)) continuous_snd)).tendsto (p, x)).eventually k]
    with r eq
  rw [← ProductScale.push_straight, ProductScale.cancel]
  exact eq

lemma push_iff (ha : Continuous a) :
    LocallyVertical (fun q => (a q).push (t q)) p x ↔ LocallyVertical t p ((a p)⁻¹.f x) := by
  refine ⟨fun h => ?_, push ha⟩
  have k : LocallyVertical (fun q => (a q)⁻¹.push ((a q).push (t q))) p ((a p)⁻¹.f x) :=
    push (Continuity.winv.comp ha) (by rw [inv_inv, ProductScale.f_inv]; exact h)
  simpa only [← ProductScale.push_mul, inv_mul_cancel, ProductScale.push_one] using k

end LocallyVertical

variable {P Q : Topology.Prism}

def AvoidsSlots (s : DiagramData) (z : ℝ) :=
  ∀ g ∈ s.slots, z ∉ g.box.strip.closedBall

def verticalAtHeight {S : Type} [TopologicalSpace S] (t : S → WireFrame) (p : S) (z : ℝ) :=
  ∀ y, LocallyVertical t p (y, z)

abbrev VerticalSlice (v : P → DiagramData) := verticalAtHeight (DiagramData.wire ∘ v)

lemma avoidsSlots_end (s : DiagramData) {z : ℝ} (h : z ∉ Ioo (-1 : ℝ) 1) : AvoidsSlots s z :=
  fun g _ e => h (g.box.safe_mem g.safe
    (show (g.box.disk.c, z) ∈ g.block from ⟨Homothety.center _, e⟩))

lemma DiagramFamily.verticalSlice_end {v : P → DiagramData} (hv : DiagramFamily v)
    (p : P) {z : ℝ} (h : z ∉ Ioo (-1 : ℝ) 1) : VerticalSlice v p z := by
  by_cases lo : z ≤ -1
  · exact fun _ => ⟨fun q => (v q).bot.frame, hv.low lo⟩
  · have hi : 1 ≤ z := le_of_not_gt fun lt => h ⟨lt_of_not_ge lo, lt⟩
    exact fun _ => ⟨fun q => (v q).top.frame, hv.high hi⟩

lemma DiagramFamily.locallyVertical_side {v : P → DiagramData} (hv : DiagramFamily v)
    {p : P} {x : BoxCoordinates} (h : 1 ≤ ‖x.1‖) :
    LocallyVertical (DiagramData.wire ∘ v) p x := LocallyVertical.zero (hv.side h)

variable {m : ℕ}

def Gap (x : SlabPartition P m) (p : P) (z : ℝ) :=
  ∀ r ∈ x.labels, z ∉ (r.base.get p).openBall

lemma gap_pull (x : SlabPartition P m) (f : Q ⟶ P) (q : Q) (z) :
    Gap (SlabPartition.pull f x) q z ↔ Gap x (f q) z := by
  simp only [Gap, SlabPartition.pull_labels, forall_mem_image]
  rfl

lemma away_gap {a b : LittleDisk ℝ} (h : SeparatePlacements a b) {z : ℝ}
    (hz : z ∈ a.closedBall) : z ∉ b.openBall := by
  rw [Homothety.closedBall_real] at hz
  rw [Homothety.openBall_real]
  rcases h with h|h
  · exact fun l => l.1.not_ge (hz.2.trans h)
  · exact fun l => l.2.not_ge (le_trans h hz.1)

lemma gap_in {x : SlabPartition P m} {r} (hr : r ∈ x.labels)
    {p : P} {z} (hz : z ∈ (r.base.get p).closedBall) :
    Gap x p z ↔ z ∉ (r.base.get p).openBall := by
  refine ⟨fun g => g r hr, ?_⟩
  intro g s hs
  by_cases e : r = s
  · exact e ▸ g
  · exact away_gap ((x.sep hr hs e).slide (PlacementFamily.eval p)) hz

lemma gap_lo {x : SlabPartition P m} {r} (hr : r ∈ x.labels) (p) :
    Gap x p (r.base.get p).lo := by
  rw [gap_in hr, Homothety.openBall_real]
  · exact fun h => lt_irrefl _ h.1
  · rw [Homothety.closedBall_real]
    exact ⟨le_rfl, (r.base.get p).lo_lt_hi.le⟩

lemma gap_hi {x : SlabPartition P m} {r} (hr : r ∈ x.labels) (p) :
    Gap x p (r.base.get p).hi := by
  rw [gap_in hr, Homothety.openBall_real]
  · exact fun h => lt_irrefl _ h.2
  · rw [Homothety.closedBall_real]
    exact ⟨(r.base.get p).lo_lt_hi.le, le_rfl⟩

def CoversSlabs (atomic : Prop) (v : P → DiagramData) (x : SlabPartition P m) (i : Fin m) :=
  ∀ p, ∀ r ∈ x.labels,
    SlabCover atomic (v p) (r.base.get p).closedBall ((r.payload i).disksAt p)

structure Admissible (atomic : Prop) (v : P → DiagramData) (x : SlabPartition P m) (i : Fin m) :
    Prop where
  coversSlabs : CoversSlabs atomic v x i
  avoidsSlots (p z) : Gap x p z → AvoidsSlots (v p) z
  verticalSlice (p z) : Gap x p z → VerticalSlice v p z

variable {atomic : Prop} {v : P → DiagramData} {x : SlabPartition P m} {i : Fin m}

lemma CoversSlabs.pull (h : CoversSlabs atomic v x i) (f : Q ⟶ P) :
    CoversSlabs atomic (v ∘ f) (SlabPartition.pull f x) i := by
  rintro q _ ⟨r, hr, rfl⟩
  change SlabCover atomic _ (r.base.get (f q)).closedBall
    ((ColumnPackings.pull f r.payload i).disksAt q)
  rw [ColumnPackings.pull_disksAt]
  exact h (f q) r hr

lemma Continuity.prism (f : Q ⟶ P) : Continuous f :=
  DiskDensity.plotFilter_ct ((Cylinder.plotFilter_reindex (Topology.Prism.piecewiseLinear f)).eventually
      DiskDensity.plotFilter_control)

lemma Admissible.pull (h : Admissible atomic v x i) (f : Q ⟶ P) :
    Admissible atomic (v ∘ f) (SlabPartition.pull f x) i :=
  ⟨h.coversSlabs.pull f, fun _ _ g => h.avoidsSlots _ _ ((gap_pull ..).mp g),
    fun _ _ g y => LocallyVertical.pull (t := DiagramData.wire ∘ v) (Continuity.prism f)
      (h.verticalSlice _ _ ((gap_pull ..).mp g) y)⟩

open _root_.OAI.Geometry.Skein.CouponArray (ArrayIdx Cell Vertex)
variable {K : Type} {ν : K → BoundaryPair} {a : ArrayIdx}

def cellDiagram (x : GridFamily ν P a) (ij : Cell a) (p : P) : LabeledDiagram ν :=
  (x.get p).labeledDiagram ij

def vertexConfig (x : GridFamily ν P a) (i : Fin a.1) (j : Vertex a.2) (p : P) :=
  (x.get p).vertexLabel i j

lemma track_bot (x : GridFamily ν P a) (ij) (p) :
    (cellDiagram x ij p).bot = vertexConfig x ij.1 ij.2.castSucc p :=
  (x.get p).bot _

lemma track_top (x : GridFamily ν P a) (ij) (p) :
    (cellDiagram x ij p).top = vertexConfig x ij.1 ij.2.succ p :=
  (x.get p).top _

lemma track_valid (x : GridFamily ν P a) (ij) : (LabeledDiagram.plot ν).IsPlot (cellDiagram x ij) :=
  GridFamily.labeledDiagramIsPlot x _

abbrev cellData (x : GridFamily ν P a) (ij : Cell a) (p : P) :=
  (cellDiagram x ij p).toDiagramData

lemma thread_diagramFamily (x : GridFamily ν P a) (ij) : DiagramFamily (cellData x ij) :=
  (tile_iff.mp (track_valid x ij)).1

lemma film_ext {x y : GridFamily ν P a}
    (hs : ∀ i j p, vertexConfig x i j p = vertexConfig y i j p)
    (ht : ∀ i p, cellDiagram x i p = cellDiagram y i p) : x = y :=
  GridFamily.eq fun _ => LabeledGrid.ext (funext fun _ => funext fun _ => hs ..)
    (funext fun _ => ht ..)

def assemble {s : Fin a.1 → Vertex a.2 → P → DiskConfig} {t : Cell a → P → LabeledDiagram ν}
    (hs : ∀ i j, DiskConfig.plot.IsPlot (s i j)) (ht : ∀ i, (LabeledDiagram.plot ν).IsPlot (t i))
    (bot : ∀ i p, (t i p).bot = s i.1 i.2.castSucc p)
    (top : ∀ i p, (t i p).top = s i.1 i.2.succ p) :
    GridFamily ν P a :=
  ⟨fun p => ⟨fun i j => s i j p, fun i => t i p,
    fun i => bot i p, fun i => top i p⟩, LabeledGrid.valid_iff.mpr ⟨hs, ht⟩⟩

def AdmissibleGrid (atomic : Prop) (x : GridFamily ν P a) (d : GridPartition P a) :=
  ∀ i j, Admissible atomic (cellData x (i, j)) (d j) i

lemma AdmissibleGrid.pull {x : GridFamily ν P a} {d : GridPartition P a}
    (h : AdmissibleGrid atomic x d)
    (f : Q ⟶ P) : AdmissibleGrid atomic (GridFamily.pull f x) (GridPartition.pull f d) :=
  fun i j => (h i j).pull f

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

/-! Per-cell criterion for horizontal assembly and transfer. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {P : Topology.Prism} {K : Type} {ν : K → BoundaryPair}

lemma straight_eq (m n : DiskFrame) (x : BoxCoordinates) :
    straight m x = straight n x ↔ m x.1 = n x.1 :=
  cancel_d (A := smoothBox) (B := smoothPlane) (f := Prod.fst) (by
    erw [d_fst]; exact fun v => ⟨(v, 0), rfl⟩)

lemma tile_ext {v w : LabeledDiagram ν}
    (t : ∀ (x : BoxCoordinates), x.2 ∈ Icc (-1 : ℝ) 1 → v.wire x = w.wire x)
    (tab : v.slotsOfLabel = w.slotsOfLabel) : v = w := by
  have bot : v.bot = w.bot := DiskConfig.ext (funext fun y =>
    (straight_eq _ _ (y, -1)).mp
      ((v.low le_rfl).symm.trans ((t _ (by dsimp; norm_num)).trans (w.low le_rfl))))
  have top : v.top = w.top := DiskConfig.ext (funext fun y =>
    (straight_eq _ _ (y, 1)).mp
      ((v.high le_rfl).symm.trans ((t _ (by dsimp; norm_num)).trans (w.high le_rfl))))
  refine LabeledDiagram.ext (WiredDiagram.ext (DiagramData.ext bot top ?_ ?_)) tab
  · funext x
    rcases le_total x.2 (-1) with l|l
    · rw [v.low l, w.low l, bot]
    rcases le_total 1 x.2 with h|h
    · rw [v.high h, w.high h, top]
    exact t x ⟨l, h⟩
  · exact Set.ext fun g => by rw [v.mem_slots_iff,w.mem_slots_iff,tab]

lemma floor_strip (d : LittleDisk Diagram.Plane) (g : Slot) :
    (Slot.put (diskPlacement d) g).box.strip = g.box.strip :=
  one_mul _

lemma floor_disk (d : LittleDisk Diagram.Plane) (g : Slot) :
    (Slot.put (diskPlacement d) g).box.disk = d * g.box.disk := rfl

lemma continuous_toHomothety_get {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (x : CouponArray.PlacementFamily E P) :
    Continuous (fun p => (x.get p).toHomothety) :=
  Continuity.asScale.comp (Continuity.continuous_of_diskPlot x.pp)

lemma floor_continuous (d : Disk P) :
    Continuous (fun p => (diskPlacement (d.get p)).productScale) :=
  Continuity.warp_ind.continuous_iff.mpr ((continuous_toHomothety_get d).prodMk continuous_const)

structure DiskRestriction (v : LabeledDiagram ν) (d : LittleDisk Diagram.Plane)
    (w : LabeledDiagram ν) :
    Prop where
  inside : ∀ x : BoxCoordinates, x.1 ∈ d.closedBall →
    v.wire x = (diskPlacement d).productScale.push w.wire x
  put (a k) : Slot.put (diskPlacement d) a ∈ v.slotsOfLabel k ↔ a ∈ w.slotsOfLabel k

lemma DiskRestriction.uniq {v w w' : LabeledDiagram ν} {d}
    (h : DiskRestriction v d w) (h' : DiskRestriction v d w') : w = w' := by
  apply tile_ext
  · intro x _
    rcases le_total 1 ‖x.1‖ with l|l
    · rw [w.side l, w'.side l]
    have m : ((diskPlacement d).productScale.f x).1 ∈ d.closedBall :=
      (d.closedBall_f _).mpr l
    have e := (h.inside _ m).symm.trans (h'.inside _ m)
    rwa [ProductScale.cancel, ProductScale.inv_cancel] at e
  · exact funext fun _ => Set.ext fun _ => (h.put ..).symm.trans (h'.put ..)

variable {I : Type}

structure DiskDecomposition (v : LabeledDiagram ν) (d : I → LittleDisk Diagram.Plane)
    (w : I → LabeledDiagram ν) :
    Prop where
  sep : Pairwise (fun i j => Disjoint (d i).closedBall (d j).closedBall)
  cover : ∀ x, v.wire x ≠ 0 → ∃ i, x.1 ∈ (d i).openBall
  inside (i) : ∀ x : BoxCoordinates, x.1 ∈ (d i).closedBall →
    v.wire x = (diskPlacement (d i)).productScale.push (w i).wire x
  labels (g k) : g ∈ v.slotsOfLabel k ↔
    ∃ i, ∃ a ∈ (w i).slotsOfLabel k, Slot.put (diskPlacement (d i)) a = g

namespace DiskDecomposition

variable {v : LabeledDiagram ν} {d : I → LittleDisk Diagram.Plane} {w : I → LabeledDiagram ν}

lemma mem_slots_diskDecomposition (h : DiskDecomposition v d w) (g) :
    g ∈ v.slots ↔ ∃ i, ∃ a ∈ (w i).slots, Slot.put (diskPlacement (d i)) a = g := by
  rw [v.mem_slots_iff]; constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, a, ha, e⟩ := (h.labels ..).mp hk
    exact ⟨i, a, (w i).sub k ha, e⟩
  · rintro ⟨i, a, ha, e⟩
    obtain ⟨k, hk⟩ := ((w i).mem_slots_iff a).mp ha
    exact ⟨k, (h.labels ..).mpr ⟨i, a, hk, e⟩⟩

lemma diskRestriction (h : DiskDecomposition v d w) (i) : DiskRestriction v (d i) (w i) where
  inside := h.inside i
  put a k := by
    rw [h.labels]
    refine ⟨?_, fun ha => ⟨i, a, ha, rfl⟩⟩
    rintro ⟨j, b, hb, e⟩
    have z : d j * b.box.disk = d i * a.box.disk := by
      rw [← floor_disk, ← floor_disk, e]
    have p := Homothety.center ((d j * b.box.disk).toHomothety)
    obtain rfl : i = j := by
      by_contra ne
      exact disjoint_left.mp (h.sep ne)
        (LittleDisk.nest_closedBall (d i) a.box.disk (by rw [← z]; exact p))
        (LittleDisk.nest_closedBall _ _ p)
    exact Slot.put_inj _ e ▸ hb

lemma uniq {v' : LabeledDiagram ν} (h : DiskDecomposition v d w) (h' : DiskDecomposition v' d w) :
    v = v' := by
  apply tile_ext
  · intro x _
    by_cases e : ∃ i, x.1 ∈ (d i).openBall
    · obtain ⟨i, hi⟩ := e
      rw [h.inside i x (openBall_subset_closedBall hi), h'.inside i x (openBall_subset_closedBall hi)]
    · exact (not_not.mp (mt (h.cover x) e)).trans (not_not.mp (mt (h'.cover x) e)).symm
  · exact funext fun _ => Set.ext fun _ => (h.labels ..).trans (h'.labels ..).symm

lemma cancel {w' : I → LabeledDiagram ν} (h : DiskDecomposition v d w)
    (h' : DiskDecomposition v d w') :
    w = w' := funext fun i => (h.diskRestriction i).uniq (h'.diskRestriction i)

lemma avoidsSlots (h : DiskDecomposition v d w) (z) :
    AvoidsSlots v.toDiagramData z ↔ ∀ i, AvoidsSlots (w i).toDiagramData z := by
  constructor
  · intro k i a ha
    have mem := (h.mem_slots_diskDecomposition _).mpr ⟨i, a, ha, rfl⟩
    simpa only [floor_strip] using k _ mem
  · intro k g hg
    obtain ⟨i, a, ha, rfl⟩ := (h.mem_slots_diskDecomposition _).mp hg
    rw [floor_strip]; exact k i a ha

lemma slabCover (h : DiskDecomposition v d w) (atomic : Prop) (V)
    {D : Set (LittleDisk Diagram.Plane)} {C : I → Set (LittleDisk Diagram.Plane)}
    (disks : ∀ b, b ∈ D ↔ ∃ i, ∃ c ∈ C i, d i * c = b) :
    SlabCover atomic v.toDiagramData V D ↔
      ∀ i, SlabCover atomic (w i).toDiagramData V (C i) := by
  apply SlabDecomposition.iff (r := fun i => diskPlacement (d i))
  refine ⟨fun i z y n => lt_of_not_ge (mt ((w i).side (x := (y, z))) n), ?_, h.sep,
    disks, ?_, fun i _ hx => h.inside i _ hx.1, ?_⟩
  · intro i z
    change (1 : LittleDisk ℝ).f z ∈ V ↔ _
    rw [LittleDisk.one_f]
  · intro g
    constructor
    · rintro ⟨hg, z, hz, m⟩
      obtain ⟨i, a, ha, rfl⟩ := (h.mem_slots_diskDecomposition _).mp hg
      rw [floor_strip] at m
      exact ⟨i, a, ⟨ha, z, hz, m⟩, rfl⟩
    · rintro ⟨i, a, ⟨ha, z, hz, m⟩, rfl⟩
      exact ⟨(h.mem_slots_diskDecomposition _).mpr ⟨i, a, ha, rfl⟩, z, hz, by rw [floor_strip]; exact m⟩
  · intro z _ y n
    obtain ⟨i, p⟩ := h.cover (y, z) n
    exact ⟨i, openBall_subset_closedBall p⟩

end DiskDecomposition

abbrev diagramData (v : P → LabeledDiagram ν) : P → DiagramData := fun p => (v p).toDiagramData

structure FamilyDecomposition (v : P → LabeledDiagram ν) (d : I → Disk P)
    (w : I → P → LabeledDiagram ν) : Prop where
  family : DiagramFamily (diagramData v)
  pieces (i) : DiagramFamily (diagramData (w i))
  decompositionAt (p) : DiskDecomposition (v p) (fun i => (d i).get p) (fun i => w i p)

namespace FamilyDecomposition

variable {v : P → LabeledDiagram ν} {d : I → Disk P}
  {w : I → P → LabeledDiagram ν} (R : FamilyDecomposition v d w)
include R

lemma locallyVertical (i) {p} (x : BoxCoordinates) (hx : x.1 ∈ ((d i).get p).openBall) :
    LocallyVertical (DiagramData.wire ∘ diagramData v) p x ↔
    LocallyVertical (DiagramData.wire ∘ diagramData (w i)) p (((d i).get p).toHomothety⁻¹.f x.1,
        x.2) := by
  have m : ∀ᶠ r in 𝓝 (p, x), r.2.1 ∈ ((d i).get r.1).openBall :=
    (Continuity.core ((continuous_toHomothety_get (d i)).comp continuous_fst) continuous_snd.fst).mem_nhds hx
  rw [← diskPlacement.pull _ x, ← LocallyVertical.push_iff (floor_continuous (d i))]
  exact ⟨fun h => h.copy (m.mono fun _ hz => ((R.decompositionAt _).inside i _
          (openBall_subset_closedBall hz)).symm),
    fun h => h.copy (m.mono fun _ hz => (R.decompositionAt _).inside i _ (openBall_subset_closedBall hz))⟩

lemma verticalSlice (p z) :
    VerticalSlice (diagramData v) p z ↔ ∀ i, VerticalSlice (diagramData (w i)) p z := by
  constructor
  · intro h i y
    rcases le_or_gt 1 ‖y‖ with l|l
    · exact (R.pieces i).locallyVertical_side l
    · have e := (R.locallyVertical i (p := p) (((d i).get p).f y, z)
        ((((d i).get p).openBall_f y).mpr l)).mp (h _)
      rw [Homothety.inv_cancel] at e
      exact e
  · intro h y
    by_cases e : (v p).wire (y, z) = 0
    · exact .zero (R.family.off e)
    · obtain ⟨i, m⟩ := (R.decompositionAt p).cover _ e
      exact (R.locallyVertical i (y, z) m).mpr (h i _)

end FamilyDecomposition

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {P : Topology.Prism} {m n l : ℕ} {K : Type} {ν : K → BoundaryPair}

section lengthOne

lemma singleRow_ext {x y : GridFamily ν P (m, 1)}
    (h : ∀ i p, cellDiagram x (i, 0) p = cellDiagram y (i, 0) p) : x = y := by
  apply film_ext
  · intro i j p
    change Vertex 1 at j
    have e : j = (0 : Fin 1).castSucc ∨ j = (0 : Fin 1).succ := by
      exact (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
    rcases e with rfl|rfl
    · exact (track_bot x (i, 0) p).symm.trans (by rw [h, track_bot])
    · exact (track_top x (i, 0) p).symm.trans (by rw [h, track_top])
  · rintro ⟨i, j⟩ p
    obtain rfl : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
    exact h i p

lemma exists_singleRow (v : Fin m → P → LabeledDiagram ν) (h : ∀ i, (LabeledDiagram.plot ν).IsPlot
      (v i)) :
    ∃ x : GridFamily ν P (m, 1), ∀ i p, cellDiagram x (i, 0) p = v i p := by
  let s (i) (j : Vertex 1) :=
    if j.val = 0 then fun p => (v i p).bot else fun p => (v i p).top
  have hs (i j) : DiskConfig.plot.IsPlot (s i j) := by
    have k := (tile_iff.mp (h i)).1
    unfold s; split
    · exact k.bot
    · exact k.top
  refine ⟨assemble (a := (m, 1)) (t := fun c => v c.1) hs (fun _ => h _) ?_ ?_,
    fun _ _ => rfl⟩
  · rintro ⟨i, j⟩ p; obtain rfl : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
    rfl
  · rintro ⟨i, j⟩ p; obtain rfl : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
    rfl

end lengthOne

open _root_.OAI.Geometry.Skein.CouponArray (HorizontalBar Bar Incidence)

abbrev ColumnFiber (c : HorizontalBar (Disk P) m n) (j : Fin n) :=
  { i // c.hit i j }

namespace Columns

variable (c : HorizontalBar (Disk P) m n)

def composeColumns (x : GridFamily ν P (m, l)) : GridFamily ν P (n, l) :=
  GridFamily.mapBar (.columns _ c l) x

def composePacking (b : GridPartition P (m, l)) : GridPartition P (n, l) :=
  GridPartition.mapBar (.columns _ c l) b

def disk (j) (i : ColumnFiber c j) := c.put i.property

lemma sep (j) (p : P) :
    Pairwise (fun i i' => Disjoint ((Columns.disk c j i).get p).closedBall
        ((Columns.disk c j i').get p).closedBall) :=
  fun _ _ ne => c.separated _ _ (fun e => ne (Subtype.ext e)) p

lemma decompositionAt (x : GridFamily ν P (m, l)) (j r) (p : P) :
    DiskDecomposition (cellDiagram (composeColumns c x) (j, r) p)
      (fun i : ColumnFiber c j => (Columns.disk c j i).get p)
      (fun i => cellDiagram x (i.val, r) p) := by
  let f : PointwiseBar (m, l) (n, l) := .columns _ (c.eval p) l
  let a := (c.eval p).hor
  let s (i) := (cellDiagram x (i, r) p).toWiredDiagram
  have zone (i) (hi : c.hit i j) : a.zone i = (Columns.disk c j ⟨i, hi⟩).get p :=
    Incidence.mapAlgebra (show (c.eval p).hit i j from hi)
  have rect (i) (hi : c.hit i j) :
      f.rectangles (i, r) = diskPlacement ((Columns.disk c j ⟨i, hi⟩).get p) :=
    congrArg₂ BoxPlacement.mk (zone i hi) (Incidence.mapAlgebra (show f.vertical.hit r r from rfl))
  have pic : (cellDiagram (composeColumns c x) (j, r) p).toWiredDiagram = a.juxtaposeDiagrams s j :=
    congrArg (fun b => a.juxtaposeDiagrams b j) (funext fun i =>
      VerticalBar.intervalDiagram_id ((x.get p).diagramGrid.column i) r)
  refine ⟨sep c j p, ?_, ?_, ?_⟩
  · intro y hy
    rw [pic] at hy
    by_contra e; exact hy (a.juxtaposeDiagrams_out s j fun i h m =>
      e ⟨⟨i, h⟩, (zone i h) ▸ m⟩)
  · rintro ⟨i, hi⟩ y
    rw [pic, ← zone i hi]
    exact fun h => a.juxtaposeDiagrams_inside s j hi h
  · intro g k
    change (∃ i, f.hit i (j, r) ∧ ∃ b ∈ (cellDiagram x i p).slotsOfLabel k,
      Slot.put (f.rectangles i) b = g) ↔ _
    constructor
    · rintro ⟨⟨i, r'⟩, ⟨h, e⟩, b, hb, hg⟩
      change r' = r at e; subst r'
      rw [rect i h] at hg
      exact ⟨⟨i, h⟩, b, hb, hg⟩
    · rintro ⟨⟨i, h⟩, b, hb, hg⟩
      exact ⟨⟨i, r⟩, ⟨h, rfl⟩, b, hb, by rw [rect i h]; exact hg⟩

lemma inj (full : c.Full) :
    Injective (composeColumns c : GridFamily ν P (m, 1) → _) := by
  intro x y e
  apply singleRow_ext; intro i p
  obtain ⟨j, h⟩ := full i
  have k := decompositionAt c x j 0 p
  rw [e] at k
  exact congrFun (k.cancel (decompositionAt c y j 0 p)) ⟨i, h⟩

lemma gap_iff (b : GridPartition P (m, l)) (r p z) :
    Gap (composePacking c b r) p z ↔ Gap (b r) p z := by
  simp only [Gap, composePacking, GridPartition.cols_labels, forall_mem_image]
  rfl

lemma admissible_iff (atomic : Prop) (x : GridFamily ν P (m, l)) (b : GridPartition P (m, l))
    (j r) :
    Admissible atomic (cellData (composeColumns c x) (j, r)) (composePacking c b r) j ↔
      ∀ i : ColumnFiber c j, Admissible atomic (cellData x (i.val, r)) (b r) i.val := by
  have u : FamilyDecomposition (cellDiagram (composeColumns c x) (j, r)) (Columns.disk c j)
      (fun i => cellDiagram x (i.val, r)) :=
    ⟨thread_diagramFamily _ _, fun _ => thread_diagramFamily _ _, decompositionAt c x j r⟩
  have slabCover_iff (p : P) (s : PackedSlab P m) :
      SlabCover atomic (cellData (composeColumns c x) (j, r) p) (s.base.get p).closedBall
          (((PackedSlab.columns c s).payload j).disksAt p) ↔
        ∀ i : ColumnFiber c j, SlabCover atomic (cellData x (i.val, r) p)
            (s.base.get p).closedBall ((s.payload i.val).disksAt p) := by
    apply (u.decompositionAt p).slabCover
    intro d
    rw [PackedSlab.columns, ColumnPackings.mapBar_disksAt]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, h⟩⟩
  constructor
  · intro h i
    refine ⟨?_, ?_, ?_⟩
    · intro p s hs
      exact (slabCover_iff p s).mp (h.coversSlabs p (PackedSlab.columns c s)
        ((GridPartition.cols_labels ..).symm ▸ mem_image_of_mem _ hs)) i
    · exact fun p z g => ((u.decompositionAt p).avoidsSlots z).mp
        (h.avoidsSlots p z ((gap_iff ..).mpr g)) i
    · exact fun p z g => (u.verticalSlice p z).mp (h.verticalSlice p z ((gap_iff ..).mpr g)) i
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro p s hs
      rw [composePacking, GridPartition.cols_labels] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      exact (slabCover_iff p t).mpr (fun i => (h i).coversSlabs p _ ht)
    · exact fun p z g => ((u.decompositionAt p).avoidsSlots z).mpr
        (fun i => (h i).avoidsSlots _ _ ((gap_iff ..).mp g))
    · exact fun p z g => (u.verticalSlice p z).mpr
        (fun i => (h i).verticalSlice _ _ ((gap_iff ..).mp g))

variable {atomic : Prop} {x : GridFamily ν P (m, l)} {b : GridPartition P (m, l)}

lemma admissibleGrid (h : AdmissibleGrid atomic x b) :
    AdmissibleGrid atomic (composeColumns c x) (composePacking c b) :=
  fun _ _ => (admissible_iff ..).mpr (fun _ => h ..)

lemma reflect (full : c.Full) (h : AdmissibleGrid atomic (composeColumns c x)
      (composePacking c b)) :
    AdmissibleGrid atomic x b := by
  intro i r
  obtain ⟨j, hj⟩ := full i
  exact (admissible_iff ..).mp (h j r) ⟨i, hj⟩

lemma lift (full : c.Full) (y : GridFamily ν P (n, 1))
    (ears : ∀ j, ∃ w : ColumnFiber c j → P → LabeledDiagram ν,
        (∀ i, (LabeledDiagram.plot ν).IsPlot (w i)) ∧
      ∀ p, DiskDecomposition (cellDiagram y (j, 0) p) (fun i => (Columns.disk c j i).get p) (fun i => w i p)) :
    y ∈ range (composeColumns c) := by
  choose k hk using full
  choose w hw eq using ears
  let v (i) := w (k i) ⟨i, hk i⟩
  obtain ⟨x, hx⟩ := exists_singleRow v (fun _ => hw _ _)
  refine ⟨x, singleRow_ext ?_⟩
  intro j p
  apply (decompositionAt c x j 0 p).uniq
  have e : (fun i : ColumnFiber c j => cellDiagram x (i.val, 0) p) = fun i => w j i p := by
    funext i
    rcases i with ⟨i, h⟩
    obtain rfl := c.right_unique h (hk i)
    exact hx i p
  rw [e]
  exact eq j p

lemma whole_slabCover {y : GridFamily ν P (n, l)}
    (h : AdmissibleGrid atomic y (composePacking c (GridPartition.whole P _))) (j r p) :
    SlabCover atomic (cellData y (j, r) p) (1 : LittleDisk ℝ).closedBall
      (range (fun i => (Columns.disk c j i).get p)) := by
  let s : PackedSlab P n := ⟨1, ColumnPackings.mapBar c (ColumnPackings.whole _ _)⟩
  have test := (h j r).coversSlabs p s (by rw [composePacking, GridPartition.cols_whole]; rfl)

  have e : (s.payload j).disksAt p = range (fun i => (Columns.disk c j i).get p) := by
    apply Set.ext; intro d
    simp only [s, ColumnPackings.mapBar_disksAt, ColumnPackings.whole,
        DisjointPlacements.singleton_disksAt,
      mem_singleton_iff, exists_eq_left, mul_one]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨⟨i, hi⟩, e⟩ => ⟨i, hi, e⟩⟩
  rw [e] at test
  exact test

end Columns

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
