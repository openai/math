import OAI.Geometry.Skein.CouponArray.RegularHeights

/-!
Contracting marked slots preserves the collar wires and produces admissible grids near the endpoint.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

structure SlotContraction where
  interval : LittleDisk ℝ
  center : interval.c = 0

namespace SlotContraction

lemma ext {b d : SlotContraction} (e : b.interval = d.interval) : b = d := by
  cases b; cases d; cases e; rfl

lemma center_mul (a : LittleDisk ℝ) (b : SlotContraction) : (a * b.interval).c = a.c := by
  change a.f b.interval.c = _
  rw [center, Homothety.f, smul_zero, add_zero]

instance : Mul SlotContraction :=
  ⟨fun b d => ⟨_, (center_mul b.interval d).trans b.center⟩⟩

instance : CommMonoid SlotContraction where
  one := ⟨1, rfl⟩
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  mul_assoc _ _ _ := ext (mul_assoc ..)
  mul_comm a b := ext (LittleDisk.ext (Homothety.ext
    ((a*b).center.trans (b*a).center.symm) (mul_comm a.interval.r b.interval.r)))

def smallContractions : Filter SlotContraction where
  sets := {V | ∃ b, ∀ d : SlotContraction, b * d ∈ V}
  univ_sets := ⟨1, fun _ => trivial⟩
  sets_of_superset := fun ⟨b, h⟩ s => ⟨b, fun d => s (h d)⟩
  inter_sets := by
    rintro _ _ ⟨a, h⟩ ⟨b, k⟩

    refine ⟨a*b, fun _ => ⟨?_, ?_⟩⟩
    · rw [mul_assoc]; apply h
    · rw [mul_comm a, mul_assoc]; apply k

instance : smallContractions.NeBot :=
  Filter.neBot_iff.mpr fun e =>
    have m : (∅ : Set SlotContraction) ∈ smallContractions := by rw [e]; exact mem_bot
    let ⟨_, h⟩ := m
    h 1

lemma miss (a : LittleDisk ℝ) {z : ℝ} (ne : z ≠ a.c) :
    ∀ᶠ b in smallContractions, z ∉ (a * b.interval).closedBall := by
  obtain ⟨r, p, w⟩ := exists_between (lt_min one_pos
    (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) a.pos))
  obtain ⟨q, w⟩ := lt_min_iff.mp w
  let b : SlotContraction := ⟨⟨⟨0, r, p⟩, show ‖(0 : ℝ)‖ + r ≤ 1 by simpa using q.le⟩, rfl⟩
  refine ⟨b, fun d m => ?_⟩
  have i : z ∈ (a * b.interval).closedBall :=
    LittleDisk.nest_closedBall _ d.interval (by rw [mul_assoc]; exact m)
  rw [Homothety.mem_closedBall, center_mul] at i
  exact ((lt_div_iff₀' a.pos).mp w).not_ge i

open OAI.Topology.Prism (interval fst snd)

def IsPlot {P : Topology.Prism} (f : P → SlotContraction) :=
  (LittleDisk.plot ℝ).IsPlot (SlotContraction.interval ∘ f)

lemma isPlot_const (P : Topology.Prism) (b : SlotContraction) : IsPlot (fun _ : P => b) :=
  (PlacementFamily.stationary P b.interval).pp

def path (b : SlotContraction) (t : Topology.Prism.interval) : SlotContraction :=
  ⟨AffineInterpolation.interpolatedDisk 1 b.interval (AffineInterpolation.smoothParameter t.val), by
    change AffineInterpolation.val 0 b.interval.c _ = _
    rw [center, AffineInterpolation.fixed]⟩

lemma path_zero (b : SlotContraction) : b.path 0 = 1 := by
  apply SlotContraction.ext
  change AffineInterpolation.interpolatedDisk _ _ (AffineInterpolation.smoothParameter 0) = 1
  rw [AffineInterpolation.smoothParameter_zero, AffineInterpolation.interpolatedDisk_zero]

lemma path_one (b : SlotContraction) : b.path 1 = b := by
  apply SlotContraction.ext
  change AffineInterpolation.interpolatedDisk _ _ (AffineInterpolation.smoothParameter 1) = _
  rw [AffineInterpolation.smoothParameter_one, AffineInterpolation.interpolatedDisk_one]

lemma isPlot_path (b : SlotContraction) : IsPlot b.path :=
  Topology.AffinePlot.Admissible.isPlot (hs := Topology.Prism.interval.cell)
    (g := fun t : ℝ => AffineInterpolation.interpolatedDisk 1 b.interval
        (AffineInterpolation.smoothParameter t))
    (fun _ hx => AffineInterpolation.smoothParameterIsSmoothFamily 1 _ hx
        smoothAt_id.smoothGermWithin)

variable (b d : SlotContraction) {x : BoxCoordinates}

def slot (g : Slot) : Slot :=
  ⟨g.boundaryPair, ⟨g.box.disk, g.box.strip * b.interval⟩,
    g.safe.1.trans_le (LittleDisk.nest_lo ..), (LittleDisk.nest_hi ..).trans_lt g.safe.2⟩

lemma block (g : Slot) : (b.slot g).block ⊆ g.block :=
  fun _ i => ⟨i.1, LittleDisk.nest_closedBall _ _ i.2⟩

lemma slot_one (g : Slot) : (1 : SlotContraction).slot g = g :=
  Slot.ext rfl (congrArg (BoxPlacement.mk g.box.disk) (mul_one _))

lemma slot_mul (g : Slot) : (b*d).slot g = d.slot (b.slot g) :=
  Slot.ext rfl (congrArg (BoxPlacement.mk g.box.disk) (mul_assoc ..).symm)

lemma slot_inj : Injective b.slot := by
  intro g k e
  have t := congrArg Slot.boundaryPair e
  have d := congrArg (fun g => g.box.disk) e
  have s := congrArg (fun g => g.box.strip) e
  change g.box.strip * _ = k.box.strip * _ at s
  exact Slot.ext t (congrArg₂ BoxPlacement.mk d (mul_right_cancel s))

lemma stub_side (c : BoundaryPair) (h : 1 ≤ ‖x.1‖) : Slot.verticalEnds c x = 0 := by
  unfold Slot.verticalEnds
  split
  · exact (WiredDiagram.vertical c.1).side (x := x) h
  split
  · exact (WiredDiagram.vertical c.2).side (x := x) h
  rfl

lemma collarWires_core (g : Slot) (w : g.collarWires x ≠ 0) :
    x.1 ∈ g.box.disk.openBall :=
  lt_of_not_ge fun n => w (g.box.productScale.push_eq_zero_iff.mpr (stub_side _ n))

lemma collarWires_same (g : Slot) (n : x ∉ g.block) :
    (b.slot g).collarWires x = g.collarWires x := by
  by_cases i : x.1 ∈ g.box.disk.closedBall
  · have k : x.2 ∉ g.box.strip.closedBall := fun w => n ⟨i, w⟩
    rw [Homothety.closedBall_real] at k
    by_cases l : x.2 < g.box.strip.lo
    · exact ((b.slot g).collarWires_low (l.le.trans (LittleDisk.nest_lo ..))).trans
        (g.collarWires_low l.le).symm

    · have u : g.box.strip.hi ≤ x.2 :=
        le_of_not_gt fun e => k ⟨not_lt.mp l, e.le⟩
      exact ((b.slot g).collarWires_high ((LittleDisk.nest_hi ..).trans u)).trans
        (g.collarWires_high u).symm
  · exact (show (b.slot g).collarWires x = 0 from
        by_contra fun w => i (openBall_subset_closedBall (collarWires_core (b.slot g) w))).trans
      (show g.collarWires x = 0 from by_contra fun w => i (openBall_subset_closedBall (collarWires_core _ w))).symm

def contract (v : DiagramData) : DiagramData where
  bot := v.bot
  top := v.top
  wire x :=
    if h : ∃ g ∈ v.slots, x ∈ g.block then (b.slot h.choose).collarWires x else v.wire x
  slots := b.slot '' v.slots

variable {v : DiagramData}

lemma outsideSlots (h : OutsideSlots v x) : (b.contract v).wire x = v.wire x :=
  dite_eq_right (fun ⟨g, i, w⟩ => h g i w)

lemma agrees_on_slot (s : v.Regular) {g} (hg : g ∈ v.slots) (i : x ∈ g.block) :
    (b.contract v).wire x = (b.slot g).collarWires x := by
  have h : ∃ g ∈ v.slots, x ∈ g.block := ⟨g, hg, i⟩
  exact (dite_eq_left h).trans (congrArg (fun g => (b.slot g).collarWires x)
    (s.slotFamily.sep (mem_univ (0 : ℝ)) h.choose_spec.1 hg h.choose_spec.2 i))

lemma outsideSlots_after (h : OutsideSlots v x) : OutsideSlots (b.contract v) x := by
  rintro _ ⟨g, hg, rfl⟩ i
  exact h g hg (b.block g i)

lemma agrees_of_uniqueSlot (s : v.Regular) {g} (hg : g ∈ v.slots)
    (only : ∀ k ∈ v.slots, x ∈ k.block → k = g)
    (e : v.wire x = g.collarWires x) :
    (b.contract v).wire x = (b.slot g).collarWires x := by
  by_cases i : x ∈ g.block
  · exact b.agrees_on_slot s hg i
  · rw [b.outsideSlots (fun k hk a => i ((only k hk a) ▸ a)), e, b.collarWires_same g i]

lemma outsideSlots_or_hit (v : DiagramData) (x : BoxCoordinates) :
    OutsideSlots v x ∨ ∃ g ∈ v.slots, x ∈ g.block :=
  or_iff_not_imp_right.mpr fun n g hg i => n ⟨g, hg, i⟩

lemma contract_one (s : v.Regular) : (1 : SlotContraction).contract v = v := by
  refine DiagramData.ext rfl rfl (funext ?_) ?_
  · intro x
    rcases outsideSlots_or_hit v x with h|⟨g,hg,i⟩
    · exact outsideSlots _ h
    · rw [agrees_on_slot _ s hg i, slot_one]
      exact ((WiredDiagram.collar ⟨_, s⟩ hg i).self_of_nhds).symm
  · change (1 : SlotContraction).slot '' v.slots = _
    rw [show (1 : SlotContraction).slot = id from funext slot_one, image_id]

lemma contract_mul_aux (s : v.Regular) (s' : (b.contract v).Regular) :
    (b*d).contract v = d.contract (b.contract v) := by
  refine DiagramData.ext rfl rfl (funext ?_) ?_
  · intro x
    rcases outsideSlots_or_hit v x with h|⟨g,hg,i⟩
    · rw [outsideSlots _ h, d.outsideSlots (b.outsideSlots_after h), b.outsideSlots h]
    · rw [agrees_on_slot _ s hg i, slot_mul]
      refine (d.agrees_of_uniqueSlot s' ⟨g, hg, rfl⟩ ?_ (b.agrees_on_slot s hg i)).symm
      rintro _ ⟨k, hk, rfl⟩ a
      exact congrArg _ (s.slotFamily.sep (mem_univ (0 : ℝ)) hk hg (b.block _ a) i)
  · change (b*d).slot '' _ = d.slot '' b.slot '' _
    rw [show (b*d).slot = d.slot ∘ b.slot from funext (slot_mul b d), image_comp]

end SlotContraction

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

/-! `SlotContraction` action is `IsPlot`. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

namespace SlotContraction

variable {x : BoxCoordinates}

lemma stub_nice (c : BoundaryPair) (n : ¬ (‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1)) :
    RegularFrameAt smoothBox (Slot.verticalEnds c) x := by
  by_cases l : x.2 < -1
  · refine (c.1.regular_vertical x).congr ?_
    filter_upwards [(continuous_snd.tendsto x) (gt_mem_nhds l)]
    exact fun _ i => (ite_eq_left (le_of_lt i)).symm
  by_cases u : 1 < x.2
  · refine (c.2.regular_vertical x).congr ?_
    filter_upwards [(continuous_snd.tendsto x) (lt_mem_nhds u)] with y i
    change BoxCoordinates at y
    change 1 < y.2 at i
    rw [Slot.verticalEnds, ite_eq_right (by linarith), ite_eq_left i.le]
  have g : 1 < ‖x.1‖ :=
    lt_of_not_ge fun e => n ⟨e, abs_le.mpr ⟨not_lt.mp l, not_lt.mp u⟩⟩
  refine regularFrameAt_zero.congr ?_
  filter_upwards [(continuous_fst.norm.tendsto x) (lt_mem_nhds g)]
  exact fun _ i => (stub_side c (le_of_lt i)).symm

section
variable {m : ℕ} {T : OpenManifold m} {s : Set T.X} {p : T.X}

lemma collarWires_nice {f} (h : Slot.IsFamily T s f) (hp : p ∈ s) (n : x ∉ (f p).block) :
    RegularFamilyAt T smoothBox s (Slot.collarWires ∘ f) (p, x) := by
  apply (h.2 _ hp).regular (t := fun q => Slot.verticalEnds (f q).boundaryPair) hp
  refine (stub_nice (x := (f p).box.productScale⁻¹.f x) (f p).boundaryPair n).family.congr ?_
  filter_upwards [self_mem_nhdsWithin] with r m
  rw [h.1 p hp r.1 m]

def SmoothFamily (T : OpenManifold m) (s : Set T.X) (f : T.X → SlotContraction) :=
  ∀ p ∈ s, Homothety.SmoothFamilyAt T (fun q => (f q).interval.toHomothety) s p

variable {f : T.X → SlotContraction}

lemma slotFamily (a : SmoothFamily T s f) {g} (h : Slot.IsFamily T s g) :
    Slot.IsFamily T s (fun q => (f q).slot (g q)) :=
  ⟨h.1, fun p hp => ⟨(h.2 p hp).horizontal, (h.2 p hp).vertical.mul (a p hp)⟩⟩

lemma slotSetFamily (a : SmoothFamily T s f) {G} (h : Diagram.SlotFamily T s G) :
    Diagram.SlotFamily T s (fun q => (f q).slot '' G q) := by
  obtain ⟨_, _, fin, u, e, b⟩ := h
  refine ⟨_, _, fin, fun i => slotFamily a (u i), ?_,
    fun _ hp _ _ _ l r => b _ hp _ _ _ (block _ _ l) (block _ _ r)⟩
  intro q hq
  dsimp only
  rw [← e q hq, ← range_comp]; rfl

lemma local_slot {G} (r : Diagram.SlotFamily T s G) (hp : p ∈ s)
    {g} (hg : g ∈ G p) (i : x ∈ g.block) :
    ∃ k, Slot.IsFamily T s k ∧ (∀ q ∈ s, k q ∈ G q) ∧ k p = g ∧
      ∀ᶠ z in fiberNhds s (p, x), ∀ a ∈ G z.1, z.2 ∈ a.block → a = k z.1 := by
  obtain ⟨I, h, _, u, e, b⟩ := r
  obtain ⟨k, rfl⟩ := (e p hp).symm.subset hg
  refine ⟨_, u k, fun _ m => (e _ m).subset ⟨k, rfl⟩, rfl, ?_⟩
  have w (j) : ∀ᶠ z in fiberNhds s (p, x), z.2 ∈ (h j z.1).block → j = k := by
    by_cases t : j = k
    · exact .of_forall fun _ _ => t
    · exact (((u j).2 _ hp).vanishesOutside hp (fun a => t (b p hp j k x a i))).mono
        fun _ n m => (n m).elim
  filter_upwards [eventually_all.mpr w, self_mem_nhdsWithin] with z v m g a l
  obtain ⟨j, rfl⟩ := (e z.1 m).symm.subset a
  rw [v j l]

variable {v : T.X → DiagramData}

lemma updated_profile (w : DiagramData.IsRegularFamily T s v) (f : T.X → SlotContraction)
    (hp : p ∈ s)
    {k} (run : Slot.IsFamily T s k) (mem : ∀ q ∈ s, k q ∈ (v q).slots)
    (i : x ∈ (k p).block)
    (u : ∀ᶠ z in fiberNhds s (p, x), ∀ a ∈ (v z.1).slots, z.2 ∈ a.block → a = k z.1) :
    ∀ᶠ z in fiberNhds s (p, x), ((f z.1).contract (v z.1)).wire z.2 =
      ((f z.1).slot (k z.1)).collarWires z.2 := by
  filter_upwards [self_mem_nhdsWithin, u, (w.regularAt p hp x).germ hp run mem i]
  exact fun _ m e h => agrees_of_uniqueSlot _ (w.good m) (mem _ m) e h

lemma regularAt (w : DiagramData.IsRegularFamily T s v) (a : SmoothFamily T s f) (hp : p ∈ s)
    (x : BoxCoordinates) :
    Diagram.RegularAt T s (fun q => ((f q).contract (v q)).wire)
      (fun q => ((f q).contract (v q)).slots) p x := by
  rcases outsideSlots_or_hit (v p) x with h|⟨g,hg,i⟩
  · have c := w.slotFamily.vanishesOutside hp h
    exact RegularAt.clear (c.mono fun _ e => outsideSlots_after _ e)
      (((w.regularAt p hp x).regular h).congr (c.mono fun _ e => (outsideSlots _ e).symm))
  · obtain ⟨k, r, m, rfl, u⟩ := local_slot w.slotFamily hp hg i
    have eq := updated_profile w f hp r m i u
    refine ⟨fun c =>
      (collarWires_nice (slotFamily a r) hp (c _ ⟨_, hg, rfl⟩)).congr
        (eq.mono fun _ => Eq.symm), ?_⟩
    filter_upwards [tendsto_leftProjection.eventually u, tendsto_rightProjection.eventually eq]
    rintro z h b _ ⟨g, l, rfl⟩ i
    rw [h g l (block _ _ i)]
    exact b

lemma side_zero {u : DiagramData} (w : u.Regular) (b : SlotContraction) (hx : 1 ≤ ‖x.1‖) :
    (b.contract u).wire x = 0 := by
  rcases outsideSlots_or_hit u x with h|⟨g,hg,i⟩
  · rw [outsideSlots _ h]; exact (WiredDiagram.mk _ w).side (x := x) hx
  · rw [agrees_on_slot _ w hg i]
    exact by_contra fun n => hx.not_gt (LittleDisk.fits_openBall _ (collarWires_core _ n))

lemma isRegularFamily (w : DiagramData.IsRegularFamily T s v) (a : SmoothFamily T s f) :
    DiagramData.IsRegularFamily T s (fun q => (f q).contract (v q)) := by
  have r := slotSetFamily a w.slotFamily
  refine ⟨w.bot, w.top, r, fun _ h => regularAt w a h,
    fun _ h x hx => (regularAt w a h x).vanishesOutside h r (side_zero (w.good h) _ hx), ?_, ?_⟩
  · intro p hp x hx
    filter_upwards [w.slotFamily.vanishesOutside hp (x := x)
      (avoidsSlots_end _ (fun z => z.1.not_ge hx)).outsideSlots, w.low p hp x hx]
    exact fun _ c h => (outsideSlots _ c).trans h
  · intro p hp x hx
    filter_upwards [w.slotFamily.vanishesOutside hp (x := x)
      (avoidsSlots_end _ (fun z => z.2.not_ge hx)).outsideSlots, w.high p hp x hx]
    exact fun _ c h => (outsideSlots _ c).trans h

end

lemma regular (b : SlotContraction) {v : DiagramData} (w : v.Regular) :
    (b.contract v).Regular :=
  isRegularFamily w (f := fun _ => b) (fun _ _ => Homothety.smoothFamilyAt_const _)

lemma contract_mul (b d : SlotContraction) {v : DiagramData} (w : v.Regular) :
    (b*d).contract v = d.contract (b.contract v) :=
  contract_mul_aux b d w (b.regular w)

lemma updated_collarWires (b : SlotContraction) {v : DiagramData} (w : v.Regular)
    {g} (hg : g ∈ v.slots) (i : x ∈ g.block) :
    (b.contract v).wire =ᶠ[𝓝 x] (b.slot g).collarWires := by
  obtain ⟨_, r, m, rfl, u⟩ := local_slot w.slotFamily (mem_univ (0 : ℝ)) hg i
  exact (tendsto_prodMk (mem_univ (0 : ℝ))).eventually (updated_profile w
      (fun _ => b) trivial r m i u)

variable {P : Topology.Prism} {f : P → SlotContraction}

lemma diagramFamily (a : IsPlot f) {v} (s : DiagramFamily v) :
    DiagramFamily (fun p => (f p).contract (v p)) := by
  filter_upwards [Continuity.isPlot_disk_iff.mp a, s]
  exact fun q m w => isRegularFamily w (f := f ∘ q.r) m

variable {K : Type} {ν : K → BoundaryPair}

def tile (b : SlotContraction) (v : LabeledDiagram ν) : LabeledDiagram ν where
  toDiagramData := b.contract v.toDiagramData
  regularData := b.regular v.regularData
  slotsOfLabel i := b.slot '' v.slotsOfLabel i
  mem_slots_iff _ := by
    constructor
    · rintro ⟨t, h, e⟩
      obtain ⟨i, r⟩ := (v.mem_slots_iff t).mp h
      exact ⟨i, _, r, e⟩
    · rintro ⟨i, _, a, e⟩
      exact ⟨_, v.sub i a, e⟩
  slot_boundary := by rintro _ _ ⟨g,h,rfl⟩; exact v.slot_boundary (g := g) h
  label_unique := by
    rintro _ _ _ ⟨_, h, rfl⟩ ⟨_, a, e⟩
    obtain rfl := b.slot_inj e
    exact v.label_unique h a

lemma tile_one (v : LabeledDiagram ν) : (1 : SlotContraction).tile v = v := by
  refine LabeledDiagram.ext (WiredDiagram.ext (contract_one v.regularData)) (funext fun i => ?_)
  change (1 : SlotContraction).slot '' v.slotsOfLabel i = _
  rw [show (1 : SlotContraction).slot = id from funext slot_one, image_id]

lemma valid (a : IsPlot f) {v} (s : (LabeledDiagram.plot ν).IsPlot v) :
    (LabeledDiagram.plot ν).IsPlot (fun p => (f p).tile (v p)) := by
  rw [tile_cover] at s ⊢
  filter_upwards [Continuity.isPlot_disk_iff.mp a, s]
  exact fun q m w => ⟨isRegularFamily w.isRegularFamily (f := f ∘ q.r) m,
    fun i => slotSetFamily (f := f ∘ q.r) m (w.slotsOfLabel i)⟩

end SlotContraction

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

namespace SlotContraction
variable {atomic : Prop} (b : SlotContraction)
variable {x : BoxCoordinates} {z : ℝ}

section
variable {v : DiagramData}

lemma vacant (e : v.slots = ∅) : (b.contract v).slots = ∅ :=
  show b.slot '' v.slots = ∅ by rw [e,image_empty]

lemma avoidsSlots (h : AvoidsSlots v z) : AvoidsSlots (b.contract v) z := by
  rintro _ ⟨g, hg, rfl⟩ i
  exact h g hg (LittleDisk.nest_closedBall _ b.interval i)

lemma regularHeight (s : v.Regular) (h : RegularHeight v z) : RegularHeight (b.contract v) z := by
  intro y
  rcases outsideSlots_or_hit v (y,z) with c|⟨g,hg,i⟩
  · exact (h y).congr (b.outsideSlots c).symm
  · exact (collarWires_transverseAt _).congr (b.agrees_on_slot s hg i).symm

lemma finiteSlices (s : v.Regular) (h : FiniteSlices v) : FiniteSlices (b.contract v) := by
  intro x
  rcases outsideSlots_or_hit v x with c|⟨g,hg,i⟩
  · refine (h x).congr ?_
    filter_upwards [(tendsto_prodMk (mem_univ (0 : ℝ))).eventually
      (s.slotFamily.vanishesOutside (mem_univ (0 : ℝ)) c)]
    exact fun _ k => (b.outsideSlots k).symm
  · exact (collarWires_finiteSlices _).congr (b.updated_collarWires s hg i).symm

lemma slabCover (s : v.Regular) (e : atomic → v.slots = ∅)
    {D : Set (LittleDisk Diagram.Plane)} (sep : D.Pairwise
        (fun d d' => Disjoint d.closedBall d'.closedBall))
    {V} (h : SlabCover atomic v V D) :
    SlabCover atomic (b.contract v) V D := by
  have old : intersectingSlots (b.contract v) V ⊆ b.slot '' intersectingSlots v V := by
    rintro _ ⟨⟨g, hg, rfl⟩, z, m, i⟩
    exact ⟨g, ⟨hg, z, m, LittleDisk.nest_closedBall _ _ i⟩, rfl⟩
  constructor
  · intro z mz y w
    rcases outsideSlots_or_hit v (y,z) with c|⟨g,hg,i⟩
    · rw [b.outsideSlots c] at w
      exact h.cover z mz y w
    · rw [b.agrees_on_slot s hg i] at w
      have r := collarWires_core (b.slot g) w
      exact ⟨_, h.owns g ⟨hg, z, mz, i.2⟩, r⟩
  · intro a ma
    obtain ⟨g, m, rfl⟩ := old ma
    exact h.owns g m
  · intro a ma d md eq
    obtain ⟨g, m, rfl⟩ := old ma
    obtain ⟨k, r, rfl⟩ := old md
    rw [h.inj m r eq]
  · intro a ma x mx
    obtain ⟨g, m, rfl⟩ := old ma
    refine b.agrees_of_uniqueSlot s m.1 ?_ (h.collarWires g m mx)
    intro k nk i
    have l : k ∈ intersectingSlots v V := ⟨nk, x.2, mx.2, i.2⟩
    exact h.inj l m (by_contra fun n =>
      disjoint_left.mp (sep (h.owns k l) (h.owns g m) n) i.1 mx.1)

  · intro a
    have k : (b.contract v).wire = v.wire := funext fun _ => b.outsideSlots (by
      intro g mg; rw [e a] at mg; exact mg.elim)
    rw [k]
    exact h.hasInjectiveProjection a

end

variable {P : Topology.Prism} {v : P → DiagramData}

lemma verticalSlice (f : P → SlotContraction) (s : DiagramFamily v) {p}
    (r : AvoidsSlots (v p) z) (h : VerticalSlice v p z) :
    VerticalSlice (fun q => (f q).contract (v q)) p z := by
  intro y
  apply (h y).copy
  filter_upwards [s.slotMembership.off (r.outsideSlots (x := (y, z)))]
  exact fun _ k => outsideSlots _ k

lemma admissibleOffCuts (f : P → SlotContraction) (s : DiagramFamily v)
    (e : ∀ p, atomic → (v p).slots = ∅)
    {m} {i : Fin m} {c} (h : AdmissibleOffCuts atomic i v c) :
    AdmissibleOffCuts atomic i (fun p => (f p).contract (v p)) c :=
  ⟨h.cutsAreEndpoints,
    fun p r mr => slabCover _ (s.good p) (e p) (DisjointPlacements.disksAt_pairwise ..)
      (h.coversSlabs p r mr),
    fun p z g => avoidsSlots _ (h.avoidsSlots p z g),
    fun p z g => regularHeight _ (s.good p) (h.regularHeight p z g),
    fun p z g n => verticalSlice f s (h.avoidsSlots p z g) (h.verticalSlice p z g n)⟩

end SlotContraction

def ContractibleCriterion (atomic : Prop) : GridCriterion where
  base := FiniteSlices
  test i v c := ∃ b : SlotContraction, AdmissibleOffCuts atomic i (b.contract ∘ v) c
  pull f _ _ _ _ := fun ⟨b, h⟩ => ⟨b, h.pull f⟩

namespace ContractibleCriterion
variable {atomic : Prop} {P : Topology.Prism} {m n : ℕ} {i : Fin m} {c : MarkedSubdivision P m}
variable {v : P → DiagramData}

lemma eventually_admissible (s : DiagramFamily v) (e : ∀ p, atomic → (v p).slots = ∅)
    (h : (ContractibleCriterion atomic).test i v c) :
    ∀ᶠ b in SlotContraction.smallContractions, AdmissibleOffCuts atomic i (b.contract ∘ v) c := by
  obtain ⟨a, g⟩ := h
  refine ⟨a, fun b => ?_⟩
  change AdmissibleOffCuts _ _ ((a*b).contract ∘ v) c
  rw [show (a*b).contract ∘ v = b.contract ∘ a.contract ∘ v from
    funext fun p => a.contract_mul b (s.good p)]
  exact SlotContraction.admissibleOffCuts (fun _ => b) (SlotContraction.diagramFamily
      (SlotContraction.isPlot_const _ a) s)
    (fun p m => a.vacant (e p m)) g

lemma of_contraction (s : DiagramFamily v) (e : ∀ p, atomic → (v p).slots = ∅)
    (f : P → SlotContraction) (h : (ContractibleCriterion atomic).test i v c) :
    (ContractibleCriterion atomic).test i (fun p => (f p).contract (v p)) c := by
  obtain ⟨a, g⟩ := h
  refine ⟨a, ?_⟩

  have eq : a.contract ∘ (fun p => (f p).contract (v p)) =
      (fun p => (f p).contract (a.contract (v p))) := by
    funext p
    change a.contract ((f p).contract (v p)) = _
    rw [← SlotContraction.contract_mul _ _ (s.good p), mul_comm, SlotContraction.contract_mul _ _
        (s.good p)]
  rw [eq]
  exact SlotContraction.admissibleOffCuts f (SlotContraction.diagramFamily
      (SlotContraction.isPlot_const _ a) s)
    (fun p m => a.vacant (e p m)) g

open GridCriterion
open OAI.Topology.Prism (interval fst snd pair piecewiseLinear)
variable {K : Type} {ν : K → BoundaryPair}

lemma vacant (e : IsEmpty K) (t : LabeledDiagram ν) : t.slots = ∅ :=
  eq_empty_of_forall_notMem fun g m =>
    let ⟨k, _⟩ := (t.mem_slots_iff g).mp m
    e.false k

def homotopy (p : TestFamily ν m n) (b : SlotContraction) : Homotopy p where
  diagrams x := (b.path (snd _ _ x)).tile (p.diagrams (fst _ _ x))
  isPlot := SlotContraction.valid (f := b.path ∘ (snd _ _))
    (Topology.AffinePlot.IsPlot.reindex b.isPlot_path (piecewiseLinear _))
    (p.isPlot.reindex (piecewiseLinear (fst ..)))
  start q := by
    change (b.path 0).tile (p.diagrams q) = _
    rw [SlotContraction.path_zero, SlotContraction.tile_one]
  bot _ := rfl
  top _ := rfl

lemma eventually_resolves (e : atomic → IsEmpty K)
    (p : TestFamily ν m n) (g : (ContractibleCriterion atomic).HoldsOn p) :
    ∀ᶠ b in SlotContraction.smallContractions, (ContractibleCriterion atomic).HoldsOn
      (homotopy p b).path ∧
      (MarkedCriterion atomic).HoldsOn (homotopy p b).endpoint ∧
      ((MarkedCriterion atomic).HoldsOn p → (MarkedCriterion atomic).HoldsOn
          (homotopy p b).path) := by
  have s : DiagramFamily (diagramData p.diagrams) := (tile_iff.mp p.isPlot).1
  let π := fst p.parameters Topology.Prism.interval
  filter_upwards [eventually_all.mpr fun k =>
    eventually_admissible s (fun q a => vacant (e a) (p.diagrams q)) (g.2 k)] with b t

  let f := b.path ∘ (snd p.parameters Topology.Prism.interval)
  have pf (x) : FiniteSlices (diagramData (homotopy p b).path.diagrams x) :=
    (f x).finiteSlices (s.good (π x)) (g.1 (π x))
  have eq : diagramData (homotopy p b).endpoint.diagrams = b.contract ∘ diagramData p.diagrams := by
    funext q
    change (b.path 1).contract (diagramData p.diagrams q) = b.contract (diagramData p.diagrams q)
    rw [SlotContraction.path_one]
  refine ⟨⟨pf, fun k =>
      of_contraction (s.pull π) (fun q a => vacant (e a) (p.diagrams (π q))) f
        ((ContractibleCriterion atomic).pull π (g.2 k))⟩,
    ⟨fun q => pf (pair q 1), fun k => ?_⟩,
    fun h => ⟨pf, fun k =>
      SlotContraction.admissibleOffCuts f (s.pull π) (fun q a => vacant (e a) (p.diagrams (π q)))
        ((MarkedCriterion atomic).pull π (h.2 k))⟩⟩
  rw [eq]
  exact t k

lemma ofMarkedCriterion (e : atomic → IsEmpty K) :
    Change (MarkedCriterion atomic) (ContractibleCriterion atomic) ν where
  base _ := id
  test _ t _ _ _ h :=
    ⟨1, by
      rw [show (1 : SlotContraction).contract ∘ diagramData t = diagramData t from
        funext fun p => SlotContraction.contract_one (t p).regularData]
      exact h⟩
  exists_homotopies p h := by
    obtain ⟨b, k⟩ := (eventually_all.mpr fun i => eventually_resolves e (p i) (h i)).exists
    exact ⟨fun i => homotopy (p i) b,
      fun i => (k i).1, fun i => (k i).2.1, fun i => (k i).2.2,
      fun _ _ _ _ t eq _ => congrArg (b.path t).tile eq⟩

end ContractibleCriterion

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
