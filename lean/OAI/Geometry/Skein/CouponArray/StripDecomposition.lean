import OAI.Geometry.Skein.CouponArray.GeneratorSlots

/-!
Restricting a diagram to collared strips recovers the rows of its subdivision.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein

open Diagram

namespace Rows
variable {P : Topology.Prism} {K : Type} {ν : K → BoundaryPair} {m l n : ℕ}
variable (g : VerticalBar (Height P) l n)

abbrev start (j : Fin n) := g.vertex j.castSucc

abbrev stop (j : Fin n) := g.vertex j.succ

lemma le (j : Fin n) : start g j ≤ stop g j := g.mono (Nat.le_succ _)

lemma hit (u j) : g.hit u j ↔ span (start g j) (stop g j) u := g.span u j

abbrev zone (u : Fin l) (p : P) := (g.eval p).zone u

abbrev zoning (p : P) : HeightIntervals l := (g.eval p).zone

abbrev window (p : P) (j : Fin n) (a : Vertex l) :=
  HeightIntervals.Window (zoning g p) (start g j) (stop g j) a a

lemma ordered (p : P) (j) : HeightIntervals.Ordered (zoning g p) (start g j) (stop g j) :=
  (g.eval p).ordered j

lemma zoneIsPlot (u) : (LittleDisk.plot ℝ).IsPlot (zone g u) := by
  rw [show zone g u = (g.zone u).get by funext p; exact Incidence.eval_zone ..]
  exact (g.zone u).pp

abbrev rect (u : Fin l) (p : P) := heightPlacement (zone g u p)

lemma zone_eq {u j} (h : g.hit u j) (p) :
    zone g u p = (g.put h).get p :=
  Incidence.mapAlgebra (f := (g.eval p).toIncidence) h

lemma rectIsPlot (u) : BoxPlacement.plot.IsPlot (rect g u) :=
  BoxPlacement.valid.mpr ⟨(1 : Disk P).pp, zoneIsPlot ..⟩

lemma labels_iff (x : GridFamily ν P (m, l)) (i j p k a) :
    a ∈ (cellDiagram (composeRows g x) (i, j) p).slotsOfLabel k ↔
      ∃ u, g.hit u j ∧ ∃ b ∈ (cellDiagram x (i, u) p).slotsOfLabel k,
        Slot.put (rect g u p) b = a := by
  rw [labels]
  apply exists_congr; intro u
  rw [← exists_prop]
  apply exists_congr; intro h
  rw [← zone_eq]

lemma mem_cellData_slots_iff (x : GridFamily ν P (m, l)) (i j p a) :
    a ∈ (cellData (composeRows g x) (i, j) p).slots ↔
      ∃ u, g.hit u j ∧ ∃ b ∈ (cellData x (i, u) p).slots,
        Slot.put (rect g u p) b = a := by
  unfold cellData; rw [slotMembership]
  apply exists_congr; intro u
  rw [← exists_prop]
  apply exists_congr; intro h
  rw [← zone_eq]

variable (x : GridFamily ν P (m, l)) (i : Fin m)

abbrev placedColumn (p : P) :=
  (g.eval p).tower ((x.get p).diagramGrid.column i)

lemma stack (j) (p : P) :
    cellData (composeRows g x) (i, j) p =
      (placedColumn g x i p).stack (start g j) (stop g j) :=
  congrArg WiredDiagram.toDiagramData ((x.get p).rows_wiredDiagram (g.eval p) i j)

lemma placedColumn_isFamily :
    ∀ᶠ q in Cylinder.plotFilter P.s, PlacedColumn.IsFamily q.P q.s (placedColumn g x i ∘ q.r) := by
  filter_upwards [
    eventually_all.mpr (fun j => (DiskConfig.cover_iff P.cell).mp (x.vertexLabelIsPlot i j)),
    eventually_all.mpr (fun j => thread_diagramFamily x (i, j)),
    eventually_all.mpr (fun u => Continuity.isPlot_disk_iff.mp (zoneIsPlot g u))]
  exact fun _ h k m => ⟨h, k, m⟩

lemma at_gap {p : P} {j a} {y : BoxCoordinates} (w : window g p j a y.2) :
    ∀ᶠ z in 𝓝 (p, y), (cellData (composeRows g x) (i, j) z.1).wire z.2 =
      straight (vertexConfig x i a z.1).frame z.2 := by
  rw [show cellData (composeRows g x) (i, j) = _ from funext (stack g x i j)]
  apply DiskDensity.plotFilter_near
  filter_upwards [placedColumn_isFamily g x i] with q h s hs e
  subst p
  exact (h.gap (x := y) hs w).mono fun _ r => r.1

lemma at_strip {p : P} {j u} {y : BoxCoordinates} (h : g.hit u j)
    (m : y.2 ∈ (zone g u p).closedBall) :
    ∀ᶠ z in 𝓝 (p, y), (cellData (composeRows g x) (i, j) z.1).wire z.2 =
      (rect g u z.1).productScale.push (cellData x (i, u) z.1).wire z.2 := by
  rw [Homothety.closedBall_real] at m
  rw [show cellData (composeRows g x) (i, j) = _ from funext (stack g x i j)]
  apply DiskDensity.plotFilter_near
  filter_upwards [placedColumn_isFamily g x i] with q r s hs e
  subst p
  exact (r.inside (x := y) hs (ordered ..) ((hit ..).mp h) m).mono fun _ t => t.1

lemma separated {u v j} (h : g.hit u j) (k : g.hit v j) {p z}
    (a : z ∈ (zone g u p).closedBall) (b : z ∈ (zone g v p).openBall) : u = v := by
  rw [hit] at h k
  by_contra n
  have d : SeparatePlacements (zone g u p) (zone g v p) :=
    (lt_or_gt_of_ne n).imp (ordered g p j h k) (ordered g p j k h)
  exact away_gap d a b

lemma strip_put {u p} {b : Slot} {z}
    (h : z ∈ (Slot.put (rect g u p) b).box.strip.closedBall) :
    z ∈ (zone g u p).openBall := by
  let y := (Slot.put (rect g u p) b).box.disk.c
  rw [Homothety.openBall_real]
  exact b.height_put (x := (y, z)) (rect g u p) ⟨Homothety.center _, h⟩

lemma boxRestriction {u j} (h : g.hit u j) (p) :
    BoxRestriction (cellDiagram (composeRows g x) (i, j) p) (rect g u p)
      (cellDiagram x (i, u) p) := by
  refine ⟨fun y hy => (at_strip g x i (y := y) h hy.2).self_of_nhds, ?_⟩
  intro a k
  rw [labels_iff]
  refine ⟨?_, fun t => ⟨u, h, a, t, rfl⟩⟩
  rintro ⟨v, l, b, hb, e⟩
  have d := (Slot.put (rect g u p) a).box.strip.center
  obtain rfl := separated g h l (openBall_subset_closedBall (strip_put g d))
    (strip_put g (b := b) (by rw [e]; exact d))
  exact Slot.put_inj _ e ▸ hb

lemma inj (full : g.Full) :
    Injective (composeRows g : GridFamily ν P (m, l) → _) := by
  intro x y e
  have k (i : Fin m) (u : Fin l) (p) : cellDiagram x (i, u) p = cellDiagram y (i, u) p := by
    obtain ⟨j, h⟩ := full u
    exact (boxRestriction g x i h p).uniq (by rw [e]; exact boxRestriction g y i h p)
  refine film_ext ?_ (fun r => k r.1 r.2)
  intro i a p
  induction a using Fin.cases with
  | zero =>
      have h := ((g.full_iff).mp full).1
      rw [← h, ← stars g x i 0 p, ← stars g y i 0 p, e]
  | succ u =>
      rw [← track_top x (i, u), ← track_top y (i, u), k]

end Rows

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein

open Diagram

namespace Rows
variable {P : Topology.Prism} {K : Type} {ν : K → BoundaryPair} {m l n : ℕ}
variable (g : VerticalBar (Height P) l n)

def Outer (j : Fin n) (p : P) (z : ℝ) :=
  ∀ u, g.hit u j → z ∉ (zone g u p).openBall

variable {j : Fin n} {u : Fin l} {p : P} {z : ℝ}

lemma cover (o : Outer g j p z) :
    ∃ a, window g p j a z := by
  rcases (ordered g p j).locate (le g j) z with h|⟨u,h,k⟩
  · exact h
  · exact (o u ((hit ..).mpr h) (by rw [Homothety.openBall_real]; exact k)).elim

lemma placedLabels (b : GridPartition P (m, l)) (j s) :
    s ∈ (composePartition g b j).labels ↔
      ∃ u, ∃ h : g.hit u j, ∃ r ∈ (b u).labels, PackedSlab.shiftHeight (g.put h) r = s :=
  GridPartition.rows_labels ..

lemma base (h : g.hit u j) (r : PackedSlab P m) (p) :
    (PackedSlab.shiftHeight (g.put h) r).base.get p =
      zone g u p * r.base.get p := by
  rw [zone_eq g h]; rfl

lemma gap_outer (b : GridPartition P (m, l)) (o : Outer g j p z) :
    Gap (composePartition g b j) p z := by
  intro r hr
  obtain ⟨u, h, r, _, rfl⟩ := (placedLabels ..).mp hr
  rw [base]
  exact fun k => o u h (LittleDisk.nest_openBall _ _ k)

abbrev back (u : Fin l) (p : P) (z : ℝ) :=
  (zone g u p).toHomothety⁻¹.f z

lemma gap_strip (b : GridPartition P (m, l)) (h : g.hit u j)
    (hz : z ∈ (zone g u p).closedBall) :
    Gap (composePartition g b j) p z ↔ Gap (b u) p (back g u p z) := by
  constructor
  · intro k r hr
    have t := k _ ((placedLabels ..).mpr ⟨u, h, r, hr, rfl⟩)
    rw [base, LittleDisk.openBall_mul] at t
    exact t
  · intro k s hs
    obtain ⟨v, h', r, hr, rfl⟩ := (placedLabels ..).mp hs
    rw [base]
    intro e
    obtain rfl := separated g h h' hz (LittleDisk.nest_openBall _ _ e)
    exact k _ hr ((LittleDisk.openBall_mul ..).mp e)

variable (x : GridFamily ν P (m, l)) (i : Fin m)

lemma avoidsSlots_outer (h : Outer g j p z) :
    AvoidsSlots (cellData (composeRows g x) (i, j) p) z := by
  intro a ha
  obtain ⟨u, k, b, _, rfl⟩ := (mem_cellData_slots_iff ..).mp ha
  exact fun e => h _ k (strip_put g e)

lemma verticalSlice_outer (h : Outer g j p z) :
    VerticalSlice (cellData (composeRows g x) (i, j)) p z :=
  let ⟨a, w⟩ := cover _ h
  fun y => ⟨fun p => (vertexConfig x i a p).frame, at_gap g x i (y := (y, z)) w⟩

lemma height (b : Slot) :
    z ∈ (Slot.put (rect g u p) b).box.strip.closedBall ↔
    back g u p z ∈ b.box.strip.closedBall :=
  LittleDisk.closedBall_mul ..

lemma avoidsSlots_strip (h : g.hit u j) (hz : z ∈ (zone g u p).closedBall) :
    AvoidsSlots (cellData (composeRows g x) (i, j) p) z ↔ AvoidsSlots (cellData x (i, u) p)
      (back g u p z) := by
  constructor
  · exact fun k b hb l => k _ ((mem_cellData_slots_iff ..).mpr ⟨u, h, b, hb, rfl⟩) ((height ..).mpr l)
  · intro k a ha l
    obtain ⟨v, h', b, hb, rfl⟩ := (mem_cellData_slots_iff ..).mp ha
    obtain rfl := separated g h h' hz (strip_put g l)
    exact k b hb ((height ..).mp l)

lemma verticalSlice_strip (h : g.hit u j) (hz : z ∈ (zone g u p).closedBall) :
    VerticalSlice (cellData (composeRows g x) (i, j)) p z ↔ VerticalSlice (cellData x (i, u)) p
      (back g u p z) := by
  apply forall_congr'; intro y
  have ct : Continuous (fun q => (rect g u q).productScale) :=
    Continuity.warp.comp (Continuity.rect (rectIsPlot ..))
  rw [← show (rect g u p).productScale⁻¹.f (y, z) = (y, back g u p z)
      from Prod.ext (heightPlacement.fst ..) rfl]
  refine Iff.trans ?_ (LocallyVertical.push_iff ct)
  have e := at_strip g x i (y := (y, z)) h hz
  exact ⟨fun k => k.copy (e.mono fun _ => Eq.symm), fun k => k.copy e⟩

lemma slabDecomposition (h : g.hit u j) (p : P) (a : LittleDisk ℝ)
    (C : Set (LittleDisk Diagram.Plane)) :
    SlabDecomposition (cellData (composeRows g x) (i, j) p) (zone g u p * a).closedBall C
      (fun _ : Unit => cellData x (i, u) p) a.closedBall
      (fun _ => C) (fun _ => rect g u p) := by
  constructor
  · exact fun _ z y w => lt_of_not_ge fun e =>
      w ((cellDiagram x (i, u) p).side (x := (y, z)) e)
  · exact fun _ _ => body_bundle ..
  · exact fun _ _ ne => (ne rfl).elim
  · simp only [show (rect g u p).disk = 1 from rfl, one_mul]
    exact fun d => ⟨fun hd => ⟨(), d, hd, rfl⟩, by rintro ⟨_, c, hc, rfl⟩; exact hc⟩
  · intro d
    constructor
    · rintro ⟨hd, z, hz, k⟩
      obtain ⟨v, h', b, hb, rfl⟩ := (mem_cellData_slots_iff ..).mp hd
      obtain rfl := separated g h h' (LittleDisk.nest_closedBall _ _ hz) (strip_put g k)
      exact ⟨(), b, ⟨hb, _, (LittleDisk.closedBall_mul ..).mp hz, (height ..).mp k⟩, rfl⟩
    · rintro ⟨_, b, ⟨hb, z, hz, k⟩, rfl⟩
      exact ⟨(mem_cellData_slots_iff ..).mpr ⟨u, h, b, hb, rfl⟩, _, (body_bundle ..).mpr hz,
        (body_bundle ..).mpr k⟩

  · exact fun _ _ k => (boxRestriction g x i h p).inside ⟨k.1, LittleDisk.nest_closedBall _ _ k.2⟩
  · intro z _ y w
    refine ⟨(), ?_⟩
    rw [Homothety.mem_closedBall]
    change ‖y - 0‖ ≤ 1
    rw [sub_zero]
    exact le_of_not_ge fun e => w ((cellDiagram (composeRows g x) (i, j) p).side (x := (y, z)) e)

variable {atomic : Prop}

lemma test_strip (h : g.hit u j) (p : P) (r : PackedSlab P m) :
    let s := PackedSlab.shiftHeight (g.put h) r
    SlabCover atomic (cellData (composeRows g x) (i, j) p) (s.base.get p).closedBall
      ((s.payload i).disksAt p) ↔
      SlabCover atomic (cellData x (i, u) p) (r.base.get p).closedBall
        ((r.payload i).disksAt p) := by
  dsimp only
  rw [base, (slabDecomposition g x i h _ _ _).iff]
  exact ⟨fun k => k (), fun k _ => k⟩

lemma coversSlabs (b : GridPartition P (m, l)) :
    CoversSlabs atomic (cellData (composeRows g x) (i, j)) (composePartition g b j) i ↔
      ∀ u, g.hit u j → CoversSlabs atomic (cellData x (i, u)) (b u) i := by
  constructor
  · exact fun k u h p r hr => (test_strip g x i h _ _).mp
      (k p _ ((placedLabels ..).mpr ⟨u, h, r, hr, rfl⟩))
  · intro k p s hs
    obtain ⟨u, h, r, hr, rfl⟩ := (placedLabels ..).mp hs
    exact (test_strip g x i h _ _).mpr (k u h p r hr)

lemma admissible (b : GridPartition P (m, l)) :
    Admissible atomic (cellData (composeRows g x) (i, j)) (composePartition g b j) i ↔
      ∀ u, g.hit u j → Admissible atomic (cellData x (i, u)) (b u) i := by
  constructor
  · intro k u h
    have both (p z) (e : Gap (b u) p z) :
        AvoidsSlots (cellData x (i, u) p) z ∧ VerticalSlice (cellData x (i, u)) p z := by
      by_cases r : z ∉ Ioo (-1 : ℝ) 1
      · exact ⟨avoidsSlots_end _ r, (thread_diagramFamily x _).verticalSlice_end p r⟩
      have hz := ((zone g u p).closedBall_f z).mpr (by
        rw [Real.norm_eq_abs, abs_le]
        exact Ioo_subset_Icc_self (not_not.mp r))
      have ez : back g u p ((zone g u p).f z) = z := Homothety.inv_cancel ..
      rw [← ez] at e ⊢
      rw [← gap_strip g b h hz] at e
      rw [← avoidsSlots_strip g x i h hz, ← verticalSlice_strip g x i h hz]
      exact ⟨k.avoidsSlots _ _ e, k.verticalSlice _ _ e⟩
    exact ⟨(coversSlabs ..).mp k.coversSlabs u h,
      fun p z e => (both p z e).1, fun p z e => (both p z e).2⟩
  · intro k
    have both (p z) (e : Gap (composePartition g b j) p z) :
        AvoidsSlots (cellData (composeRows g x) (i, j) p) z ∧ VerticalSlice (cellData (composeRows g x) (i, j)) p z := by
      by_cases o : Outer g j p z
      · exact ⟨avoidsSlots_outer g x i o, verticalSlice_outer g x i o⟩
      unfold Outer at o
      push Not at o
      obtain ⟨u, h, l⟩ := o

      have hz := openBall_subset_closedBall l
      rw [gap_strip g b h hz] at e
      rw [avoidsSlots_strip g x i h hz, verticalSlice_strip g x i h hz]
      exact ⟨(k u h).avoidsSlots _ _ e, (k u h).verticalSlice _ _ e⟩
    exact ⟨(coversSlabs ..).mpr fun u h => (k u h).coversSlabs,
      fun p z e => (both p z e).1, fun p z e => (both p z e).2⟩

variable {x} {b : GridPartition P (m, l)}

lemma admissibleGrid (k : AdmissibleGrid atomic x b) :
    AdmissibleGrid atomic (composeRows g x) (composePartition g b) :=
  fun i _ => (admissible ..).mpr fun u _ => k i u

lemma reflect (full : g.Full) (k : AdmissibleGrid atomic (composeRows g x) (composePartition g b)) :
    AdmissibleGrid atomic x b := by
  intro i u
  obtain ⟨j, h⟩ := full u
  exact (admissible ..).mp (k i j) u h

end Rows

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein

open Diagram

namespace Rows
variable {P : Topology.Prism} {K : Type} {ν : K → BoundaryPair} {m l n : ℕ}
variable (g : VerticalBar (Height P) l n)

variable {j : Fin n} {u : Fin l} {p : P} {a : Vertex l} {z : ℝ}

lemma outer (w : window g p j a z) : Outer g j p z := by
  intro u h
  rw [Homothety.openBall_real]
  rw [hit, span.split w.left_le_start w.stop_le_right] at h
  rcases h with h|h
  · exact fun m => m.2.not_ge (w.before _ h)
  · exact fun m => m.1.not_ge (w.after _ h)

lemma window_lo (p) (h : g.hit u j) :
    window g p j u.castSucc (zone g u p).lo := by
  rw [hit] at h
  have k : u.castSucc ≤ stop g j := le_trans (Nat.le_succ _) h.2
  refine ⟨h.1, le_rfl, k, fun _ t =>
    ordered g p j (t.mono le_rfl k) h t.2, ?_⟩
  intro v t
  rcases (show u ≤ v from t.1).eq_or_lt with rfl|lt
  · exact le_rfl
  exact (zone g u p).lo_lt_hi.le.trans (ordered g p j h (t.mono h.1 le_rfl) lt)

lemma window_hi (p) (h : g.hit u j) :
    window g p j u.succ (zone g u p).hi := by
  rw [hit] at h
  have k : start g j ≤ u.succ := h.1.trans (Nat.le_succ _)
  refine ⟨k, le_rfl, h.2, ?_, fun _ t =>
    ordered g p j h (t.mono k le_rfl) t.1⟩
  intro v t
  rcases (Fin.succ_le_succ_iff.mp t.2).eq_or_lt with rfl|lt
  · exact le_rfl
  exact (ordered g p j (t.mono le_rfl h.2) h lt).trans (zone g u p).lo_lt_hi.le

lemma connected (p : P) (j a) : _root_.IsPreconnected {z | window g p j a z} := by
  rw [isPreconnected_iff_ordConnected]
  refine ⟨fun z w z' w' t m => ?_⟩
  change window _ _ _ _ _ at w w'
  exact ⟨w.left_le_start, w.start_le_stop, w.stop_le_right,
    fun _ h => (w.before _ h).trans m.1, fun _ h => m.2.trans (w'.after _ h)⟩

lemma division {d : LittleDisk ℝ} {b : Slot} {z : ℝ}
    (hit : z ∈ d.closedBall) (guest : z ∈ b.box.strip.closedBall)
    (lo : d.lo ∉ b.box.strip.closedBall) (hi : d.hi ∉ b.box.strip.closedBall) :
    ∃ a, Slot.put (heightPlacement d) a = b := by
  rw [Homothety.closedBall_real] at hit guest lo hi
  have l : d.lo < b.box.strip.lo :=
    lt_of_not_ge fun n => lo ⟨n, hit.1.trans guest.2⟩
  have r : b.box.strip.hi < d.hi :=
    lt_of_not_ge fun n => hi ⟨guest.1.trans hit.2, n⟩

  have sub : b.box.strip.closedBall ⊆ d.closedBall := by
    rw [Homothety.closedBall_real, Homothety.closedBall_real]
    exact Icc_subset_Icc l.le r.le
  obtain ⟨c, e⟩ := LittleDisk.factor d b.box.strip sub
  rw [e, LittleDisk.lo_mul] at l
  rw [e, LittleDisk.hi_mul] at r
  refine ⟨⟨b.boundaryPair, ⟨b.box.disk, c⟩, d.mono.lt_iff_lt.mp l, d.mono.lt_iff_lt.mp r⟩,
    Slot.ext rfl (congrArg₂ BoxPlacement.mk (one_mul _) e.symm)⟩

lemma lo_body (d : LittleDisk ℝ) : d.lo ∈ d.closedBall := by
  rw [Homothety.closedBall_real]; exact ⟨le_rfl, d.lo_lt_hi.le⟩

lemma hi_body (d : LittleDisk ℝ) : d.hi ∈ d.closedBall := by
  rw [Homothety.closedBall_real]; exact ⟨d.lo_lt_hi.le, le_rfl⟩

lemma strip {v w : LabeledDiagram ν} {d : LittleDisk ℝ} (h : BoxRestriction v (heightPlacement d) w)
    {x : BoxCoordinates} (hx : x.2 ∈ d.closedBall) :
    v.wire x = (heightPlacement d).productScale.push w.wire x := by
  rcases le_total 1 ‖x.1‖ with l|l
  · rw [v.side l, eq_comm, ProductScale.push_eq_zero_iff]
    apply w.side
    rwa [heightPlacement.fst]
  · apply h.inside
    refine ⟨?_, hx⟩
    rw [Homothety.mem_closedBall]
    change ‖x.1 - 0‖ ≤ 1
    rwa [sub_zero]

lemma strip_low {v w : LabeledDiagram ν} {d : LittleDisk ℝ}
    (h : BoxRestriction v (heightPlacement d) w) (y) :
    v.wire (y, d.lo) = straight w.bot.frame (y, d.lo) := by
  rw [strip h (show (y, d.lo).2 ∈ d.closedBall from lo_body d),
    ← heightPlacement.push_straight d, ProductScale.cancel]
  exact w.low ((d.low _).mpr le_rfl)

lemma strip_high {v w : LabeledDiagram ν} {d : LittleDisk ℝ}
    (h : BoxRestriction v (heightPlacement d) w) (y) :
    v.wire (y, d.hi) = straight w.top.frame (y, d.hi) := by
  rw [strip h (show (y, d.hi).2 ∈ d.closedBall from hi_body d),
    ← heightPlacement.push_straight d, ProductScale.cancel]
  exact w.high ((d.high _).mpr le_rfl)

structure CollaredGaps (y : GridFamily ν P (m, n)) : Prop where
  avoidsSlots (i j p z) : Outer g j p z → AvoidsSlots (cellData y (i, j) p) z
  verticalSlice (i j p z) : Outer g j p z → VerticalSlice (cellData y (i, j)) p z

namespace CollaredGaps
variable {g} {y : GridFamily ν P (m, n)} (L : CollaredGaps g y)
include L

lemma divide (i : Fin m) (h : g.hit u j) {b}
    (hb : b ∈ (cellData y (i, j) p).slots)
    (m : z ∈ (zone g u p).closedBall) (k : z ∈ b.box.strip.closedBall) :
    ∃ a, Slot.put (rect g u p) a = b :=
  division m k
    (L.avoidsSlots i _ _ _ (outer _ (window_lo g p h)) b hb)
    (L.avoidsSlots i _ _ _ (outer _ (window_hi g p h)) b hb)

lemma restrictibleBox (i : Fin m) (h : g.hit u j) :
    RestrictibleBox (cellDiagram y (i, j)) (rect g u) :=
  ⟨track_valid .., rectIsPlot ..,
    fun _ _ hb _ m k => L.divide i h hb m.2 k.2,
    by
      intro p x _ w
      rw [Homothety.mem_openBall]
      change ‖x.1 - 0‖ < 1
      rw [sub_zero]
      exact lt_of_not_ge fun n => w ((cellDiagram y (i, j) p).side n),
    fun p => L.verticalSlice i _ _ _ (outer _ (window_lo g p h)),
    fun p => L.verticalSlice i _ _ _ (outer _ (window_hi g p h))⟩

lemma exists_slot_preimage (i : Fin m) {b}
    (hb : b ∈ (cellData y (i, j) p).slots) :
    ∃ u, g.hit u j ∧ ∃ a, Slot.put (rect g u p) a = b := by
  have e : ¬ Outer g j p b.box.strip.c :=
    fun o => L.avoidsSlots _ _ _ _ o b hb b.box.strip.center
  unfold Outer at e; push Not at e
  obtain ⟨u, h, k⟩ := e
  exact ⟨u, h, L.divide i h hb (openBall_subset_closedBall k) b.box.strip.center⟩

lemma match_wire (i : Fin m) (x : Diagram.Plane) {z' : ℝ}
    (w : window g p j a z) (w' : window g p j a z') :
    (cellData y (i, j) p).wire (x, z) = (cellData y (i, j) p).wire (x, z') := by
  let U := {s | window g p j a s}
  have : PreconnectedSpace U :=
    isPreconnected_iff_preconnectedSpace.mp (connected g p j a)
  let f (s : U) := (cellData y (i, j) p).wire (x, s)
  suffices h : IsLocallyConstant f from
    h.apply_eq_of_preconnectedSpace ⟨z, w⟩ ⟨z', w'⟩
  intro V
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  have k : Continuous (fun s : U => (p, x, s.val)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)
  have ax := L.verticalSlice i j p _ (outer _ (show window g p j a s from s.property)) x
  have e : ∀ᶠ r in 𝓝 s, f s = f r :=
    (k.tendsto s).eventually (ax.switch tendsto_const_nhds)
  exact e.mono fun r eq => show f r ∈ V from eq ▸ hs

end CollaredGaps
end Rows

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

/-! Assemble the vertical lift. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein

open Diagram

namespace Rows
variable {P : Topology.Prism} {K : Type} {ν : K → BoundaryPair} {m l n : ℕ}
variable (g : VerticalBar (Height P) l n)

structure Subdivision (y : GridFamily ν P (m, n)) where
  full : g.Full
  collaredGaps : CollaredGaps g y
  step : Fin m → Fin l → P → LabeledDiagram ν
  isPlot (i u) : (LabeledDiagram.plot ν).IsPlot (step i u)
  boxRestriction (i) : ∀ {u j}, g.hit u j → ∀ p,
    BoxRestriction (cellDiagram y (i, j) p) (rect g u p) (step i u p)

variable {g} {y : GridFamily ν P (m, n)}

lemma subdivision (f : g.Full) (k : CollaredGaps g y) : Nonempty (Subdivision g y) := by
  choose j h using (show ∀ u, ∃ j, g.hit u j from f)
  refine ⟨⟨f, k, fun i u => (k.restrictibleBox i (h u)).crop,
    fun i u => (k.restrictibleBox i (h u)).crop_isPlot, ?_⟩⟩
  intro i u r a p
  obtain rfl : r = j u := g.right_unique a (h u)
  exact (k.restrictibleBox i (h u)).boxRestriction p

namespace Subdivision

variable (F : Subdivision g y) (i : Fin m)

def boundaryConfig (a : Vertex l) : P → DiskConfig :=
  Fin.cases (vertexConfig y i 0) (fun u p => (F.step i u p).top) a

lemma boundaryConfig_zero : F.boundaryConfig i 0 = vertexConfig y i 0 := by
  rw [boundaryConfig, Fin.cases_zero]

lemma boundaryConfig_top (u) (p) : (F.step i u p).top = F.boundaryConfig i u.succ p := by
  rw [boundaryConfig, Fin.cases_succ]

lemma boundaryConfig_isPlot (a) : DiskConfig.plot.IsPlot (F.boundaryConfig i a) := by
  induction a using Fin.cases with
  | zero => rw [boundaryConfig_zero]; exact y.vertexLabelIsPlot ..
  | succ u =>
    rw [boundaryConfig, Fin.cases_succ]
    exact (tile_iff.mp (F.isPlot i u)).1.top

lemma inside (j : Fin n) (p : P)
    (base : F.boundaryConfig i (start g j) p = vertexConfig y i j.castSucc p)
    {a z} (w : window g p j a z) (x : Diagram.Plane) :
    (cellDiagram y (i, j) p).wire (x, z) = straight (F.boundaryConfig i a p).frame (x, z) := by
  rcases w.left_le_start.eq_or_lt with eq|lt
  · subst a
    have w' : window g p j (start g j) (-1) :=
      HeightIntervals.window_low (le ..) le_rfl
    refine (F.collaredGaps.match_wire i x w w').trans ?_
    rw [base, ← track_bot y (i, j) p, straight_flat _ _ z (-1)]
    exact (cellDiagram y (i, j) p).low (x := (x, -1)) le_rfl
  · obtain ⟨u, rfl⟩ : ∃ u : Fin l, a = u.succ :=
      ⟨a.pred (by rintro rfl; exact lt.not_ge (Fin.zero_le _)), (Fin.succ_pred ..).symm⟩
    have h : g.hit u j := (hit ..).mpr ⟨Nat.lt_succ_iff.mp lt, w.stop_le_right⟩
    refine (F.collaredGaps.match_wire i x w (window_hi g p h)).trans ?_
    rw [← boundaryConfig_top, straight_flat _ _ z (zone g u p).hi]
    exact strip_high (F.boxRestriction i h p) x

lemma stars (a : Vertex n) (p : P) :
    F.boundaryConfig i (g.vertex a) p = vertexConfig y i a p := by
  induction a using Fin.induction with
  | zero => rw [((g.full_iff).mp F.full).1,boundaryConfig_zero]
  | succ j ih =>
    rw [← track_top y (i, j) p]
    have w : window g p j (stop g j) 1 := HeightIntervals.window_high (le ..) le_rfl
    exact DiskConfig.ext (funext fun x => (straight_eq _ _ (x, 1)).mp
      ((F.inside i j p ih w x).symm.trans ((cellDiagram y (i, j) p).high le_rfl)))

lemma boundaryConfig_bot (u : Fin l) (p : P) :
    (F.step i u p).bot = F.boundaryConfig i u.castSucc p := by
  obtain ⟨j, h⟩ := F.full u
  exact DiskConfig.ext (funext fun x =>
    (straight_eq _ _ (x, (zone g u p).lo)).mp
      ((strip_low (F.boxRestriction i h p) x).symm.trans
        (F.inside i j p (F.stars i _ p) (window_lo g p h) x)))

def subdividedFamily : GridFamily ν P (m, l) :=
  assemble F.boundaryConfig_isPlot (fun r => F.isPlot r.1 r.2)
    (fun _ => F.boundaryConfig_bot _ _) (fun _ => F.boundaryConfig_top _ _)

lemma tile (j : Fin n) (p : P) :
    cellDiagram (composeRows g F.subdividedFamily) (i, j) p = cellDiagram y (i, j) p := by
  apply tile_ext
  · rintro ⟨x, z⟩ _
    rcases (ordered g p j).locate (le ..) z with ⟨a,w⟩|⟨u,h,hz⟩
    · exact (at_gap g F.subdividedFamily i (y := (x, z)) w).self_of_nhds.trans
        (F.inside i j p (F.stars i _ p) w x).symm
    · have k : g.hit u j := (hit ..).mpr h
      have m : (x, z).2 ∈ (zone g u p).closedBall := by
        rw [Homothety.closedBall_real]; exact Ioo_subset_Icc_self hz
      exact (strip (Rows.boxRestriction g F.subdividedFamily i k p) m).trans
        (strip (F.boxRestriction i k p) m).symm
  · funext k
    apply Set.ext; intro a
    rw [labels_iff]
    constructor
    · rintro ⟨u, h, b, hb, rfl⟩
      exact ((F.boxRestriction i h p).mem_labels b k).mpr hb
    · intro ha
      obtain ⟨u, h, b, rfl⟩ := F.collaredGaps.exists_slot_preimage i ((cellDiagram y (i, j) p).sub k ha)
      exact ⟨u, h, b, ((F.boxRestriction i h p).mem_labels b k).mp ha, rfl⟩

lemma equal : composeRows g F.subdividedFamily = y :=
  film_ext (fun i j p => (Rows.stars ..).trans (F.stars i j p))
    (fun r => F.tile r.1 r.2)

end Subdivision

lemma split (f : g.Full) {atomic : Prop} {b : GridPartition P (m, l)}
    (k : AdmissibleGrid atomic y (composePartition g b)) :
    ∃ x, composeRows g x = y :=
  have L : CollaredGaps g y :=
    ⟨fun i j _ _ e => (k i j).avoidsSlots _ _ (gap_outer g b e),
      fun i j _ _ e => (k i j).verticalSlice _ _ (gap_outer g b e)⟩
  let ⟨F⟩ := subdivision f L
  ⟨F.subdividedFamily, F.equal⟩

end Rows

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
