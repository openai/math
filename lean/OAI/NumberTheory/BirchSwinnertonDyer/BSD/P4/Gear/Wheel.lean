module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RotorPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorComb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelRes

/-!
# Wheels

A scalar cell at a plain base rectangle with a leg on each of
a finite set of active axes, in product coordinates.

We assume geometric goodness of this cell (and restrictions to subsets
of axes, "trims"). Construct gauges by the comb method (`Comb.draw`),
so coordinates are always compatible with partitions. Axis partitions
now express the restriction map between wheels as a Kronecker product
(up to relabelling). For sections of these maps one can reuse auxiliary
support (`Roll.join`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Gear
open SharedCat P2 Log LegTwist

@[ext]
structure Wheel (C : Context) where
  base : C.R.Rect
  face : Finset ℝ
  cut : ℝ → Cut Leg

namespace Wheel

variable {C : Context} (w : Wheel C)

/-- Active or nontrivial axes. -/
def foot : Set ℝ := (w.face : Set ℝ) ∪ w.base.live

def cell : TCell where
  w := 1
  ps := w.face.val.map (fun x => legCut x (w.cut x))
  d := rectangle w.base

open Classical in
def comb : Comb C where
  back := w.base.trim (w.face : Set ℝ)ᶜ
  tooth x := if x ∈ w.face then some (Rotor.slot C x (w.base x) 1 (w.cut x)) else none

def gear : Dress C := w.comb.draw

open Classical in
def trim (s : Set ℝ) : Wheel C where
  base := w.base.trim s
  face := w.face.filter (· ∈ s)
  cut := w.cut

structure Valid : Prop where
  plain : C.Plain w.base
  axes : (w.face : Set ℝ) ⊆ C.model.axes
  good_trim : ∀ s, (w.trim s).cell.Good C (w.trim s).foot

theorem face_foot : (w.face : Set ℝ) ⊆ w.foot := Set.subset_union_left
theorem live_foot : w.base.live ⊆ w.foot := Set.subset_union_right

theorem finite : w.foot.Finite :=
  w.face.finite_toSet.union w.base.finite_live

@[simp] theorem dom : w.comb.dom = w.face := by
  ext x; by_cases hx : x ∈ w.face <;> simp [Comb.dom, comb, hx]

@[simp] theorem back : w.comb.back = w.base.trim (w.face : Set ℝ)ᶜ := rfl

theorem get {x} (hx : x ∈ w.face) :
    w.comb.get x = Rotor.slot C x (w.base x) 1 (w.cut x) := by
  simp [Comb.get, comb, hx]

@[simp] theorem axes : w.comb.axes = w.foot := by
  rw [Comb.axes, dom, back, Box.live_trim, foot]
  exact Set.ext fun x => by by_cases hx : x ∈ w.face <;> simp [hx]

private theorem poles : w.comb.back.pole +
    (∑ x ∈ w.face, ((Box.single x (w.base x) : C.R.Rect).pole - (fun _ => C.R.ref))) =
    w.base.pole := by
  funext x
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, back]
  by_cases hx : x ∈ w.face
  · rw [Finset.sum_eq_single_of_mem x hx (by
      intro _ _ n; rw [Box.single_of_ne n.symm, sub_self])]
    simp [hx]
  · rw [Finset.sum_eq_zero (fun _ h => by rw [Box.single_of_ne (ne_of_mem_of_not_mem h hx).symm,
        sub_self])]
    simp [hx]

@[simp] theorem cell_eq : w.comb.cell = w.cell := by
  refine TCell.ext rfl ?_ ?_ <;> simp only [Comb.cell, cell, dom, finsum_mem_coe_finset]
  · rw [← Multiset.sum_map_singleton (w.face.val.map _), Multiset.map_map]
    change _ = ∑ x ∈ w.face, {legCut x (w.cut x)}
    exact Finset.sum_congr rfl (fun _ h => by rw [w.get h]; rfl)
  · conv_rhs =>
      rw [← w.poles, map_add, map_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun _ h => by rw [w.get h, map_sub]; rfl))

@[simp] theorem support_gear : w.gear.support = w.foot := w.axes
@[simp] theorem cell_gear : w.gear.cell = w.cell := w.cell_eq

section
variable (s t : Set ℝ)

@[simp] theorem base_trim : (w.trim s).base = w.base.trim s := rfl
@[simp] theorem cut_trim : (w.trim s).cut = w.cut := rfl
@[simp] theorem mem_face_trim (x) : x ∈ (w.trim s).face ↔ x ∈ w.face ∧ x ∈ s :=
  by classical exact Finset.mem_filter

@[simp] theorem face_trim : ((w.trim s).face : Set ℝ) = (w.face : Set ℝ) ∩ s :=
  Set.ext (w.mem_face_trim s)

@[simp] theorem foot_trim : (w.trim s).foot = w.foot ∩ s := by
  simp [foot, Set.union_inter_distrib_right]

@[simp] theorem trim_trim : (w.trim s).trim t = w.trim (s ∩ t) :=
  Wheel.ext (by simp) (Finset.ext fun _ => by simp [and_assoc]) rfl

@[simp] theorem trim_univ : w.trim Set.univ = w :=
  Wheel.ext (by simp) (Finset.ext fun _ => by simp) rfl

theorem trim_self (h : w.foot ⊆ s) : w.trim s = w :=
  Wheel.ext (Box.trim_self (w.live_foot.trans h)) (by
    ext x; rw [mem_face_trim]
    exact and_iff_left_of_imp fun hx => h (w.face_foot hx)) rfl

@[simp] theorem comb_trim : (w.trim s).comb = w.comb.trim s := by
  refine Comb.ext ?_ ?_
  · rw [back, base_trim, Comb.trim_back, back, Box.trim_trim, Box.trim_trim, face_trim]
    exact congrArg w.base.trim (Set.ext fun x => by by_cases h : x ∈ s <;> simp [h])
  · funext x
    by_cases h : x ∈ s <;> simp [comb, Comb.trim, h]

end

variable {w}

theorem gear_eq {v : Wheel C} (b : w.base = v.base) (f : w.face = v.face)
    (c : ∀ x ∈ w.face, w.cut x = v.cut x) :
    w.gear = v.gear := by
  refine congrArg Comb.draw (Comb.ext (by simp [b, f]) ?_)
  funext x
  by_cases h : x ∈ w.face
  · simp [comb, b, ← f, h, c _ h]
  · simp [comb, ← f, h]

theorem gear_plain (e : w.face = ∅) :
    w.gear = C.plain w.base := by
  rw [gear, Comb.draw_empty (by simp [e])]
  simp [e]

theorem gear_bare (e : w.foot = ∅) :
    w.gear = C.bare := by
  rw [gear, ← w.trim_univ, comb_trim]
  exact Comb.draw_of_disjoint (by simp [e])

theorem trim_plain {x} (h : x ∉ w.face) :
    (w.trim {x}).gear = Rotor.plain C x (w.base x) := by
  rw [gear_plain (Finset.ext fun y => by by_cases e : y = x <;> simp [e, h])]
  exact congrArg C.plain (Box.ext fun y => by by_cases e : y = x <;> simp [e])

namespace Valid

theorem block (h : w.Valid) : C.Block w.foot :=
  ⟨w.finite, Set.union_subset h.axes h.plain.live⟩

theorem trim (h : w.Valid) (s) : (w.trim s).Valid :=
  ⟨h.plain.trim s, by rw [face_trim]; exact Set.inter_subset_left.trans h.axes,
    fun t => by rw [trim_trim]; exact h.good_trim _⟩

theorem comb (h : w.Valid) : w.comb.Valid := by
  refine ⟨h.plain.trim _, by rw [dom]; exact w.face.finite_toSet, ?_, ?_, ?_, ?_, ?_⟩
  · rw [back, Box.live_trim, dom]
    exact disjoint_compl_left.mono_left Set.inter_subset_right
  · rw [dom]
    intro x hx
    rw [w.get hx]
    exact Rotor.valid_slot _ _ _ (h.axes hx)
  · rw [dom]
    intro x hx
    rw [w.get hx]
    rfl
  · rw [dom]
    intro x hx
    rw [w.get hx]
    rfl
  · intro t
    rw [← comb_trim, cell_eq, Wheel.axes]
    exact h.good_trim _

theorem gear (h : w.Valid) : w.gear.Valid :=
  h.comb.draw_valid

theorem split (h : w.Valid) (s) :
    Dress.Split (w.trim s).gear (w.trim sᶜ).gear w.gear := by
  unfold Wheel.gear
  rw [comb_trim, comb_trim]
  exact h.comb.split s

theorem trim_slot (h : w.Valid) {x} (hx : x ∈ w.face) :
    (w.trim {x}).gear = Rotor.slot C x (w.base x) 1 (w.cut x) := by
  rw [Wheel.gear, comb_trim, h.comb.draw_single (by simp [hx]), w.get hx]

end Valid

/-- Movement: thin legs or increase pole on active axes; activate legs. -/
structure Warp (w v : Wheel C) : Prop where
  face : w.face ⊆ v.face
  cut : ∀ x ∈ w.face, v.cut x ≤ w.cut x
  base : w.base ≤ v.base
  off : ∀ x ∉ w.face, w.base x = v.base x

namespace Warp

theorem refl (w : Wheel C) : w.Warp w :=
  ⟨le_rfl, fun _ _ => le_rfl, le_rfl, fun _ _ => rfl⟩

variable {v : Wheel C}

theorem foot (h : w.Warp v) : w.foot ⊆ v.foot := by
  intro x hx
  by_cases fx : x ∈ w.face
  · exact v.face_foot (h.face fx)
  exact v.live_foot (fun e => (hx.resolve_left fx) ((h.off x fx).trans e))

theorem trim (h : w.Warp v) (s) : (w.trim s).Warp (v.trim s) := by
  refine ⟨fun x hx => ?_, fun x hx => h.cut x (((w.mem_face_trim s x).mp hx).1),
    Box.trim_mono h.base s, fun x hx => ?_⟩
  · obtain ⟨a, b⟩ := (w.mem_face_trim ..).mp hx
    exact (v.mem_face_trim ..).mpr ⟨h.face a, b⟩
  · by_cases hs : x ∈ s
    · rw [base_trim, base_trim, Box.trim_mem _ hs, Box.trim_mem _ hs]
      exact h.off x (fun hm => hx ((w.mem_face_trim ..).mpr ⟨hm, hs⟩))
    · simp [hs]

theorem refines (h : w.Warp v) : w.gear.cell.Refines v.gear.cell := by
  rw [cell_gear, cell_gear]
  have hle : w.cell.d ≤ v.cell.d := (rectangle_le_rectangle ..).mpr h.base
  refine ⟨rfl, hle, fun p hp => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hp
  exact ⟨_, Multiset.mem_map.mpr ⟨x, h.face hx, rfl⟩,
    sub_le_sub hle ((oneLeg x).monotone' (h.cut x hx))⟩

end Warp

structure Roll (w v : Wheel C) : Prop extends Warp w v where
  left : w.Valid
  right : v.Valid

abbrev ring (g : Glass C.R) (s : Set ℝ) : Subring g.K := g.live (C.model.spread s)

theorem cross (g : Glass C.R) {s t u}
    (hu : u ⊆ C.model.axes) (hs : s ⊆ u) (ht : t ⊆ u) (d : Disjoint s t) :
    Cross (ring (C := C) g s) (ring g t) (ring g u) :=
  ⟨g.live.mono (C.model.spread_mono hs), g.live.mono (C.model.spread_mono ht),
    g.live.commute (C.model.spread_disjoint (hs.trans hu) (ht.trans hu) d)⟩

namespace Roll

variable {v : Wheel C}

theorem trim (h : w.Roll v) (s) : (w.trim s).Roll (v.trim s) :=
  ⟨h.toWarp.trim s, h.left.trim s, h.right.trim s⟩

theorem over (h : w.Roll v) :
    (w.gear.res v.gear).over (C.inBlock v.foot) := by
  simpa only [support_gear, Set.union_eq_self_of_subset_left h.foot]
    using h.left.gear.res_over h.right.gear h.refines

theorem under (h : w.Roll v) :
    w.gear.raw.over (C.inBlock v.foot) :=
  fun _ _ => C.inBlock_mono (by simpa using h.foot) (h.left.gear.over ..)

theorem target (h : w.Roll v) : v.gear.raw.over (C.inBlock v.foot) := by
  simpa using h.right.gear.over

theorem underG (h : w.Roll v) (g : Glass C.R) :
    (w.gear.rawG g).over (ring g v.foot) :=
  fun _ _ => g.mem_live _ _ (h.under ..)

theorem targetG (h : w.Roll v) (g : Glass C.R) :
    (v.gear.rawG g).over (ring g v.foot) :=
  fun _ _ => g.mem_live _ _ (h.target ..)

theorem overG (h : w.Roll v) (g : Glass C.R) :
    (g.push.map (w.gear.res v.gear)).over (ring g v.foot) :=
  fun _ _ => g.mem_live _ _ (h.over ..)

end Roll

abbrev knot (w : Wheel C) (s) :=
  Dress.peel (w.trim s).gear (w.trim sᶜ).gear w.gear

abbrev sec (g : Glass C.R) (T : Set ℝ) (w v : Wheel C) : Bid g.K :=
  .sec (ring g (v.foot ∪ T)) (g.push.map (w.gear.res v.gear))

namespace Roll
variable {v : Wheel C}

theorem split (h : w.Roll v) (s) :
    w.gear.res v.gear = (w.knot s).map (v.knot s)
      ((w.trim s).gear.res (v.trim s).gear)
      ((w.trim sᶜ).gear.res (v.trim sᶜ).gear) :=
  (h.left.split s).res (h.right.split s).toPeel (h.trim s).refines (h.trim _).refines (by
    simp only [support_gear, foot_trim, ← Set.union_inter_distrib_right]
    exact disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)

theorem splits (h : w.Roll v) (s) :
    SplitsKron (w.gear.res v.gear)
      ((w.trim s).gear.res (v.trim s).gear)
      ((w.trim sᶜ).gear.res (v.trim sᶜ).gear) := by
  rw [h.split s]
  have c : Cross (C.inBlock (v.trim s).foot) (C.inBlock (v.trim sᶜ).foot) (C.inBlock v.foot) := by
    rw [foot_trim, foot_trim]
    exact cross (.clear _) h.right.block.subset Set.inter_subset_left Set.inter_subset_left
      (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
  exact (h.left.split s).label.splits_kron (h.right.split s).label c
    (h.trim _).under (h.trim _).over (h.trim _).over (h.trim _).target

theorem join (h : w.Roll v) (g : Glass C.R) {T} (a : T ⊆ C.model.axes)
    (d : Disjoint v.foot T) (s) :
    (sec g T w v).Join
      (sec g T (w.trim s) (v.trim s))
      (sec g T (w.trim sᶜ) (v.trim sᶜ)) := by
  have c (s : Set ℝ) :
      Cross (ring g ((v.trim s).foot ∪ T))
        (ring g (v.trim sᶜ).foot) (ring g (v.foot ∪ T)) := by
    rw [foot_trim, foot_trim]
    exact cross g (Set.union_subset h.right.block.subset a)
      (Set.union_subset_union Set.inter_subset_left le_rfl)
      (Set.inter_subset_left.trans Set.subset_union_left)
      (Set.disjoint_union_left.mpr
        ⟨disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right,
          d.symm.mono_right Set.inter_subset_left⟩)
  have c' := (c sᶜ).swap
  rw [compl_compl] at c'
  exact Bid.Join.sec ((h.left.split s).label.push g.map.f) ((h.right.split s).label.push _)
    ((congrArg g.push.map (h.split s)).trans (Knot.push_map ..))
    (c s) c' ((h.trim _).targetG g) ((h.trim _).underG g) ((h.trim _).overG g)

end Roll
end Wheel
end BSD.P4.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
