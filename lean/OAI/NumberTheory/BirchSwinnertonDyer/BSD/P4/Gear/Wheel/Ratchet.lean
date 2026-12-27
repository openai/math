module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gear.WheelPrice

/-!
# Removing a long leg

Adding a fresh active axis admits a canonical-for-the-proof retraction
when its leg contains a distinguished long leg. This uses a unary
interpolation retraction, chosen for all widths and auxiliary pools,
and the tensor structure of the comb.

For fixed axis, base pole, distinguished leg and auxiliary supply, the
retraction is natural with respect to increasing wheels (including
narrowing legs that stay sufficiently long).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Gear.Wheel
open P2 SharedCat Log

variable {C : Context}

abbrev front (w : Wheel C) (x : ℝ) := (w.trim {x}).gear
abbrev rest (w : Wheel C) (x : ℝ) := w.trim {x}ᶜ

section
variable (w v : Wheel C) (x : ℝ) (d : Pole) (p : Cut Leg) (T : Set ℝ)

/-- Geometry for undoing a roll. -/
structure Ratchet : Prop where
  roll : Roll w v
  rev : Warp (v.rest x) (w.rest x)
  fresh : x ∉ w.face
  mem : x ∈ v.face
  base : w.base x = d
  long : Rotor.Long d p
  cut : p ≤ v.cut x
  axes : T ⊆ C.model.axes
  apart : Disjoint v.foot T
  infinite : T.Infinite

open Rotor

@[instance_reducible]
def grab (X Y : Dress C) : Y.raw ⟶ X.raw :=
  Y.res (slot C x d 1 p) ≫ pluck C x d p ({x} ∪ T) ≫ (plain C x d).res X

abbrev liftFront : (v.front x).raw ⟶ (w.front x).raw :=
  grab x d p T _ _

/-- Peel the added axis; use the unary retraction there, leaving
the spectators unchanged (expressed conveniently as restriction). -/
def undo : v.gear.raw ⟶ w.gear.raw :=
  (v.knot {x}).map (w.knot _) (liftFront w v x d p T)
    ((v.rest x).gear.res (w.rest x).gear)

end

namespace Ratchet
open Rotor
variable {w v : Wheel C} {x : ℝ} {d : Pole} {p : Cut Leg} {T : Set ℝ}
variable (h : Ratchet w v x d p T)
include h

theorem revRoll : Roll (v.rest x) (w.rest x) :=
  ⟨h.rev, h.roll.right.trim _, h.roll.left.trim _⟩

theorem start : w.front x = plain C x d := by rw [← h.base]; exact trim_plain h.fresh

theorem finish : v.front x = slot C x d 1 (v.cut x) := by
  rw [← h.base, h.roll.off _ h.fresh]; exact h.roll.right.trim_slot h.mem

theorem axis : x ∈ C.model.axes := h.roll.right.axes h.mem

theorem room : Rotor.Room C x ({x} ∪ T) :=
  ⟨h.axis, Or.inl rfl, h.infinite.mono (Set.subset_inter Set.subset_union_right h.axes)⟩

theorem plain_valid : (plain C x d).Valid :=
  h.start ▸ (h.roll.left.trim _).gear

theorem stop_valid : (slot C x d 1 p).Valid := valid_slot _ _ _ h.axis

theorem narrows : (v.front x).cell.Refines (slot C x d 1 p).cell := by
  rw [h.finish, cell_slot, cell_slot]
  unfold addr
  refine ⟨rfl, le_rfl, fun q hq => ?_⟩
  obtain rfl := Multiset.mem_singleton.mp hq
  exact ⟨_, Multiset.mem_singleton.mpr rfl,
    sub_le_sub le_rfl ((LegTwist.oneLeg x).monotone' h.cut)⟩

theorem over_front :
    (liftFront w v x d p T).over (C.inBlock ({x} ∪ T)) := by
  rw [liftFront, h.start, grab, h.plain_valid.res_id, Category.comp_id]
  have r := (h.roll.right.trim _).gear.res_over h.stop_valid h.narrows
  rw [support_gear, foot_trim, support_slot] at r
  exact (show ((v.front x).res (slot C x d 1 p)).over _ from fun _ _ =>
    C.inBlock_mono ((Set.union_subset Set.inter_subset_right Set.Subset.rfl).trans
      Set.subset_union_left) (r ..)).comp (h.long.pluck_info h.room).1

theorem retract_front :
    (w.front x).res (v.front x) ≫ liftFront w v x d p T = 𝟙 _ := by
  have up : (w.front x).cell.Refines (v.front x).cell := (h.roll.trim _).refines
  rw [h.start] at up
  rw [liftFront, h.start, grab, h.plain_valid.res_id, Category.comp_id,
    ← Category.assoc, h.plain_valid.res_comp (h.roll.right.trim _).gear h.stop_valid up h.narrows]
  exact (h.long.pluck_info h.room).2

theorem natural_front {w' v'} (h' : Ratchet w' v' x d p T) (t : v.Warp v') :
    liftFront w v x d p T ≫ (w.front x).res (w'.front x) =
    (v.front x).res (v'.front x) ≫ liftFront w' v' x d p T := by
  rw [liftFront, liftFront, h.start, h'.start, h.plain_valid.res_id, Category.comp_id, grab, grab,
    ← Category.assoc ((v.front x).res (v'.front x)),
    (h.roll.right.trim _).gear.res_comp (h'.roll.right.trim _).gear h.stop_valid
      (t.trim _).refines h'.narrows]

theorem mem_foot : x ∈ v.foot := v.face_foot h.mem

theorem cross : Cross (C.inBlock ({x} ∪ T)) (C.inBlock (v.rest x).foot)
    (C.inBlock (v.foot ∪ T)) := by
  rw [rest, foot_trim]
  exact Wheel.cross (.clear _) (Set.union_subset h.roll.right.block.subset h.axes)
    (Set.union_subset_union (Set.singleton_subset_iff.mpr h.mem_foot) le_rfl)
    (Set.inter_subset_left.trans Set.subset_union_left)
    (Set.disjoint_union_left.mpr ⟨disjoint_compl_right.mono_right Set.inter_subset_right,
      h.apart.symm.mono_right Set.inter_subset_left⟩)

theorem over :
    (undo w v x d p T).over (C.inBlock (v.foot ∪ T)) := by
  have r := h.roll.trim {x}ᶜ
  have y := (h.roll.left.split {x}).label.over h.roll.under
  have z := (h.roll.right.split {x}).label.over h.roll.target
  have l : C.inBlock v.foot ≤ C.inBlock (v.foot ∪ T) :=
    C.inBlock_mono Set.subset_union_left
  exact (z.mono l).map (y.mono l)
    (fun _ _ => h.cross.left (h.over_front ..))
    (fun _ _ => h.cross.right (C.inBlock_mono r.foot (h.revRoll.over ..)))

theorem revOver :
    ((v.rest x).gear.res (w.rest x).gear).over (C.inBlock (v.rest x).foot) :=
  fun _ _ => C.inBlock_mono (h.roll.trim _).foot (h.revRoll.over ..)

omit h in
private theorem over_step (r : w.Roll v) (x T) :
    ((w.front x).res (v.front x)).over (C.inBlock ({x} ∪ T)) :=
  fun _ _ => C.inBlock_mono (by rw [foot_trim]; exact
    Set.inter_subset_right.trans Set.subset_union_left) ((r.trim _).over ..)

theorem retract :
    w.gear.res v.gear ≫ undo w v x d p T = 𝟙 _ := by
  have r := h.roll.trim {x}ᶜ
  rw [h.roll.split {x}, undo, (h.roll.right.split {x}).tight.map_comp' _ _ h.cross r.target
      (over_step h.roll _ _) h.revOver,
    h.retract_front,
    r.left.gear.res_comp r.right.gear r.left.gear r.refines h.rev.refines,
    r.left.gear.res_id,
    (h.roll.left.split {x}).tight.map_id]

theorem natural {w' v'} (h' : Ratchet w' v' x d p T) (s : w.Warp w') (t : v.Warp v') :
    undo w v x d p T ≫ w.gear.res w'.gear =
    v.gear.res v'.gear ≫ undo w' v' x d p T := by
  have r : Roll w w' := ⟨s, h.roll.left, h'.roll.left⟩
  have k : Roll v v' := ⟨t, h.roll.right, h'.roll.right⟩
  have rr := r.trim {x}ᶜ
  have kk := k.trim {x}ᶜ
  have l := C.inBlock_mono (h'.roll.trim {x}ᶜ).foot
  rw [r.split {x}, k.split {x}, undo, undo,
    (h.roll.left.split {x}).tight.map_comp' _ _ h'.cross
      (fun _ _ => l (rr.under ..)) h.over_front (fun _ _ => l (rr.over ..)),
    (h'.roll.right.split {x}).tight.map_comp' _ _ h'.cross kk.target (over_step k _ _) h'.revOver,
    h.natural_front h' t,
    kk.left.gear.res_comp rr.left.gear rr.right.gear h.rev.refines rr.refines,
    kk.left.gear.res_comp kk.right.gear rr.right.gear kk.refines h'.rev.refines]

end Ratchet

variable {I : Type} {u : I → ℝ} {w v : I → Wheel C}

theorem Frozen.gear_matrix (h : Frozen u w) :
    C.R.plot.Good (.basic u) (VP.pmatrix (fun i => (w i).gear.raw)) := by
  have p := good h h (fun i => Warp.refl (w i))
  simp_rw [(h.valid _).gear.res_id] at p
  exact p

theorem Frozen.knot (h : Frozen u w) (s : I → Set ℝ) :
    Knot.Tame C.R.plot (.basic u) (fun i => (w i).knot (s i)) :=
  .of_label (fun i => ((h.valid i).split (s i)).label) h.gear_matrix

open Rotor in
theorem good_lift (hw : Frozen u w) (hv : Frozen u v)
    {x : I → ℝ} {d : I → Pole} {p : I → Cut Leg} {T : I → Set ℝ}
    (h : ∀ i, Ratchet (w i) (v i) (x i) (d i) (p i) (T i)) (hp : (Set.range p).Finite) :
    C.R.plot.Good (.basic 0) (VP.matrices fun i =>
      liftFront (w i) (v i) (x i) (d i) (p i) (T i)) := by
  refine Plot.buy_exact.mp (Plot.Buy.freeze (fun i => (d i, p i, (v i).cut (x i))) ?_ ?_)
  · obtain ⟨_, a, b⟩ := hw.base
    obtain ⟨_, m, n⟩ := hv.cut
    exact (a.prod (hp.prod m)).subset (Set.range_subset_iff.mpr fun i =>
      ⟨(h i).base ▸ b i _, Set.mem_range_self i, n i _ (h i).mem⟩)
  · rintro J r ⟨D, P, Q⟩ j e
    simp only [Prod.mk.injEq] at e
    have long : Long D P := by rw [← (e j).1, ← (e j).2.1]; exact (h _).long
    have cut : P ≤ Q := by rw [← (e j).2.1, ← (e j).2.2]; exact (h _).cut
    let m := core (x ∘ r) (fun i => (h (r i)).axis)

    have need : C.R.plot.Good (.basic 0) (VP.matrices fun i =>
        (slot C (x (r i)) D 1 Q).res (slot C (x (r i)) D 1 P) ≫
        pluck C (x (r i)) D P ({x (r i)} ∪ T (r i))) :=
      (long.good_pluck (fun i => (h (r i)).room)).mul (m.good_res 1 (le_refl D) cut)
    refine (Plot.buy_exact.mpr need).congr (fun i => ?_)
    rw [liftFront, (h _).start, (h _).finish, grab, (h _).plain_valid.res_id, Category.comp_id,
      (e i).1, (e i).2.1, (e i).2.2]

theorem good_undo (hw : Frozen u w) (hv : Frozen u v)
    {x : I → ℝ} {d : I → Pole} {p : I → Cut Leg} {T : I → Set ℝ}
    (h : ∀ i, Ratchet (w i) (v i) (x i) (d i) (p i) (T i)) (hp : (Set.range p).Finite) :
    C.R.plot.Good (.basic u) (VP.matrices fun i =>
      undo (w i) (v i) (x i) (d i) (p i) (T i)) :=
  (hv.knot (fun i => {x i})).map (hw.knot (fun i => {x i}))
    ((good_lift hw hv h hp).mono (zero_basic _))
    (good (hv.trim _) (hw.trim _) (fun i => (h i).rev))

end BSD.P4.Gear.Wheel

end OAI.NumberTheory.BirchSwinnertonDyer
