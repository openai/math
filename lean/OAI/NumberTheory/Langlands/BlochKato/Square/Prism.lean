module

public import OAI.NumberTheory.Langlands.BlochKato.Square.ArrowBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Slot panels and prisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}

namespace Post

open Langlands

variable (P : Post G ι) (A : Slots G ι S)

theorem get_cut_single (i X) :
    (P.cut (Pi.single i X)).get i = (P.get i).cut X := by simp

theorem get_cut_other (i X) :
    (P.cut (Pi.single i X)).get (!i) = P.get (!i) := by cases i <;> simp

/-- A rectangle with one side a slot. -/
def prism (i : Bool) (X : MP G ι) (y : Cut S) :=
  (A.obj (P.get i)).rect (A.obj (P.get (!i))) (A.slot (P.get i) X) y

/-- A slot rectangle. -/
def panel (i : Bool) (X Y : MP G ι) :=
  P.prism A i X (A.slot (P.get (!i)) Y)

theorem panel_comm (i X Y) : P.panel A i X Y = P.panel A (!i) Y X := by
  unfold panel prism
  rw [Bool.not_not,Ivl.rect_comm]

theorem prism_def (i X y) :
    P.prism A i X y = A.slot (P.get i) X ⊗ᵤ y ⊔ (P.box A).lo := by
  rw [P.box_eq _ i]; rfl

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable {A} (h : A.Seams)
include h

theorem has_prism {i y} (hy : (A.obj (P.get (!i))).Has y) (X) :
    (P.box A).Has (P.prism A i X y) := by
  rw [P.box_eq _ i]
  exact (h.mds.has_slot ..).rect hy

theorem has_panel (i X Y) :
    (P.box A).Has (P.panel A i X Y) :=
  P.has_prism h (h.mds.has_slot ..) _

theorem prism_eq {i y} (hy : (A.obj (P.get (!i))).Has y) (X) :
    P.prism A i X y = P.slot A i X ⊓ P.cyl A (!i) y := by
  rw [slot,cyl,cyl,Bool.not_not]
  exact Ivl.rect_eq (h.mds.has_slot ..) hy (A.bare_obj _) (P.apart_objs h _)

theorem panel_eq (i X Y) :
    P.panel A i X Y = P.slot A i X ⊓ P.slot A (!i) Y :=
  P.prism_eq h (h.mds.has_slot ..) _

theorem panel_zero (i Y) : P.panel A i 0 Y = (P.box A).lo := by
  rw [P.panel_eq h,slot_zero,inf_eq_left.mpr (P.has_slot h _ Y).1]

theorem prism_cut (i U X y) :
    (P.cut (Pi.single i U)).prism A i X y =
      P.prism A i (U + X) y ⊔ P.kernel A (Pi.single i U) := by
  rw [prism_def,prism_def,get_cut_single,Slots.slot_cut,sup_assoc,
    sup_eq_right.mpr (P.has_kernel h _).1]
  rfl

theorem panel_cut (i U X Y) :
    (P.cut (Pi.single i U)).panel A i X Y =
      P.panel A i (U + X) Y ⊔ P.kernel A (Pi.single i U) := by
  unfold panel
  rw [P.prism_cut h,get_cut_other]

variable {i : Bool} {y : Cut S}

theorem prism_sup (hy : (A.obj (P.get (!i))).Has y)
    (dy : Apart y (P.get i)) (X X') :
    P.prism A i (X ⊔ X') y = P.prism A i X y ⊔ P.prism A i X' y := by
  rw [prism,h.mds.slot_sup]
  exact Ivl.rect_sup_left _ _ ((A.bare_obj _).has hy)
    (h.mobile.apart_slot dy _) (h.mobile.apart_slot dy _)

theorem apart_opp_slot (i Y) : Apart (A.slot (P.get (!i)) Y) (P.get i) :=
  (h.mobile.apart_slot (Chart.apart_iff.mpr (P.wire_ne _)) _).symm

theorem panel_sup (i X X' Y) :
    P.panel A i (X ⊔ X') Y = P.panel A i X Y ⊔ P.panel A i X' Y :=
  P.prism_sup h (h.mds.has_slot ..) (P.apart_opp_slot h ..) ..

theorem prism_proj (hy : (A.obj (P.get (!i))).Has y)
    (dy : Apart y (P.get i)) {U X} (ue : U + X = U ⊔ X) :
    (P.proj A (Pi.single i U)).image (P.prism A i X y) =
      (P.cut (Pi.single i U)).prism A i X y := by
  rw [P.prism_cut h,P.image_proj h _ (P.has_prism h hy _),ue,P.prism_sup h hy dy,
    sup_comm (P.prism A i U y),sup_assoc,P.kernel_single h,P.prism_eq h hy U,
    (sup_eq_right (a := _ ⊓ _)).mpr inf_le_left]

theorem panel_proj (i) {U X} (ue : U + X = U ⊔ X) (Y) :
    (P.proj A (Pi.single i U)).image (P.panel A i X Y) =
      (P.cut (Pi.single i U)).panel A i X Y := by
  unfold panel
  rw [P.prism_proj h (h.mds.has_slot ..) (P.apart_opp_slot h ..) ue,get_cut_other]

theorem size_panel (i X Y) :
    (P.box A).size (P.panel A i X Y) =
      min (max (P.w i) 0) X.mass * min (max (P.w (!i)) 0) Y.mass := by
  have d := P.apart_opp_slot h i Y
  have d' := (h.mobile.apart_obj (Chart.apart_iff.mpr (P.wire_ne i))).symm
  have e := (d'.symm.prod d.symm).symm
  rw [P.box_eq _ i,panel,prism,Ivl.size_rect (h.mds.has_slot ..) (h.mds.has_slot ..)
    (A.bare_obj _) ((h.mobile.apart_obj e).prod (h.mobile.apart_slot e _)),
    h.mds.size_slot,h.mds.size_slot]
  rfl

end Post

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable (h : A.Seams)
include h

theorem Arrow.panel (ha : Arrow A P Q a) (i X Y) :
    a.image (P.panel A i X Y) ≤ Q.panel A i X Y := by
  rw [P.panel_eq h,Q.panel_eq h]
  exact le_inf ((Cut.image_mono_right inf_le_left).trans (ha.slot ..))
    ((Cut.image_mono_right inf_le_right).trans (ha.slot ..))

theorem Twin.panel_eq (ha : Twin A P Q a) (i X Y) :
    a.image (P.panel A i X Y) = Q.panel A i X Y := by
  rw [P.panel_eq h,Q.panel_eq h,ha.iso.image_inf (P.has_slot h ..),
    ha.slot_eq h,ha.slot_eq h]

omit h [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem epoch_add_sup (u : MP G ι) {j : ι} (hu : u j = 0) (X : Profile G) :
    u + .single j X = u ⊔ .single j X := by
  ext k : 1
  by_cases e : j = k
  · subst k
    simp [hu]
  · simp [e]

end OAI.NumberTheory.Langlands.BlochKato.Square
