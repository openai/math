module

import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker

/-!
# Binary palette shape for twin-slot earnings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F} (b : Spark g)

abbrev duo : Stereo.Twin := ⟨b.slot, b.twin.slot, b.face, b.twin.face⟩

lemma duo_good : b.duo.Good :=
  ⟨(Nat.lt_succ_self _).ne, b.slots, b.twin.slots⟩

def pin : b.face := ⟨b.hub, b.hub_mem⟩

lemma pin_val : b.pin.val = b.hub := rfl

lemma memFace_iff {a : Supply.Col} :
    a ∈ b.face ↔ a.1 = b.slot ∧ a.2 ∈ b.star.names :=
  b.star.mem_face

lemma face_fst (a : b.face) : a.val.1 = b.slot :=
  (b.memFace_iff.mp a.prop).1

lemma face_snd (a : b.face) : a.val.2 ∈ b.star.names :=
  (b.memFace_iff.mp a.prop).2

def again : b.face ≃ b.twin.face where
  toFun a := ⟨(b.twin.slot,a.val.2), b.twin.memFace_iff.mpr ⟨rfl,b.face_snd a⟩⟩
  invFun a := ⟨(b.slot,a.val.2), b.memFace_iff.mpr ⟨rfl,b.twin.face_snd a⟩⟩
  left_inv a := Subtype.ext (Prod.ext (b.face_fst a).symm rfl)
  right_inv a := Subtype.ext (Prod.ext (b.twin.face_fst a).symm rfl)

lemma again_fst (a) : (b.again a).val.1 = b.twin.slot := rfl
lemma again_snd (a) : (b.again a).val.2 = a.val.2 := rfl
lemma again_symm_fst (a) : (b.again.symm a).val.1 = b.slot := rfl
lemma again_symm_snd (a) : (b.again.symm a).val.2 = a.val.2 := rfl
lemma again_pin : b.again b.pin = b.twin.pin := rfl
lemma again_colors (a) : b.colors (b.again a) = b.colors a := rfl

lemma duo_face : b.duo.face = b.union := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
