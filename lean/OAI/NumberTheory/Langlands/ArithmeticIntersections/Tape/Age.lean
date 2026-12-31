module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction

/-!
# Generic age tails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

open Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L}

def ageGeneric (t : Tape P L) (B : Box L) (w x : ℝ) : (t.S B w).Cut :=
  if h : 0 < x then
    (t.resG B ⟨B.band,min x B.age,lt_min h B.pos⟩ w).ker
  else ⊤

variable {t : Tape P L} (ht : t.Valid)

theorem ageGeneric_zero (B w) : t.ageGeneric B w 0 = ⊤ := by simp [ageGeneric]

include ht

theorem Valid.ageGeneric_age (B w) : t.ageGeneric B w B.age = ⊥ := by
  have e : (⟨B.band,min B.age B.age,lt_min B.pos B.pos⟩ : Box L) = B := by
    ext <;> simp
  rw [ageGeneric,dite_eq_left B.pos,e,ht.res_selfG,Mor.ker_aid]

theorem Valid.ageGeneric_anti (B w) : Antitone (t.ageGeneric B w) := by
  intro x y le
  by_cases hx : 0 < x
  · have hy := hx.trans_le le
    let Y : Box L := ⟨B.band,min y B.age,lt_min hy B.pos⟩
    rw [ageGeneric, ageGeneric, dite_eq_left hx, dite_eq_left hy,
      ← ht.res_resG w (show Y ≤ B from ⟨le_rfl,min_le_right ..⟩)
        (show (⟨_,_,lt_min hx B.pos⟩ : Box L) ≤ Y from
          ⟨le_rfl, min_le_min le le_rfl⟩)]
    apply Mor.ker_le_seq
  · unfold ageGeneric
    rw [dite_eq_right hx]
    exact le_top

theorem Valid.sp_ageGeneric {p} (hp : p ∈ t.uses) (B w a b x) :
    P.sp p a b (t.S B w) (t.ageGeneric B w x) = t.ageTail p B w a b x := by
  unfold ageGeneric ageTail
  split
  · unfold resG resR
    rw [← Mor.pull_bot, ht.places.sp_pull hp, ht.places.sp_bot hp, Mor.pull_bot]
    apply ht.resR_epic hp
    exact ⟨le_rfl,min_le_right ..⟩
  · exact ht.places.sp_top hp ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape
