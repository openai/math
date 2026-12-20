module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire

/-! # A simple padded encoding into any sufficiently long code -/

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

variable {n : ℕ} {α : Type} [Bus α] [Finite (Pin α)] (h : width α ≤ n)

/-- Zero-pad the standard bit presentation of a bus. -/
def enc (_h : width α ≤ n) (a : α) : Bits n := fun i =>
  if hi : i.val < width α then send a ((Finite.equivFin (Pin α)).symm ⟨i.val, hi⟩)
  else false

/-- Its partial inverse, rejecting non-codewords. -/
def dec (u : Bits n) : Option α :=
  let b : Pin α → Bool := fun q => u ((Finite.equivFin (Pin α) q).castLE h)
  let z := decode? α b
  if hz : z.isSome then
    if enc h (z.get hz) = u then z else none
  else none

@[simp] theorem dec_enc (a : α) : dec h (enc h a) = some a := by
  have g : decode? α (fun q => enc h a ((Finite.equivFin (Pin α) q).castLE h)) =
      some a := (decode_eq ..).mpr <| by
        funext p
        let j := Finite.equivFin (Pin α) p
        have hp : (j.castLE h).val < width α := j.isLt
        unfold enc
        erw [dite_eq_left hp]
        change send a ((Finite.equivFin (Pin α)).symm j) = send a p
        exact congrArg (send a) (Equiv.symm_apply_apply _ _)
  simp [dec, g]

theorem dec_eq {u : Bits n} {a : α} : dec h u = some a ↔ u = enc h a := by
  refine ⟨?_, fun e => e ▸ dec_enc ..⟩
  simp only [dec]; generalize decode? α _ = z
  cases z <;> simp
  rintro e rfl; exact e.symm

theorem enc_injective : Function.Injective (enc h) :=
  fun _ _ e => Option.some.inj (by simpa using congrArg (dec h) e)

@[wire_rule] theorem Gates.enc_zero : Gates (enc h) 0 := by
  unfold enc
  wire; oom

@[wire_rule] theorem Gates.dec_bound [Ready α] :
    Gates (dec h) (2 ^ 24 * (1 + n)) := by
  unfold dec; wire; oom

/-- Decoding lets us replace summation over a bus by summation over bit vectors. -/
theorem sum_dec {M : Type*} [AddCommMonoid M] [Fintype α] (f : Option α → M)
    (zero : f none = 0) :
    ∑ u, f (dec h u) = ∑ a, f (some a) := by
  symm
  apply Fintype.sum_of_injective _ (enc_injective h)
  · intro u hu
    cases e : dec h u with
    | none => exact zero
    | some a => exact False.elim (hu ⟨a, ((dec_eq h).mp e).symm⟩)
  · simp

end OAI.NumberTheory.HeckeWeil.Flats
