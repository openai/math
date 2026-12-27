module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeBox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs

/-!
# The family of branch requests

Each box asks to mark a frequency band to a specified order, for a specified
**branch** over the local evaluation. In H, the base box is in ambient field F
and the branch is determined by an automorphism of F. Here one may also work
on tapes and branches for subfields, at costs reflecting the smaller field.

This is needed because the error in our height bound (from an alternative
packet construction) will have polynomial dependence on the degree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model

open P2

/-- The colors corresponding to extensions of the embedding τ. -/
structure Shade (F : Level) where
  K : IntermediateField ℚ Qbar
  le : K ≤ F.toIntermediateField
  τ : K →ₐ[ℚ] F

namespace Shade

variable {F : Level} (s : Shade F)

def incl : s.K →ₐ[ℚ] F := IntermediateField.inclusion s.le

instance : NumberField s.K := by
  let := FiniteDimensional.of_injective s.incl.toLinearMap s.incl.injective
  exact NumberField.of_module_finite ℚ _

def deg : ℕ := Module.finrank ℚ s.K

lemma deg_pos : 0 < s.deg := Module.finrank_pos

end Shade

def Generators (K : IntermediateField ℚ Qbar) (H : ℝ) : Prop :=
  1 ≤ H ∧ IntermediateField.adjoin ℚ {x | x ∈ K ∧ hgt x ≤ H} = K

namespace Generators
open IntermediateField
variable {K : IntermediateField ℚ Qbar} {H : ℝ}

lemma pos (h : Generators K H) : 0 < H := zero_lt_one.trans_le h.1

lemma of_adjoin {S : Set Qbar} (h₁ : 1 ≤ H) (hh : ∀ x ∈ S, hgt x ≤ H) (h : adjoin ℚ S = K) :
    Generators K H :=
  ⟨h₁, le_antisymm (adjoin_le_iff.mpr (fun _ h => h.1))
    (h.ge.trans (adjoin_le_iff.mpr fun x hx => subset_adjoin ℚ _
      ⟨adjoin_le_iff.mp h.le hx, hh x hx⟩))⟩

lemma exists_bound (K : IntermediateField ℚ Qbar) [NumberField K] :
    ∃ H, Generators K H := by
  have h : K.FG := essFiniteType_iff.mp inferInstance
  obtain ⟨S,hS,h⟩ := fg_def.mp h
  obtain ⟨H,hH⟩ := (hS.image hgt).bddAbove
  exact ⟨max 1 H, of_adjoin (le_max_left ..)
    (fun x hx => (hH (Set.mem_image_of_mem _ hx)).trans (le_max_right ..)) h⟩
end Generators

/-- Absolute constants in the error bound. -/
structure Tariff where
  C : ℝ
  pos : 0 < C
  A : ℕ

namespace Tariff

variable {F : Level} (t : Tariff) (s : Shade F) (H : ℝ) (B : FreqBox)

/-- In place of H's log-root discriminant / 2 plus logarithmic loss. -/
def error : ℝ := t.C * (s.deg : ℝ) ^ t.A * H / B.len

/-- Total price with coordinate volume ρ (on a K-tape!) and tape-width w. -/
def price (ρ w : ℝ) : ℝ := ρ * B.ν * (w + B.h * t.error s H B)

variable {s H} in
lemma error_pos (h : Generators s.K H) : 0 < t.error s H B :=
  div_pos (mul_pos (mul_pos t.pos (pow_pos (Nat.cast_pos.mpr s.deg_pos) _)) h.pos) B.len_pos

lemma price_diff (ρ w w' : ℝ) :
    t.price s H B ρ w' = t.price s H B ρ w + ρ * B.ν * (w'-w) := by
  unfold price
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Tariff
