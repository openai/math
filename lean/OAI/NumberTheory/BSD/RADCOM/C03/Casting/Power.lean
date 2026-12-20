module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Defs
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Power

/-!
# Power layout for casting

The only tensor interaction concerning the realizations that we
need to expose directly: powers of an individual register, including
slot cylinders.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

open OAI.NumberTheory.HeckeWeil AR G
open Sheet

variable {P : Type} {ν : P → ℝ} {W : Coh}
variable (S : Stage ν) (shift : P → ℝ → W.C.Ob → W.C.Ob)
variable [W.G.Linear ℚ]

/-- Coordinated decks on all powers of an individual register. -/
structure Power (A : S.F) (B : W.C.Ob) where
  rank : W.r B = 1
  pow (n : ℕ) : Deck S shift (powReg A n) (B^n)

  act_par (n m k : ℕ) (e : n + m = k) (g h) :
    (pow k).act
        ((powGlue A n m k e)⁻¹ᵍ ≫ᵍ g ⊠ᵍ h ≫ᵍ powGlue A n m k e) =
      (pow n).act g * (pow m).act h

  act_swap (n m k : ℕ) (e : n + m = k) :
    (pow k).act
        ((powGlue A n m k e)⁻¹ᵍ ≫ᵍ S.F.swap _ _ ≫ᵍ
          powGlue A m n k ((Nat.add_comm ..).trans e)) =
      (B^n).swap (B^m)

  raw_right (n m k : ℕ) (e : n + m = k) {x} : IsInd x →
    (pow k).raw.cut (powGlue A n m k e ▷ᵍ (x ⊗ᵍ 0)) =
      (pow n).raw.cut x * (W.η.ob (B^m)).full

  cut_right (I : Slots) (n m k : ℕ) (e : n + m = k) {x} : IsInd x →
    ((pow k).slots I).cut (
      (S.F.assoc _ _ _ ≫ᵍ S.F.id (S.F.copy I) ⊠ᵍ powGlue A n m k e) ▷ᵍ (x ⊗ᵍ 0)) =
    ((W.η.ob (B^n)).tensorJoinRight (W.η.ob (B^m)) I).map
      (((pow n).slots I).cut x * (W.η.ob (B^m)).full)

/-- All required casting supplies on a stage in one category. -/
structure Supply : Prop where
  deck (A : S.F) : ∃ B, W.r B = 1 ∧ Nonempty (Deck S shift A B)
  power (A : S.F) : ∃ B, Nonempty (Power S shift A B)

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
