module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.EndgameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Geography
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.FormalRangeReach

/-!
# Formal Laurent comparison transfer over number fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K] {J : Finset ℝ}

/-- The coprime Laurent conclusion for formal interiors in the full range. -/
def FCubed (A : Atlas K S) (D : Sheet C) (J : Finset ℝ) : Prop :=
  ∀ (v : FPlace K) (M : FRep (GalAbs (Place.finite v).Completion)),
    Nat.Coprime (Nat.card M.obj) v.p →
    Attains ((J.card : ℤ)-1) (A.anyAlphaC .f D J (.finite v) M)

theorem geographic_fcubed
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)
    (two : ⟨2, Nat.prime_two⟩ ∈ S)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (_ne : J.Nonempty)
    (hr : ∀ (T : Finset Nat.Primes), ⟨2, Nat.prime_two⟩ ∈ T →
      ∀ (J : Finset ℝ), ↑J ⊆ C.model.axes → J.Nonempty → FCubed (rational T) D J) :
    FCubed (geographic i h r) D J := by
  intro w M away
  let v := w.below ℚ
  have input : (formalReach D).Input (.finite v) (fun T => T.erase v.p) (J.card - 1) := by
    intro T two _ L room N n
    have le : (J.card : ℤ) - 1 ≤ (L.card : ℤ) - 1 := by have := room.le; omega
    have ne : L.Nonempty := Finset.card_pos.mp (by have := room.ten; omega)
    exact (hr T two L room.live ne v _ (n.supported.coprime (by simp)).symm).lower le
  exact (formalReach D).at_geographic two live le_rfl i h r (.finite w) input M
    (restrict_away v.p (by rwa [FPlace.p_below]))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
