module

public import OAI.NumberTheory.EffectiveVojta.Transfer.AuxiliaryIntegers
public import OAI.NumberTheory.EffectiveVojta.Transfer.JetTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Arithmetic

/-!
# Transferring the auxiliaries

Denominators, rounding and noise grid.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u}

class AuxiliaryLaws (M : ManySortedModel C) [M.Basic] : Prop where
  zero : Whole (0 : M.Q)
  one : Whole (1 : M.Q)
  mul {x y : M.Q} : Whole x → Whole y → Whole (x * y)
  den (x : M.Q) :
    ∃ r : M.Q, r ≠ 0 ∧ Whole r ∧ M.height r ≤ M.height x ∧ Whole (x * r) ∧
      ∀ v : M.Place .rat, ¬v.IsInf → M.logAbs r v = -max (M.logAbs x v) 0
  rounding (f : M.Cost .rat) :
    (∀ v, 0 ≤ f v) → ∀ (N : M.Z), 0 < N →
      ∃ r : M.Q, r ≠ 0 ∧ M.height r ≤ M.mean f ∧
        ∀ v : M.Place .rat, ¬v.IsInf →
          |M.logAbs r v| ≤ f v ∧ |M.logAbs r v| ≤ v.step + f v / M.ofInt N ∧
          ∀ y, |M.logAbs y v| ≤ f v → ∃ n : M.Z, -N ≤ n ∧ n ≤ N ∧
            |M.logAbs y v + M.ofInt n * M.logAbs r v| ≤ f v / M.ofInt N
  grid : ∃ v : M.Place .rat, ¬v.IsInf ∧ ∀ L : M.R, 0 ≤ L →
    ∃ r : M.Q, Whole r ∧ r ≠ 0 ∧ M.height r ≤ L ∧ |L + M.logAbs r v| ≤ 1

def auxiliaryLaws : ManySortedModel.Event (fun M : ManySortedModel C => ∀ [M.Basic], AuxiliaryLaws M) := by
  at_generic M =>
  intro _
  constructor <;> transfer <;> intro c
  · exact ⟨0, Int.cast_zero⟩
  · exact ⟨1, Int.cast_one⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, Int.cast_mul ..⟩
  · intro x
    obtain ⟨r, hr, hd, hh, hn, he⟩ := OAI.NumberTheory.Vojta.Geometry.Boundary.exists_den x
    refine ⟨r, hr, IsIntegrallyClosed.isIntegral_iff.mp hd, hh,
      IsIntegrallyClosed.isIntegral_iff.mp hn, ?_⟩
    rintro (_ | v) h
    · exact (h rfl).elim
    · exact he v
  · exact World.rounding
  · exact World.grid

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
