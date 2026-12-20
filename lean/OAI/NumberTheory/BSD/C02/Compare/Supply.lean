module

public import OAI.NumberTheory.BSD.C02.Compare.Pattern
public import OAI.NumberTheory.BSD.C02.Compare.Basecoat
public import OAI.NumberTheory.BSD.C02.Landing.Record
public import OAI.NumberTheory.BSD.C02.Entropy.Request

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open scoped RankCircuits

namespace NF

variable (F : NF) (p : Nat.Primes)

def segFin : Finset F.Pl := (F.finite_Pl p.val).toFinset

theorem coe_segFin : (F.segFin p : Set F.Pl) = F.seg p :=
  Set.Finite.coe_toFinset _

theorem segFin_nonempty : (F.segFin p).Nonempty := by
  rw [← Finset.coe_nonempty, coe_segFin]
  obtain ⟨σ⟩ := (inferInstance : Nonempty (RankCircuits.FinEmb F p))
  exact ⟨⟨p,σ⟩, le_refl p.val⟩

end NF

abbrev Bench.segment (F : NF) (p : Nat.Primes) (s : Scale) (g : Grid) (C : ℝ) : Bench :=
  ⟨F, F.segFin p, F.segFin_nonempty p, s, g, C⟩

class ComparisonAPI : Prop where
  supply : ∃ C : ℝ, 0 < C ∧ ∀ (F : NF) (s : Scale),
    ∃ a : ∀ v : F.Pl, Tower v,
      ∀ p : Nat.Primes, ∃ g : Grid,
        let B := Bench.segment F p s g C
        ∃ (R : Run B) (P : Album B) (cold : Basecoat),
          R.Tuned cold.base ∧ P.Close ∧ P.Valid R ∧ Nonempty (P.Comp R) ∧
          Nonempty (Recording R P (diorama s a) (goals C s a))

end OAI.NumberTheory.BSD.C02
