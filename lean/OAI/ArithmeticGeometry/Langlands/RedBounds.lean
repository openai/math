module

public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.ArithmeticGeometry.Langlands.RedLevel
public import OAI.NumberTheory.Langlands.PNT.AwayDiscBound.AwayDisc

/-!
# Ramification and discriminant bounds on congruence towers: interface
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open PNT Real

class RedBounds : Prop where
  /-- Base and representation unramified implies congruence tower unramified. -/
  unram_sup_level {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ZpMatRep p (AbsGal ℚ) ι) (hc : ρ.barRep.IsContinuous) (K : GField)
    (v : FinPlace ℚ) (m : ℕ) (hv : v.Unram K) (hρ : ρ.barRep.UnramifiedAt v) :
    v.Unram (K ⊔ ρ.level m : GField)
  /-- Fixed finite exceptional set. -/
  outside_sup_level {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ZpMatRep p (AbsGal ℚ) ι) (hc : ρ.barRep.IsContinuous)
    (hr : ρ.barRep.FinitelyRamified) (K : GField) :
    ∃ S, ∀ m, UnramifiedOutside (K ⊔ ρ.level m : GField) S
  /-- Log-root-discriminant at most linear. -/
  logRD_sup_level {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ZpMatRep p (AbsGal ℚ) ι) (hc : ρ.barRep.IsContinuous)
    (hr : ρ.barRep.FinitelyRamified) (K : GField) :
    ∃ c : ℝ, ∀ m : ℕ, 1 ≤ m → logRD (K ⊔ ρ.level m : GField) ≤ c * m
  /-- Bounded away from p. -/
  logRD_away_sup_level {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ZpMatRep p (AbsGal ℚ) ι) (hc : ρ.barRep.IsContinuous)
    (hr : ρ.barRep.FinitelyRamified) (K : GField) :
    ∃ c : ℝ, ∀ m : ℕ, 1 ≤ m →
      ∀ v : FinPlace (K ⊔ ρ.level m : GField), v.p.val = p →
      logRD (K ⊔ ρ.level m : GField) ≤
        (absDiffExp v.Comp : ℝ) / absRamIndex v.Comp * log p + c

namespace ZpMatRep

export RedBounds (unram_sup_level outside_sup_level logRD_sup_level logRD_away_sup_level)

end ZpMatRep
end OAI.ArithmeticGeometry.Langlands
