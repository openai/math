module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ArchDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods.FactsProof

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

variable (A : AV ℚ)

theorem archFacts [A.BlochSetup] : A.ArchFacts := by
  exact P4.Periods.archFacts A

/-- All sufficiently divisible multipliers give the bounded lifting property. -/
theorem exists_isBlochMult (Q : Fin A.rank → A.dual.pts ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, 0 < m → d ∣ m → A.IsBlochMult Q m := by
  exact P4.Periods.exists_isBlochMult A Q

/-- One can complete arbitrary lift choices with a real frame. -/
theorem nonempty_archFrame (Q : Fin A.rank → A.dual.pts ℚ) {m : ℕ} (h : Even m)
    (lifts : Fin A.rank → (A.bloch (m • Q)).pts ℚ) :
    Nonempty (A.ArchFrame (m • Q) lifts) := by
  exact P4.Periods.frame A Q h lifts

theorem exists_blochSetup_dvd :
    ∃ s : A.BlochSetup, A.dual.torsCount ∣ s.m := by
  exact P4.Periods.exists_setup A

/-- Default setup (with multiplier divisible by the rational torsion order on the dual). -/
noncomputable instance (priority := low) defaultBlochSetup : A.BlochSetup :=
  A.exists_blochSetup_dvd.choose

theorem torsCount_dvd_default : A.dual.torsCount ∣ A.blochMult :=
  A.exists_blochSetup_dvd.choose_spec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
