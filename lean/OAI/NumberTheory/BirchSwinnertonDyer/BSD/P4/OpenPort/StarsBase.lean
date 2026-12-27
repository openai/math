module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortWave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Laws.Subdivision

/-! # Analytic star system on short spans -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.P3.Vol BSD.P3.Stars

/-- Twisted system on short stars. -/
noncomputable def stars (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (Y : Entries S) :
    Subtype (B.stars.Short (1/2)) ⥤ EntCat (Ban ℝ B.R.P.up) := by
  exact ((inlet B S hs).pmY_laws Y).toLaws.system ⋙ PMCat.entire _

theorem stars_subdivision (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (Y : Entries S)
    {C : Type*} [Category* C] [Preadditive C]
    (H : EntCat (Ban ℝ B.R.P.up) ⥤ C) [H.Additive] :
    Subdivision (stars B S hs Y ⋙ H) := by
  exact (Slice.Laws.map (PMCat.entire _ ⋙ H) ((inlet B S hs).pmY_laws Y).toLaws).subdivision


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
