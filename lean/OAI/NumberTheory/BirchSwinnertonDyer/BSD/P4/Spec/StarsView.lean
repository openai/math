module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.System

/-! # Light accessor for the kinetic systems -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec.Ports

namespace BSD.P4.Spec
open Depth P3.Vol

noncomputable def starsViewAdd (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    Entries S ⥤+ (Test ⥤ EntCat (Ban ℂ B.R.P.up)) := by
  exact ⟨system B S hs, inferInstanceAs (system B S hs).Additive⟩

abbrev starsView (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    Entries S ⥤ Test ⥤ EntCat (Ban ℂ B.R.P.up) :=
  (starsViewAdd B S hs).obj

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
