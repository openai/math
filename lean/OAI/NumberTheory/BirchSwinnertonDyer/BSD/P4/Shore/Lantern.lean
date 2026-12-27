module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Tidal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Lantern

/-!
# The finite-localization lantern
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Shore
open P2 Common Splice

variable (R : Realization) (p : Nat.Primes) (S : Finset Nat.Primes)

/-- Betti currents on all of Shore. -/
abbrev buoys : Shore R ⥤ ℕᵒᵖ ⥤ R.sat.RAb :=
  { betti R ⋙ currents R p with
    obj X := (currents R p).obj X.B
    map f := (currents R p).map f.betti }

instance : (buoys R p).Additive :=
  inferInstanceAs (betti R ⋙ currents R p).Additive

abbrev wavesArch : waves R p arch ⟶ buoys R p where
  app X := X.waveToBetti p
  naturality _ _ f := Hom.mapWave_waveToBetti p f

/-- Restriction with literal formulas. -/
abbrev shoreward (U : Set Nat.Primes) (F : Shore R ⥤ ℕᵒᵖ ⥤ R.sat.RAb) :
    Restrict R U ⥤ ℕᵒᵖ ⥤ R.sat.RAb :=
  { Restrict.forget R U ⋙ F with obj X := F.obj X.toShore, map f := F.map f.under }

instance (U F) [Functor.Additive F] : (shoreward R U F).Additive :=
  inferInstanceAs (Restrict.forget R U ⋙ F).Additive

abbrev lantern : Lantern (Restrict R S) S R.sat.RAb where
  G := bays R p S
  B := shoreward R S (buoys R p)
  L w := shoreward R S (waves R p (.finite w))
  arch :=
    { app := fun X => X.bayToBetti p (Splaces ℚ S)
      naturality := fun _ _ f => Hom.mapBay_bayToBetti p f.mem }
  fin w :=
    { app := fun X => X.loc p (Splaces ℚ S) (.finite w)
      naturality := fun _ _ f => Hom.mapBay_loc p _ f.mem }

end BSD.P4.Shore

end OAI.NumberTheory.BirchSwinnertonDyer
