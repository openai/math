module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch

/-!
# Room's cache layout at a pair of slots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room

open LatticeModifications Supply PIT Emission Galley

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {S : Store} {r : S.Routes} (a : Room K r)

abbrev config : Cache.Config a.raw :=
  ⟨a.plan (cache r), a.plan (big r), fun _ => gap r, fun _ => r.place Lane.gapX⟩

abbrev perch (F G : Face) :=
  a.config.atPair a.U F G a.recd

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room
