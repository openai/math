module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Ray

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 P3 SharedCat
open scoped SharedCat.Cut

variable {R : Realization} {p : Nat.Primes}
variable {I J : Type}

variable (p I) in
abbrev SBase.rays : RayData I ℝ (SBase p I) := (atlas (RefinedPole p)).rays I Seam

variable (p I) in
abbrev STw.rays : RayData I ℝ (STw p I) :=
  LegTwist.rays (SBase.rays p I) Leg

abbrev Sense.rays (_ : Sense R p I) := STw.rays p I

theorem STw.slice_rays (p : Nat.Primes) (l : I → Leg) :
    (LegTwist.slice l).Rays (SBase.rays p I) (rays p I) :=
  LegTwist.slice_rays _ l

theorem STw.ofTT_ray (p : Nat.Primes) (i : I) (c : Bool) (w : ℝ) :
    ofTT p ((LegTwist.rays ((atlas Pole).rays I Seam) Leg).ray i c w) =
      (rays p I).ray i c w := by
  exact ofTT_unary ..

theorem STw.ofTT_rays (p : Nat.Primes) :
    (TMap.ofHom (ofTT p)).Rays (LegTwist.rays ((atlas Pole).rays I Seam) Leg)
      (rays p I) :=
  fun i x y => ⟨i, x, y, Subtype.ext (ofTT_ray ..), Subtype.ext (ofTT_ray ..)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
