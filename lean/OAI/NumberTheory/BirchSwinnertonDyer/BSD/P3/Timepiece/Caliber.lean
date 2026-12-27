module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Caliber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Integers

/-!
Model of the two fields, common to Timepiece as well as to much of the project.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece

open BSDSpec.Timepiece
open Common.Hodge

abbrev caliber (p : Nat.Primes) : Caliber p where
  C := Cp p
  emb := algebraMap _ _
  isometry_emb := algebraMap_isometry _ _
  dense_emb := Cp.denseRange p
  smul_emb := Cp.smul_algebraMap
  T := Tilt p
  coord := Tilt.coord
  compat := Tilt.coord_succ_pow
  classify := (tiltModel p).classify
  norm_coord := Tilt.norm_sharp
  coord_add := Tilt.tendsto_coord_add
  coord_smul g x n := Tilt.coord_smul n g x
  charInt := inferInstanceAs (CharP (TiltInt p) p)
  perfectInt := inferInstanceAs (PerfectRing (TiltInt p) p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece
