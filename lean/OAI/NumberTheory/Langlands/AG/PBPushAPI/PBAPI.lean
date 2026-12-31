module

public import OAI.NumberTheory.Langlands.AG.QC.CohomologyDefs
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.QC.Pow

/-!
# Cohomology of projective bundles

Interface. Stays within the quasi-compact separated setting.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open QC

/-- Cohomology of projective bundles. -/
class PBPushAPI : Prop where
  acyclic {k : Type} [CommRing k] {X : Space k} [QcSepScheme X] {E : QC X}
    {r : ℕ} (he : E.HasRank r) {d : ℤ} (hd : -(r : ℤ) < d) (M : QC X) :
    (((pull (Grass.π E 1)).obj M).twist (ProjB.O1 E) d).AcyclicOver (Grass.π E 1)
  zero {k : Type} [CommRing k] {X : Space k} [QcSepScheme X] {E : QC X}
    {r : ℕ} (he : E.HasRank r) {d : ℤ} (hd : -(r : ℤ) < d) (hn : d < 0) (M : QC X) :
    IsZero ((push (Grass.π E 1)).obj (((pull (Grass.π E 1)).obj M).twist (ProjB.O1 E) d))
  pull_acyclic {k : Type} [CommRing k] {X : Space k} [QcSepScheme X] {E : QC X}
    {r : ℕ} (he : E.HasRank r) (hr : 0 < r) (M : QC X) :
    ((pull (Grass.π E 1)).obj M).AcyclicOver (Grass.π E 1)
  unit {k : Type} [CommRing k] {X : Space k} [QcSepScheme X] {E : QC X}
    [HasPush (Grass.π E 1)]
    {r : ℕ} (he : E.HasRank r) (hr : 0 < r) (M : QC X) :
    IsIso ((pullPushAdj (Grass.π E 1)).unit.app M)

end OAI.NumberTheory.Langlands.AG
