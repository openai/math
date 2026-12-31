module

public import OAI.NumberTheory.Langlands.AG.Grass.Pre
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.QC.Exterior

/-!
# Plücker line and map
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Grass
open CategoryTheory QC

variable {k : Type} [CommRing k] {X Y : Space k} {M N P : QC X}
variable {A : CommAlgCat.{0} k} {r : ℕ}

/-- Determinant of tautological quotient. -/
def pluckerLine (M : QC X) (r : ℕ) : Line (Grass M r) := (hasRank_Q M r).det

/-- Plücker map into projectivized exterior power. -/
def plucker (M : QC X) (r : ℕ) : Grass M r ⟶ ProjB (M.exterior r) :=
  lift (π M r) (M.exterior r) (pluckerLine M r).isLine
    ((q M r).exterior r) ((surjective_q M r).exterior r)

@[reassoc (attr := simp)]
lemma plucker_π : plucker M r ≫ π (M.exterior r) 1 = π M r := rfl

/-- The pullback of O(1) identifies with the Plücker line. -/
def pluckerIso (M : QC X) (r : ℕ) :
    (QC.pull (plucker M r)).obj (ProjB.O1 (M.exterior r)).sheaf ≅
      (pluckerLine M r).sheaf :=
  liftIso ..

lemma pluckerIso_hom :
    (QC.pull (plucker M r)).map (q (M.exterior r) 1) ≫ (pluckerIso M r).hom =
      (q M r).exterior r :=
  liftIso_hom ..

lemma kernel_plucker_app (x : Grass M r A) :
    ((plucker M r).app x).pt.kernel =
      (exteriorPower.map r ((q M r).appL x)).ker := rfl

section

variable (a : Y ⟶ X) {R : QC Y} (hR : R.HasRank r)
    (p : (QC.pull a).obj M ⟶ R) (hp : Surjective p)
/-- Plücker line on a test family. -/
def liftPluckerIso :
    (QC.pull (lift a M hR p hp)).obj (pluckerLine M r).sheaf ≅
      hR.det.sheaf :=
  (exteriorFunctor Y r).mapIso (liftIso ..)

lemma lift_plucker :
    lift a M hR p hp ≫ plucker M r =
      lift a (M.exterior r) hR.isLine_det (p.exterior r) (hp.exterior r) := by
  let b := lift a M hR p hp
  let qb : (QC.pull a).obj M ⟶ (QC.pull b).obj (Q M r) := (QC.pull b).map (q M r)
  have hqb : Surjective qb := (surjective_q M r).pull b
  exact lift_iso a (M.exterior r) ((hasRank_Q M r).pull b).isLine_det
    (qb.exterior r) (hqb.exterior r) _ _ _ (liftPluckerIso a hR p hp)
    ((QC.exterior_comp qb (liftIso a M hR p hp).hom r).symm.trans
      (congrArg (fun t => QC.Hom.exterior t r) (liftIso_hom a M hR p hp)))

end

lemma pre_plucker {f : M ⟶ N} (hf : Surjective f) :
    pre r hf ≫ plucker M r = plucker N r ≫ pre 1 (hf.exterior r) := by
  conv_lhs => unfold pre; rw [lift_plucker]
  unfold plucker
  erw [lift_pre]
  apply lift_kernel
  have e : ((QC.pull (π N r)).map f ≫ q N r).exterior r =
      (QC.pull (π N r)).map (f.exterior r) ≫ (q N r).exterior r :=
    QC.exterior_comp _ _ _
  exact fun _ x => congrArg (fun t => (t.appL x).ker) e

end OAI.NumberTheory.Langlands.AG.Grass
