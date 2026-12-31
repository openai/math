module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Regular
public import OAI.NumberTheory.Langlands.AG.Grass.Lift

/-! # Ratios (quotients through which the ideal factors) -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}
variable {M : QC X}

namespace Blowup
open QIdeal QC

/-- A choice of ratios of the entries (or more generally, line quotient).
The space of all choices is a closed incidence locus in the projectivization.
We don't need its representability. -/
structure Route (c : M ⟶ unit X) (f : Y ⟶ X) where
  s : Stamp Y
  q : (QC.pull f).obj M ⟶ s.L.sheaf
  surj : Surjective q
  fac : q ≫ s.e = (QC.pull f).map c

namespace Route

variable {c : M ⟶ unit X} {f : Y ⟶ X} (r : Route c f)

def pull (g : Z ⟶ Y) : Route c (g ≫ f) where
  s := r.s.pull g
  q := (QC.pull g).map r.q
  surj := r.surj.pull g
  fac := congrArg ((QC.pull g).map) r.fac

lemma ideal : r.s.ideal = (imageIdeal c).pull f := by
  rw [Stamp.ideal, ← r.surj.imageIdeal_comp, r.fac, imageIdeal_pull]

def map : Y ⟶ ProjB M := Grass.lift f M r.s.L.isLine _ r.surj

@[reassoc (attr := simp)]
lemma map_π : r.map ≫ Grass.π M 1 = f := rfl

lemma map_pull (g : Z ⟶ Y) : (r.pull g).map = g ≫ r.map := rfl


lemma map_eq {f' : Y ⟶ X} (r' : Route c f') (h : f = f')
    (hrs : r'.s.Regular) : r.map = r'.map := by
  subst f'
  apply Grass.lift_iso _ _ _ _ _ _ _ _ (hrs.iso (r.ideal.trans r'.ideal.symm))
  apply hrs.hom_ext
  rw [Category.assoc, hrs.iso_hom, r.fac, r'.fac]

/-- Route from a regular stamp. -/
def ofRegular (t : Stamp Y) (ht : t.Regular)
    (he : (imageIdeal c).pull f = t.ideal) : Route c f where
  s := t
  q := ht.div ((QC.pull f).map c) he.le
  surj := ht.surjective_div ((QC.pull f).map c) he
  fac := ht.div_e ((QC.pull f).map c) he.le

end Route
end Blowup
end OAI.NumberTheory.Langlands.AG
