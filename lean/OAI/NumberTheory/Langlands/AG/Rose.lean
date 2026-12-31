module

public import OAI.NumberTheory.Langlands.AG.Blowup.Route
public import OAI.NumberTheory.Langlands.AG.Grass.Kernel
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.QIdeal.Zeros

/-!
# Space of ratios

The rose of a list of functions has full projective fibers over their
common zero set. Equivalently, this is the pullback of the blowup of
affine space at the origin along those functions.

More generally we allow a map from any QC sheaf `M` into the unit.
The rose parametrizes line quotients through which that map factors.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

namespace Rose
open QC

variable {M : QC X} (c : M ⟶ unit X)

def ideal : QIdeal (ProjB M) :=
  imageIdeal (Grass.ι M 1 ≫ (pull (Grass.π M 1)).map c)

def locus : Subsp (ProjB M) := (ideal c).zeros

lemma mem (x : ProjB M A) :
    (locus c).mem x ↔ x.pt.kernel ≤ (c.appL x.base).ker := by
  constructor
  · intro h m hm
    have : c.app x.base m ∈ (ideal c).val x := ⟨⟨m,hm⟩,rfl⟩
    rw [(ideal c).mem_zeros x |>.mp h] at this
    exact this
  · intro h
    apply bot_unique
    rintro _ ⟨⟨m,hm⟩,rfl⟩
    exact h hm

end Rose

variable {M : QC X}

/-- Space of ratios. -/
abbrev Rose (c : M ⟶ QC.unit X) := (Rose.locus c).space

namespace Rose
open QC QIdeal Blowup

variable (c : M ⟶ unit X)

/-- Inclusion into the ambient projective bundle. -/
abbrev ι : Rose c ⟶ ProjB M := (locus c).ι

def π : Rose c ⟶ X := ι c ≫ Grass.π M 1


def stamp : Stamp (Rose c) where
  L := (ProjB.O1 M).pull (ι c)
  e := ((Grass.surjective_q M 1).pull (ι c)).desc ((QC.pull (π c)).map c) (by
    intro A x
    change ((Grass.q M 1).appL x.1).ker ≤ _
    rw [Grass.ker_q]
    exact (mem c x.1).mp x.2)

def route : Route c (π c) where
  s := stamp c
  q := (QC.pull (ι c)).map (Grass.q M 1)
  surj := (Grass.surjective_q M 1).pull _
  fac := Surjective.comp_desc ..

lemma map_route : (route c).map = ι c := Grass.lift_pull _

lemma ideal_stamp : (stamp c).ideal = (imageIdeal c).pull (π c) :=
  (route c).ideal

variable {c} {f : Y ⟶ X}

set_option backward.isDefEq.respectTransparency.types false in
def lift (r : Route c f) : Y ⟶ Rose c :=
  (locus c).lift r.map fun y => (mem ..).mpr fun m hm => by
    change r.q.app y m = 0 at hm
    change ((QC.pull f).map c).app y m = 0
    rw [← r.fac, QC.comp_app, hm, QC.Hom.app_zero]
    rfl

@[reassoc (attr := simp)]
lemma lift_ι (r : Route c f) : lift r ≫ ι c = r.map := rfl

@[reassoc (attr := simp)]
lemma lift_π (r : Route c f) : lift r ≫ π c = f := rfl

def liftIso (r : Route c f) :
    ((stamp c).L.pull (lift r)).sheaf ≅ r.s.L.sheaf :=
  Grass.liftIso f M r.s.L.isLine _ r.surj

lemma liftIso_q (r : Route c f) :
    ((route c).pull (lift r)).q ≫ (liftIso r).hom = r.q :=
  Grass.liftIso_hom f M r.s.L.isLine _ r.surj

lemma liftIso_e (r : Route c f) :
    (liftIso r).hom ≫ r.s.e = ((stamp c).pull (lift r)).e := by
  have := ((route c).pull (lift r)).surj.epi
  apply (cancel_epi ((route c).pull (lift r)).q).mp
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ r.s.e) (liftIso_q r)).trans <|
      r.fac.trans ((route c).pull (lift r)).fac.symm

lemma eq_lift (r : Route c f) (a : Y ⟶ Rose c) (h : a ≫ π c = f)
    (hr : r.s.Regular) : a = lift r := by
  apply (cancel_mono (ι c)).mp
  rw [lift_ι, ← map_route]
  exact ((route c).pull a).map_eq r h hr

end Rose
end OAI.NumberTheory.Langlands.AG
