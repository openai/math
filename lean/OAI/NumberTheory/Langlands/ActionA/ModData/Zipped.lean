module

public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.Active.ActiveMore
public import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Active calculus from an action

Given `zip`, a module structure on a realization functor F, right
whiskering extends canonically to arbitrary active arrows.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ActionA.ModData

open scoped Ac

variable {A C : Ac} [Tensor A] {F : AF A C} {T : ActionA C A}
  (z : (regular A).ModData T F)

/-- A spelling with endpoints in tensor notation. -/
def zip (X Y) : IsoA (T (F X) Y) (F (X ⊗ₒ Y)) := z.move X Y

lemma zip_natural {X X' Y Y' : A} (f : Mor X X') (g : Mor Y Y') :
    T.map (F.map f) g ≫ₐ (z.zip _ _).hom =
      (z.zip _ _).hom ≫ₐ F.map (f ⊗ₐ g) := z.natural ..

lemma zip_assoc (X Y Z : A) :
    T.map (z.zip X Y).hom (aid Z) ≫ₐ (z.zip _ _).hom ≫ₐ F.map (tAssoc X Y Z).hom =
      (T.assoc _ _ _).hom ≫ₐ (z.zip _ _).hom :=
  z.assoc ..

lemma zip_unit (X : A) :
    (z.zip _ _).hom ≫ₐ F.map (tRUnit X).hom = (T.unit (F X)).hom := z.unit X

variable {X X' : A}

def wr (f : Mor (F X) (F X')) (Y : A) :=
  (z.zip X Y).inv ≫ₐ T.map f (aid Y) ≫ₐ (z.zip _ _).hom

lemma wr_eq (f : Mor (F X) (F X')) (Y : A) :
    (z.zip _ _).hom ≫ₐ z.wr f Y = T.map f (aid Y) ≫ₐ (z.zip _ _).hom := by
  rw [wr, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]

lemma zip_left (X) {Y Y' : A} (g : Mor Y Y') :
    (z.zip _ _).hom ≫ₐ F.map (X ◁ₐ g) =
      T.map (aid _) g ≫ₐ (z.zip _ _).hom := by
  simpa only [AF.map_aid] using (z.zip_natural (aid X) g).symm

lemma wr_nat {Y Y' : A} (f : Mor (F X) (F X')) (g : Mor Y Y') :
    z.wr f Y ≫ₐ F.map (X' ◁ₐ g) = F.map (X ◁ₐ g) ≫ₐ z.wr f Y' := by
  apply (z.zip X Y).hom_isIso.cancel_left.mp
  rw [raₐ% wr_eq, zip_left, raₐ% zip_left, wr_eq]
  rw [← Mor.seq_assoc, ← T.map_seq, Mor.seq_aid, Mor.aid_seq]
  rw [← Mor.seq_assoc (T.map (aid _) g), ← T.map_seq, Mor.aid_seq, Mor.seq_aid]

lemma wr_assoc (f : Mor (F X) (F X')) (Y Z : A) :
    z.wr (z.wr f Y) Z ≫ₐ F.map (tAssoc X' Y Z).hom =
      F.map (tAssoc X Y Z).hom ≫ₐ z.wr f (Y ⊗ₒ Z) := by
  apply (z.zip _ _).hom_isIso.cancel_left.mp
  rw [raₐ% wr_eq]
  have h : (T.map (z.zip X Y).hom (aid Z)).IsIso :=
    ((T.right Z).iso (z.zip X Y)).hom_isIso
  apply h.cancel_left.mp
  rw [raₐ% zip_assoc, wr_eq]
  rw [← Mor.seq_assoc, ← T.map_seq, wr_eq, T.map_seq, Mor.seq_assoc,
      zip_assoc, raₐ% T.assoc_nat, tMap_aid]

def active : Active F where
  wr := z.wr
  wr_seq f g Y := by
    apply (z.zip _ _).hom_isIso.cancel_left.mp
    rw [wr_eq, raₐ% wr_eq, wr_eq]
    rw [← Mor.seq_assoc (T.map f _), ← T.map_seq, Mor.aid_seq]
  wr_add f g Y := by rw [wr, T.add_map, Mor.add_seq, Mor.seq_add]; rfl
  wr_passive f Y := by
    apply (z.zip _ _).hom_isIso.cancel_left.mp
    rw [wr_eq]
    exact z.zip_natural f (aid Y)
  wr_natural := z.wr_nat
  wr_unit f := by
    apply (z.zip _ _).hom_isIso.cancel_left.mp
    rw [raₐ% wr_eq, zip_unit, raₐ% zip_unit, T.unit_nat]
  wr_assoc := z.wr_assoc

lemma zip_right (f : Mor (F X) (F X')) (Y) :
    (z.zip _ _).hom ≫ₐ z.active.wr f Y = T.map f (aid Y) ≫ₐ (z.zip _ _).hom :=
  z.wr_eq f Y

end OAI.NumberTheory.Langlands.ActionA.ModData
