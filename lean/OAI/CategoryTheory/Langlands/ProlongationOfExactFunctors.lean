module

public import OAI.CategoryTheory.Langlands.ProlongationTensor
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.Ac.Quiver.TIso
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Prolongation of length-preserving exact functors
-/

public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac ENNReal

universe u

variable {C D : Ac.{u}} [Abel C] [Abel D] [Measured C] [Measured D]

namespace SeqA

variable {F : AF C D}

theorem live_map (h : F.Scales 1) (X : SeqA C) (i) :
    live (map F X) i = live X i := by
  have hrk {A B : C} (f : Mor A B) : (len D).rk (F.map f) = (len C).rk f := by
    calc
      _ = (len D).rk (F.map f.factor ≫ₐ F.map f.range.incl) := by
        rw [← F.map_seq, Mor.factor_incl]
      _ = _ := by
        rw [(len D).rk_epic_seq (h.exact.map_epic f.factor_epic),
          (len D).rk_monic (h.exact.map_monic f.range.incl_monic), h.len_eq]
        rfl
  simp [live,hrk]

theorem length_map (h : F.Scales 1) (X : SeqA C) :
    length D (map F X) = length C X := by
  simp only [length_eq,live_map h]

end SeqA

namespace Prolongation

variable [Serre.Available.{u}]

section AF

variable (F : AF C D) (h : F.Scales 1)

include h

theorem invertsWeak :
    ((SeqA.map F).seq (Q D)).Inverts (SeqA.length C).serre.Weak :=
  Serre.inverts ((SeqA.shape.map_exact h.exact).seq (Q_exact D)) fun X hX =>
    ((quotient D).null_iff_isZero _).mp (show SeqA.length D (SeqA.map F X) = 0 from
      (SeqA.length_map h X).trans hX)

@[expose, instance_reducible]
def map : AF (Prolongation C) (Prolongation D) :=
  (quotient C).desc ((SeqA.map F).seq (Q D)) (invertsWeak F h)

theorem map_Q_map {X Y : SeqA C} (f : Mor X Y) :
    (map F h).map ((Q C).map f) = (Q D).map ((SeqA.map F).map f) :=
  (quotient C).desc_map _ _ _

theorem map_exact : (map F h).Exact :=
  (quotient C).desc_exact _ _ ((SeqA.shape.map_exact h.exact).seq (Q_exact D))

theorem length_map (X : Prolongation C) :
    length D (map F h X) = length C X :=
  SeqA.length_map h (repr X)

end AF

variable [Tensor C] [TensorMeasured C] [Tensor D] [TensorMeasured D]
    (F : TFun C D) (h : F.toAF.Scales 1)

include h

@[expose, instance_reducible]
def mapT : TFun (Prolongation C) (Prolongation D) :=
  (quotient C).descT (monoidal C) ((SeqA.shape.mapT F).seq (QT D)) (invertsWeak F.toAF h)

theorem mapT_toAF : (mapT F h).toAF = map F.toAF h := rfl

theorem mapT_mul (X Y : SeqA C) :
    ((mapT F h).mul (Q C X) (Q C Y)).hom =
      (Q D).map ((SeqA.shape.mapT F).mul X Y).hom :=
  Mor.aid_seq ((Q D).map ((SeqA.shape.mapT F).mul X Y).hom)

theorem mapT_unit :
    (mapT F h).unit.hom = (Q D).map (SeqA.shape.mapT F).unit.hom :=
  Mor.aid_seq ((Q D).map (SeqA.shape.mapT F).unit.hom)

omit h in
theorem incT_mul (X Y : C) :
    ((incT C).mul X Y).hom = (Q C).map ((SeqA.shape.constT C).mul X Y).hom :=
  Mor.aid_seq ((Q C).map ((SeqA.shape.constT C).mul X Y).hom)

omit h in
theorem incT_unit :
    (incT C).unit.hom = (Q C).map (SeqA.shape.constT C).unit.hom :=
  Mor.aid_seq ((Q C).map (SeqA.shape.constT C).unit.hom)


def QTIso : TI ((QT C).seq (mapT F h)) ((SeqA.shape.mapT F).seq (QT D)) where
  app _ := IsoA.refl _
  natural {X Y} f := by
    rw [IsoA.refl_hom,IsoA.refl_hom,Mor.aid_seq,Mor.seq_aid]
    exact map_Q_map F.toAF h f
  mul X Y := by
    rw [IsoA.refl_hom,IsoA.refl_hom,IsoA.refl_hom,tMap_aid,Mor.aid_seq,Mor.seq_aid]
    change _ ≫ₐ (mapT F h).map (aid _) = _
    rw [AF.map_aid,Mor.seq_aid]
    rfl
  unit := by
    rw [IsoA.refl_hom,Mor.seq_aid]
    change _ ≫ₐ (mapT F h).map (aid _) = _
    rw [AF.map_aid,Mor.seq_aid]
    rfl

@[simp] theorem QTIso_app_hom (X : SeqA C) : ((QTIso F h).app X).hom = aid _ := by rfl

open TFun.TIso

def incTIso : TI ((incT C).seq (mapT F h)) (F.seq (incT D)) :=
  (assoc _ _ _).trans <| ((QTIso F h).pre (SeqA.shape.constT C)).trans <|
  (assoc _ _ _).symm.trans <| ((SeqA.shape.constTIso F).post (QT D)).trans (assoc _ _ _)

theorem incTIso_app_hom (X : C) :
    ((incTIso F h).app X).hom = (Q D).map ((SeqA.shape.constAI F.toAF).app X).hom := by
  simp [incTIso]
  exact Mor.aid_seq ((Q D).map ((SeqA.shape.constAI F.toAF).app X).hom)

end Prolongation
end OAI.CategoryTheory.Langlands
