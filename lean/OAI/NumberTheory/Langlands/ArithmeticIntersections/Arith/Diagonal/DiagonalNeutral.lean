module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
public import OAI.NumberTheory.Langlands.UFrame.SeqDiagonal
public import OAI.NumberTheory.Langlands.TensorTransformations

/-!
# Diagonal compatibility on neutrals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal

open scoped Ac


variable {I : Type} {U : UFrame I} {R S : Arith} [NeutralTensor R] [NeutralTensor S]
  {p : Passage U (fun _ => R) S} {m : Map R S}

omit [NeutralTensor R] [NeutralTensor S] in
private lemma hom_congr {A B} {b c : Bridge p A B} (e : b = c) :
    b.iso.hom = c.iso.hom := by subst c; rfl

def neutralIso (d : Diagonal p m) (X : R.N) :
    IsoA (p.neutralT (U.diagT R.N X)) (d.strong.neutral X) :=
  let e := (d.bridge (R.ofN X)).iso
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

def neutralTI (d : Diagonal p m) : TI ((U.diagT R.N).seq p.neutralT) d.strong.neutral where
  app := d.neutralIso
  natural {X Y} f :=
    ((d.neutralIso X).hom_seq_eq_iff.mpr (d.mor _ _ (R.nObj.map f)).symm).symm
  mul X Y := by
    let D := U.diagT R.N
    let e := p.neutralT.mul (D X) (D Y)
    change (e.hom ≫ₐ p.neutralT.map (aid _)) ≫ₐ _ = _
    erw [AF.map_aid, Mor.seq_aid, e.hom_seq_eq_iff]
    have h : (d.neutralIso (X ⊗ₒ Y)).hom =
        (e.inv ≫ₐ (d.neutralIso X).hom ⊗ₐ (d.neutralIso Y).hom) ≫ₐ (d.strong.neutral.mul X Y).hom :=
      hom_congr (d.tensor (R.ofN X) (R.ofN Y))
    exact h.trans (Mor.seq_assoc ..)
  unit := by
    change (p.neutralT.unit.hom ≫ₐ p.neutralT.map (aid _)) ≫ₐ _ = _
    erw [AF.map_aid, Mor.seq_aid, IsoA.hom_seq_eq_iff]
    exact hom_congr d.unit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal
