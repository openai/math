module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalTorAnti
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorPres.TorPresTensor

/-!
# Compatibility of reversal with the bundle action on torsion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

variable (A B : R.Bundle) {X Y : R.C} [IsTorsion X] [IsTorsion Y] (P : TorPres X)

theorem mulBundle_square :
    ((r.pres P).left (r.bundle A)).i ≫ₐ (r.mulBundle A P.A).hom =
      (r.mulBundle A P.B).hom ≫ₐ (r.pres (P.left A)).i := by
  simpa only [map_aid] using! r.mulBundle_nat A P.A A P.B (aid _) P.i

def torMulAux : IsoA ((r.bundle A).obj ⊗ₒ r.tor X) (r.tor (A.obj ⊗ₒ X)) :=
  TorPres.iso ((r.pres P).left (r.bundle A)) (r.pres (P.left A))
    (r.mulBundle A P.B) (r.mulBundle A P.A) (r.mulBundle_square A P)

private theorem torMulAux_comm :
    ((r.pres P).left (r.bundle A)).Comm (r.pres (P.left A))
      (r.mulBundle A P.B).hom (r.mulBundle A P.A).hom (r.torMulAux A P).hom :=
  TorPres.comm_iso ..

private theorem torMulAux_nat (f : Mor A.obj B.obj) {Q : TorPres Y} {a b g} (h : P.Comm Q a b g) :
    r.map A B f ⊗ₐ r.tmap g ≫ₐ (r.torMulAux A P).hom =
    (r.torMulAux B Q).hom ≫ₐ r.tmap (f ⊗ₐ g) :=
  (((r.comm_pres h).tensor_left (r.bundle B) (r.bundle A) (r.map A B f)).seq
    (r.torMulAux_comm A P)).eq
    ((r.torMulAux_comm B Q).seq (r.comm_pres (h.tensor_left A B f)))
    (r.mulBundle_nat A P.A B Q.A f a)

def torMul (A : R.Bundle) (X : R.C) [IsTorsion X] :
    IsoA ((r.bundle A).obj ⊗ₒ r.tor X) (r.tor (A.obj ⊗ₒ X)) :=
  r.torMulAux A (.chosen X)

private theorem torMul_eq : r.torMul A X = r.torMulAux A P := by
  refine TorPres.constant (r.torMulAux A) ?_ _ P
  intro P Q a b h
  exact IsoA.ext (by simpa [map_aid] using r.torMulAux_nat A A P (aid _) h)

theorem torMul_comm :
    ((r.pres P).left (r.bundle A)).Comm (r.pres (P.left A))
      (r.mulBundle A P.B).hom (r.mulBundle A P.A).hom (r.torMul A X).hom := by
  rw [r.torMul_eq A P]
  exact r.torMulAux_comm A P

theorem torMul_nat (f : Mor A.obj B.obj) (g : Mor X Y) :
    r.map A B f ⊗ₐ r.tmap g ≫ₐ (r.torMul A X).hom =
    (r.torMul B Y).hom ≫ₐ r.tmap (f ⊗ₐ g) := by
  induction g using TorPres.lift_induction with
  | _ P Q a b g h =>
    rw [r.torMul_eq A P, r.torMul_eq B Q]
    exact r.torMulAux_nat A B P f h

theorem torMul_markOf :
    (r.bundle A).obj ◁ₐ r.markOf P ≫ₐ (r.torMul A X).hom =
      (r.mulBundle A P.A).hom ≫ₐ r.markOf (P.left A) :=
  (r.torMul_comm A P).right

theorem torMul_assoc :
    (r.mulBundle A B).hom ▷ₐ r.tor X ≫ₐ (r.torMul (A.tensor B) X).hom ≫ₐ
      r.tmap (tAssoc A.obj B.obj X).inv =
    (tAssoc _ _ _).hom ≫ₐ (r.bundle A).obj ◁ₐ (r.torMul B X).hom ≫ₐ
      (r.torMul A (B.obj ⊗ₒ X)).hom :=
  let P := TorPres.chosen X
  let Q := r.pres P
  let C := (r.bundle A).tensor (r.bundle B)
  ((Q.comm_id.tensor_left C (r.bundle (A.tensor B)) (r.mulBundle A B).hom).seq
    ((r.torMul_comm (A.tensor B) P).seq
      (r.comm_pres (P.comm_assoc_left A B).inv))).eq
    ((Q.comm_assoc_left (r.bundle A) (r.bundle B)).seq
      (((r.torMul_comm B P).tensor_left (r.bundle A) (r.bundle A) (aid _)).seq
        (r.torMul_comm A (P.left B))))
    (r.mulBundle_assoc A B P.A)

theorem torMul_unit :
    r.unitBundle.hom ▷ₐ r.tor X ≫ₐ (r.torMul R.unit X).hom ≫ₐ r.tmap (tLUnit X).inv =
      (tLUnit (r.tor X)).hom :=
  let P := TorPres.chosen X
  let Q := r.pres P
  ((Q.comm_id.tensor_left S.unit (r.bundle R.unit) r.unitBundle.hom).seq
    ((r.torMul_comm R.unit P).seq (r.comm_pres P.comm_lunit.inv))).eq
    Q.comm_lunit (r.mulBundle_lunit P.A)

theorem torBounce_mul :
    (r.bounceBundle A).hom ⊗ₐ (r.torBounce X).hom ≫ₐ
      (r.symm.torMul (r.bundle A) (r.tor X)).hom ≫ₐ
      r.symm.tmap (r.torMul A X).inv = (r.torBounce (A.obj ⊗ₒ X)).hom :=
  let P := TorPres.chosen X
  (((r.comm_torBounce P).tensor_left A (r.symm.bundle (r.bundle A))
    (r.bounceBundle A).hom).seq
    ((r.symm.torMul_comm (r.bundle A) (r.pres P)).seq
      (r.symm.comm_pres (r.torMul_comm A P).inv))).eq
    (r.comm_torBounce (P.left A)) (r.bounceBundle_mul A P.B)

/-! ## The variant with the bundle on the right -/

def torMulRight (X : R.C) [IsTorsion X] (A : R.Bundle) :
    IsoA (r.tor X ⊗ₒ (r.bundle A).obj) (r.tor (X ⊗ₒ A.obj)) :=
  (tBraid _ _).symm.trans ((r.torMul A X).trans (r.torIso (tBraid A.obj X).symm))

private theorem braid_move :
    (tBraid _ _).inv ≫ₐ (r.mulBundle A B).hom ≫ₐ
      r.map (B.tensor A) (A.tensor B) (tBraid A.obj B.obj).inv =
    (r.mulBundle B A).hom := by
  rw [mulBundle_braid, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]

theorem torMulRight_comm :
    ((r.pres P).right (r.bundle A)).Comm (r.pres (P.right A))
      (r.mulBundle P.B A).hom (r.mulBundle P.A A).hom (r.torMulRight X A).hom := by
  rw [← r.braid_move A P.B, ← r.braid_move A P.A]
  exact ((r.pres P).comm_braid_left (r.bundle A)).inv.seq
    ((r.torMul_comm A P).seq (r.comm_pres (P.comm_braid_left A).inv))

theorem torMulRight_markOf :
    r.markOf P ▷ₐ (r.bundle A).obj ≫ₐ (r.torMulRight X A).hom =
      (r.mulBundle P.A A).hom ≫ₐ r.markOf (P.right A) :=
  (r.torMulRight_comm A P).right

theorem torMulRight_nat (f : Mor X Y) (g : Mor A.obj B.obj) :
    r.tmap f ⊗ₐ r.map A B g ≫ₐ (r.torMulRight X A).hom =
    (r.torMulRight Y B).hom ≫ₐ r.tmap (f ⊗ₐ g) := by
  induction f using TorPres.lift_induction with
  | _ P Q a b f h =>
    exact (((r.comm_pres h).tensor_right (r.bundle B) (r.bundle A) (r.map A B g)).seq
      (r.torMulRight_comm A P)).eq
      ((r.torMulRight_comm B Q).seq (r.comm_pres (h.tensor_right A B g)))
      (r.mulBundle_nat P.A A Q.A B a g)

theorem torMulRight_assoc :
    (r.torMulRight X A).hom ▷ₐ (r.bundle B).obj ≫ₐ (r.torMulRight (X ⊗ₒ A.obj) B).hom ≫ₐ
      r.tmap (tAssoc X A.obj B.obj).inv =
    (tAssoc _ _ _).hom ≫ₐ r.tor X ◁ₐ (r.mulBundle A B).hom ≫ₐ
      (r.torMulRight X (A.tensor B)).hom :=
  let P := TorPres.chosen X
  let Q := r.pres P
  let C := (r.bundle A).tensor (r.bundle B)
  (((r.torMulRight_comm A P).tensor_right (r.bundle B) (r.bundle B) (aid _)).seq
    ((r.torMulRight_comm B (P.right A)).seq
      (r.comm_pres (P.comm_assoc_right A B).inv))).eq
    ((Q.comm_assoc_right (r.bundle A) (r.bundle B)).seq
      ((Q.comm_id.tensor_right C (r.bundle (A.tensor B)) (r.mulBundle A B).hom).seq
        (r.torMulRight_comm (A.tensor B) P)))
    (r.mulBundle_assoc P.A A B)

theorem torMulRight_unit :
    r.tor X ◁ₐ r.unitBundle.hom ≫ₐ (r.torMulRight X R.unit).hom ≫ₐ r.tmap (tRUnit X).inv =
      (tRUnit (r.tor X)).hom :=
  let P := TorPres.chosen X
  let Q := r.pres P
  ((Q.comm_id.tensor_right S.unit (r.bundle R.unit) r.unitBundle.hom).seq
    ((r.torMulRight_comm R.unit P).seq (r.comm_pres P.comm_runit.inv))).eq
    Q.comm_runit (r.mulBundle_runit P.A)

theorem torMul_assocRight :
    (r.torMul A X).hom ▷ₐ (r.bundle B).obj ≫ₐ (r.torMulRight (A.obj ⊗ₒ X) B).hom ≫ₐ
      r.tmap (tAssoc A.obj X B.obj).inv =
    (tAssoc _ _ _).hom ≫ₐ (r.bundle A).obj ◁ₐ (r.torMulRight X B).hom ≫ₐ
      (r.torMul A (X ⊗ₒ B.obj)).hom :=
  let P := TorPres.chosen X
  let Q := r.pres P
  (((r.torMul_comm A P).tensor_right (r.bundle B) (r.bundle B) (aid _)).seq
    ((r.torMulRight_comm B (P.left A)).seq
      (r.comm_pres (P.comm_assoc_mix A B).inv))).eq
    ((Q.comm_assoc_mix (r.bundle A) (r.bundle B)).seq
      (((r.torMulRight_comm B P).tensor_left (r.bundle A) (r.bundle A) (aid _)).seq
        (r.torMul_comm A (P.right B))))
    (r.mulBundle_assoc A P.A B)

theorem torBounce_mulRight :
    (r.torBounce X).hom ⊗ₐ (r.bounceBundle A).hom ≫ₐ
      (r.symm.torMulRight (r.tor X) (r.bundle A)).hom ≫ₐ
      r.symm.tmap (r.torMulRight X A).inv = (r.torBounce (X ⊗ₒ A.obj)).hom :=
  let P := TorPres.chosen X
  (((r.comm_torBounce P).tensor_right A (r.symm.bundle (r.bundle A))
    (r.bounceBundle A).hom).seq
    ((r.symm.torMulRight_comm (r.bundle A) (r.pres P)).seq
      (r.symm.comm_pres (r.torMulRight_comm A P).inv))).eq
    (r.comm_torBounce (P.right A)) (r.bounceBundle_mul P.B A)

theorem torMul_braid :
    (r.torMul A X).hom ≫ₐ r.tmap (tBraid A.obj X).inv =
    (tBraid _ _).hom ≫ₐ (r.torMulRight X A).hom :=
  let P := TorPres.chosen X
  ((r.torMul_comm A P).seq (r.comm_pres (P.comm_braid_left A).inv)).eq
    (((r.pres P).comm_braid_left (r.bundle A)).seq (r.torMulRight_comm A P))
    (r.mulBundle_braid A P.A)

theorem torMulRight_braid :
    (r.torMulRight X A).hom ≫ₐ r.tmap (tBraid X A.obj).inv =
    (tBraid _ _).hom ≫ₐ (r.torMul A X).hom :=
  let P := TorPres.chosen X
  ((r.torMulRight_comm A P).seq (r.comm_pres (P.comm_braid_right A).inv)).eq
    (((r.pres P).comm_braid_right (r.bundle A)).seq (r.torMul_comm A P))
    (r.mulBundle_braid P.A A)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
