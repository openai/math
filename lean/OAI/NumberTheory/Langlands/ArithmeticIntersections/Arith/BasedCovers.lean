module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.Covers

/-!
# Covering a wire arrow
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedAddMap

open scoped Ac

variable {C : Ac} {R S : Arith} {F : AF C R.B} {G : AF C S.B}

theorem covers_wire (m : BasedAddMap F G) {X Y : C} (f : Mor X Y) :
    m.c.Covers (m.ciso X).hom (m.ciso Y).hom
      (R.obj.map (F.map f)) (S.obj.map (G.map f)) where
  src := (m.ciso X).hom_isIso
  tgt := (m.ciso Y).hom_isIso
  eq := m.iso.natural f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedAddMap

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap

open scoped Ac

variable {C : Ac} [Tensor C] {R S : Arith} {F : TFun C R.B} {G : TFun C S.B}
variable (m : BasedTMap F G)

theorem covers_mul (X Y) :
    m.c.Covers (m.cT.pairCmp (m.ciso X).hom (m.ciso Y).hom) (m.ciso (X ⊗ₒ Y)).hom
      (R.obj.map (F.mul X Y).hom) (S.obj.map (G.mul X Y).hom) where
  src := m.cT.pairCmp_isIso (m.ciso X).hom_isIso (m.ciso Y).hom_isIso
  tgt := (m.ciso _).hom_isIso
  eq := by
    let e := m.cT.mul (R.obj (F X)) (R.obj (F Y))
    have h :
        (e.hom ≫ₐ m.c.map (R.obj.map (F.mul X Y).hom)) ≫ₐ (m.ciso (X ⊗ₒ Y)).hom =
          (m.ciso X).hom ⊗ₐ (m.ciso Y).hom ≫ₐ S.obj.map (G.mul X Y).hom :=
      m.iso_mul X Y
    change _ = (e.inv ≫ₐ _) ≫ₐ _
    rw [Mor.seq_assoc, ← h, Mor.seq_assoc, ← Mor.seq_assoc, e.inv_hom, Mor.aid_seq]

theorem covers_mul_inv (X Y) :
    m.c.Covers (m.ciso (X ⊗ₒ Y)).hom (m.cT.pairCmp (m.ciso X).hom (m.ciso Y).hom)
      (R.obj.map (F.mul X Y).inv) (S.obj.map (G.mul X Y).inv) := by
  apply AF.Covers.of_post _ (m.covers_mul X Y) (S.obj.iso (G.mul X Y)).hom_monic
  rw [← R.obj.map_seq, ← S.obj.map_seq, IsoA.inv_hom, IsoA.inv_hom,
    R.obj.map_aid, S.obj.map_aid]
  exact AF.Covers.refl (m.ciso _).hom_isIso

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap
