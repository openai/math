module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat

/-!
# Reversal of bundle category

Monoidal contravariant equivalences on `B` and `GB`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

open Bundle

variable (A B C D : R.Bundle)

theorem map_mulBundle_hom :
    ((r.bundle A).tensor (r.bundle B)).map (r.bundle (A.tensor B))
      (r.mulBundle A B).hom = (r.mul A.gen B.gen).hom :=
  Fits.map_lift_hom _

theorem map_mulBundle_inv :
    (r.bundle (A.tensor B)).map ((r.bundle A).tensor (r.bundle B))
      (r.mulBundle A B).inv = (r.mul A.gen B.gen).inv :=
  Fits.map_lift_inv _

theorem map_unitBundle_hom :
    S.unit.map (r.bundle R.unit)
      r.unitBundle.hom = r.unit.hom :=
  Fits.map_lift_hom _

theorem map_unitBundle_inv :
    (r.bundle R.unit).map S.unit
      r.unitBundle.inv = r.unit.inv :=
  Fits.map_lift_inv _

theorem map_bounceBundle_hom :
    A.map (r.symm.bundle (r.bundle A))
      (r.bounceBundle A).hom = (r.bounce A.gen).hom :=
  Fits.map_lift_hom _

theorem map_bounceBundle_inv :
    (r.symm.bundle (r.bundle A)).map A
      (r.bounceBundle A).inv = (r.bounce A.gen).inv :=
  Fits.map_lift_inv _

theorem naturalBundle (f : Mor A.obj B.obj) :
    f ≫ₐ (r.bounceBundle B).hom =
    (r.bounceBundle A).hom ≫ₐ r.symm.map (r.bundle B) (r.bundle A) (r.map A B f) := by
  apply A.map_injective (r.symm.bundle (r.bundle B))
  rw [Bundle.map_seq _ B, Bundle.map_seq _ (r.symm.bundle (r.bundle A)),
    map_bounceBundle_hom, map_bounceBundle_hom, map_map, map_map]
  exact r.natural _

theorem triBundle :
    r.map A (r.symm.bundle (r.bundle A)) (r.bounceBundle A).hom =
      (r.symm.bounceBundle (r.bundle A)).inv := by
  apply (r.bundle (r.symm.bundle (r.bundle A))).map_injective (r.bundle A)
  rw [map_map, map_bounceBundle_hom]
  exact (r.tri _).trans (r.symm.map_bounceBundle_inv (r.bundle A)).symm

theorem mulBundle_nat (f : Mor A.obj C.obj) (g : Mor B.obj D.obj) :
    r.map A C f ⊗ₐ r.map B D g ≫ₐ (r.mulBundle A B).hom =
    (r.mulBundle C D).hom ≫ₐ r.map (A.tensor B) (C.tensor D) (f ⊗ₐ g) := by
  apply ((r.bundle C).tensor (r.bundle D)).map_injective (r.bundle (A.tensor B))
  rw [Bundle.map_seq _ ((r.bundle A).tensor (r.bundle B)),
    Bundle.map_seq _ (r.bundle (C.tensor D)), map_tensor, map_map, map_map, map_map,
    map_tensor, map_mulBundle_hom, map_mulBundle_hom]
  exact r.mon.mul_nat _ _

theorem mulBundle_assoc :
    (r.mulBundle A B).hom ▷ₐ (r.bundle C).obj ≫ₐ (r.mulBundle (A.tensor B) C).hom ≫ₐ
      r.map (A.tensor (B.tensor C)) ((A.tensor B).tensor C) (tAssoc A.obj B.obj C.obj).inv =
    (tAssoc _ _ _).hom ≫ₐ (r.bundle A).obj ◁ₐ (r.mulBundle B C).hom ≫ₐ
      (r.mulBundle A (B.tensor C)).hom := by
  apply (((r.bundle A).tensor (r.bundle B)).tensor (r.bundle C)).map_injective
    (r.bundle (A.tensor (B.tensor C)))
  rw [Bundle.map_seq _ ((r.bundle (A.tensor B)).tensor (r.bundle C)),
    Bundle.map_seq _ (r.bundle ((A.tensor B).tensor C)),
    Bundle.map_seq _ ((r.bundle A).tensor ((r.bundle B).tensor (r.bundle C))),
    Bundle.map_seq _ ((r.bundle A).tensor (r.bundle (B.tensor C)))]
  rw [map_tensor, map_tensor, map_map, map_tAssoc_inv, map_tAssoc_hom]
  simp only [map_mulBundle_hom, Bundle.map_aid]
  exact r.mon.assoc _ _ _

theorem mulBundle_braid :
    (r.mulBundle A B).hom ≫ₐ
      r.map (B.tensor A) (A.tensor B) (tBraid A.obj B.obj).inv =
    (tBraid _ _).hom ≫ₐ (r.mulBundle B A).hom := by
  apply ((r.bundle A).tensor (r.bundle B)).map_injective (r.bundle (B.tensor A))
  rw [Bundle.map_seq _ (r.bundle (A.tensor B)),
    Bundle.map_seq _ ((r.bundle B).tensor (r.bundle A)),
    map_map, map_tBraid_inv, map_tBraid_hom, map_mulBundle_hom, map_mulBundle_hom]
  exact r.mon.braid _ _

theorem mulBundle_lunit :
    r.unitBundle.hom ▷ₐ (r.bundle A).obj ≫ₐ (r.mulBundle R.unit A).hom ≫ₐ
      r.map A (R.unit.tensor A) (tLUnit A.obj).inv = (tLUnit (r.bundle A).obj).hom := by
  apply (S.unit.tensor (r.bundle A)).map_injective (r.bundle A)
  rw [Bundle.map_seq _ ((r.bundle R.unit).tensor (r.bundle A)),
    Bundle.map_seq _ (r.bundle (R.unit.tensor A)), map_tensor, Bundle.map_aid,
    map_unitBundle_hom, map_mulBundle_hom, map_map, map_tLUnit_inv, map_tLUnit_hom]
  exact r.mon.lunit _

theorem mulBundle_runit :
    (r.bundle A).obj ◁ₐ r.unitBundle.hom ≫ₐ (r.mulBundle A R.unit).hom ≫ₐ
      r.map A (A.tensor R.unit) (tRUnit A.obj).inv = (tRUnit (r.bundle A).obj).hom := by
  apply ((r.bundle A).tensor S.unit).map_injective (r.bundle A)
  rw [Bundle.map_seq _ ((r.bundle A).tensor (r.bundle R.unit)),
    Bundle.map_seq _ (r.bundle (A.tensor R.unit)), map_tensor, Bundle.map_aid,
    map_unitBundle_hom, map_mulBundle_hom, map_map, map_tRUnit_inv, map_tRUnit_hom]
  exact r.mon.runit _

theorem bounceBundle_unit :
    r.symm.unitBundle.hom ≫ₐ r.symm.map (r.bundle R.unit) S.unit r.unitBundle.inv =
      (r.bounceBundle R.unit).hom := by
  apply R.unit.map_injective (r.symm.bundle (r.bundle R.unit))
  rw [Bundle.map_seq _ (r.symm.bundle S.unit), map_unitBundle_hom, map_map,
    map_unitBundle_inv, map_bounceBundle_hom]
  exact r.ret.respects.unit

theorem bounceBundle_mul :
    (r.bounceBundle A).hom ⊗ₐ (r.bounceBundle B).hom ≫ₐ
      (r.symm.mulBundle (r.bundle A) (r.bundle B)).hom ≫ₐ
      r.symm.map (r.bundle (A.tensor B)) ((r.bundle A).tensor (r.bundle B))
        (r.mulBundle A B).inv =
    (r.bounceBundle (A.tensor B)).hom := by
  apply (A.tensor B).map_injective (r.symm.bundle (r.bundle (A.tensor B)))
  rw [Bundle.map_seq _ ((r.symm.bundle (r.bundle A)).tensor (r.symm.bundle (r.bundle B))),
    Bundle.map_seq _ (r.symm.bundle ((r.bundle A).tensor (r.bundle B))),
    map_tensor, map_mulBundle_hom, map_map, map_mulBundle_inv]
  simp only [map_bounceBundle_hom]
  exact r.ret.respects.mul _ _

/-! ## Bundle categories -/

@[instance_reducible]
def b : Contra R.B S.B where
  obj := r.bundle
  map {A B} := r.map A B
  map_aid := r.map_aid
  map_seq {A B C} := r.map_seq A B C
  map_add {A B} := r.map_add A B

def bBounce : AntiUnit r.b r.symm.b where
  app A := isoObj (r.bounceBundle A)
  natural {A B} := r.naturalBundle A B

@[instance_reducible]
def bAnti : AntiEquivA R.B S.B :=
  ⟨r.b, r.symm.b, r.bBounce, r.symm.bBounce, r.triBundle, r.symm.triBundle⟩

theorem map_injective : Function.Injective (r.map A B) :=
  r.bAnti.faithful (X := A.inB) (Y := B.inB)

theorem map_surjective : Function.Surjective (r.map A B) :=
  r.bAnti.full (X := A.inB) (Y := B.inB)

theorem map_zero : r.map A B 0 = 0 := r.b.map_zero A.inB B.inB

def bt : r.b.Monoidal where
  mul A B := isoObj (r.mulBundle A B)
  unit := isoObj r.unitBundle
  mul_nat {A C B D} := r.mulBundle_nat A B C D
  assoc := r.mulBundle_assoc
  braid := r.mulBundle_braid
  lunit := r.mulBundle_lunit
  runit := r.mulBundle_runit

theorem b_respects : r.bBounce.Respects r.bt r.symm.bt :=
  ⟨r.bounceBundle_unit, r.bounceBundle_mul⟩

@[instance_reducible]
def gb : Contra R.GB S.GB where
  obj := r.bundle
  map {A B} := r.g.map (X := R.gb A) (Y := R.gb B)
  map_aid A := r.g.map_aid (R.gb A)
  map_seq f g := r.g.map_seq (R.gb.map f) (R.gb.map g)
  map_add f g := r.g.map_add (R.gb.map f) (R.gb.map g)

def gbBounce : AntiUnit r.gb r.symm.gb where
  app A := isoGB (r.bounce (R.gb A))
  natural f := r.natural (R.gb.map f)

@[instance_reducible]
def gbAnti : AntiEquivA R.GB S.GB :=
  ⟨r.gb, r.symm.gb, r.gbBounce, r.symm.gbBounce,
    fun A => r.tri (R.gb A), fun A => r.symm.tri (S.gb A)⟩

def gbt : r.gb.Monoidal where
  mul A B := isoGB (r.mul (R.gb A) (R.gb B))
  unit := isoGB r.unit
  mul_nat f g := r.mon.mul_nat (R.gb.map f) (R.gb.map g)
  assoc A B C := r.mon.assoc (R.gb A) (R.gb B) (R.gb C)
  braid A B := r.mon.braid (R.gb A) (R.gb B)
  lunit A := r.mon.lunit (R.gb A)
  runit A := r.mon.runit (R.gb A)

theorem gb_respects : r.gbBounce.Respects r.gbt r.symm.gbt :=
  ⟨r.ret.respects.unit, fun A B => r.ret.respects.mul (R.gb A) (R.gb B)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
