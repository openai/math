module

public import OAI.NumberTheory.Langlands.ED.Mix.Bobbin
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Tensoring on extra coefficients -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix.Bobbin

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R S T : Arith} {W : Ac.{0}} [Tensor W]
  {F : TFun W R.B} {G : TFun W S.B} {H : TFun W T.B}
  {m : AddMap R S} {n : AddMap S T} {M : m.Mover F G} {N : n.Mover G H}

section
variable {C D : Ac} [Tensor C] [Tensor D]
  {X Y Z X' Y' : C} {A B E A' B' : D} (L : TFun C D)

private def em (u : Mor (L X) A) (v : Mor (L Y) B) :=
  (L.mul X Y).inv ≫ₐ u ⊗ₐ v

private theorem em_nat {f : Mor X X'} {g : Mor A A'} {u : Mor (L X) A} {u' : Mor (L X') A'}
    (h : L.map f ≫ₐ u' = u ≫ₐ g) (v : Mor (L Y) B) :
    L.map (f ▷ₐ Y) ≫ₐ em L u' v = em L u v ≫ₐ g ▷ₐ B := by
  unfold em
  rw [raₐ% L.mul_inv_nat, AF.map_aid, Mor.seq_assoc, tMap_seq_tMap, tMap_seq_tMap,
    Mor.aid_seq, Mor.seq_aid, h]

private theorem shuf :
    (L.mul X Y).hom ▷ₐ L Z ≫ₐ (L.mul _ _).hom ≫ₐ L.map (tSwapRight X Y Z).hom =
      (tSwapRight ..).hom ≫ₐ (L.mul X Z).hom ▷ₐ _ ≫ₐ (L.mul _ _).hom := by
  rw [tSwapRight_hom, AF.map_seq, AF.map_seq, ← raₐ% L.mul_nat_right]
  rw [← raₐ% wr_seq, L.braid]
  rw [wr_seq, Mor.seq_assoc, raₐ% L.assoc, L.braid, raₐ% tBraid_nat, tSwapRight_hom]
  simp only [Mor.seq_assoc]

variable (u : Mor (L X) A) (v : Mor (L Y) B) (w : Mor (L Z) E)

private theorem expand :
    (L.mul X Y).hom ▷ₐ L Z ≫ₐ (L.mul _ _).hom ≫ₐ em L (em L u v) w =
      (u ⊗ₐ v) ⊗ₐ w := by
  rw [em, raₐ% IsoA.hom_inv, tMap_seq_tMap, Mor.aid_seq, em, raₐ% IsoA.hom_inv]

private theorem em_swap :
    L.map (tSwapRight X Y Z).hom ≫ₐ em L (em L u w) v =
      em L (em L u v) w ≫ₐ (tSwapRight ..).hom := by
  have h : ((L.mul X Y).hom ▷ₐ L Z).IsIso :=
    ((L.mul _ _).tensor (.refl _)).hom_isIso
  apply (L.mul _ _).hom_isIso.cancel_left.mp
  apply h.cancel_left.mp
  rw [raₐ% shuf, expand, raₐ% expand, tSwapRight_nat]

private theorem pair :
    ((L.mul X Y).inv ≫ₐ _ ◁ₐ v) ≫ₐ u ▷ₐ B = em L u v := by
  rw [Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid, em]

end

def gear (F : TFun W R.B) (d : R.Bundle) : Bobbin F where
  obj X := (F.bundle X).tensor d
  comb X P := (((wire F).comb X P).tensor (.refl _)).trans (tSwapRight ..)

variable (l : BasedTMap F G)

set_option backward.isDefEq.respectTransparency.types false in
private theorem join_wire (X P) :
    l.cT.map ((wire F).comb X P).hom ≫ₐ em l.cT (l.ciso X).hom (l.ciso P).hom =
      (l.ciso _).hom ≫ₐ ((wire G).comb X P).hom := by
  let a := l.cT.iso ((wire F).comb X P)
  have h : (l.cT.mul _ _).hom ≫ₐ a.inv ≫ₐ (l.ciso _).hom =
      (l.ciso X).hom ⊗ₐ (l.ciso P).hom ≫ₐ ((wire G).comb X P).inv := by
    rw [← Mor.seq_assoc]
    exact l.iso_mul X P
  change a.hom ≫ₐ _ = _
  apply a.inv_isIso.cancel_left.mp
  apply (l.cT.mul _ _).hom_isIso.cancel_left.mp
  erw [raₐ% IsoA.inv_hom, em, raₐ% IsoA.hom_inv, raₐ% h, Mor.seq_assoc,
    IsoA.inv_hom, Mor.seq_aid]
  rfl

private theorem move {Y : R.C} {Z : S.C} (u : Mor (l.c Y) Z) (P : W) :
    l.mover.app Y P ≫ₐ u ▷ₐ _ = em l.cT u (l.ciso P).hom :=
  pair l.cT u (l.ciso P).hom

def wind : (wire F).Link (wire G) l.mover where
  valid := l.valid_mover
  app := l.ciso
  mul X P := by rw [move]; exact join_wire ..

theorem wind_cut {X} (x : (F.bundle X).Cut) :
    (wind l).cut x = l.cut x := rfl

def drive (d : R.Bundle) (e : S.Bundle) (v : IsoA (l.c d.obj) e.obj) :
    (gear F d).Link (gear G e) l.mover where
  valid := l.valid_mover
  app X := (l.tc.mul _ _).symm.trans ((l.ciso X).tensor v)
  mul X P := by
    rw [move]
    change l.cT.map (((wire F).comb X P).hom ▷ₐ _ ≫ₐ (tSwapRight ..).hom) ≫ₐ
        em l.cT (em l.cT (l.ciso X).hom v.hom) (l.ciso P).hom = _
    erw [AF.map_seq, Mor.seq_assoc, em_swap, raₐ% em_nat l.cT (join_wire _ _ _)]
    rfl

end OAI.NumberTheory.Langlands.ED.Mix.Bobbin
