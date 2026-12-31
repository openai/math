module

public import OAI.NumberTheory.Langlands.Mover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Canonical mover for a based tensor map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap

open scoped Ac

variable {R S : Arith} {W : Ac} [Tensor W]
variable {F : TFun W R.B} {G : TFun W S.B}
variable (m : BasedTMap F G)

def mover : m.toAddMap.Mover F G where
  app X P := (m.tc.mul X _).inv ≫ₐ aid _ ⊗ₐ (m.ciso P).hom

theorem valid_mover : m.mover.Valid where
  iso X P := by
    unfold mover
    exact (m.tc.mul X _).inv_isIso.seq ((IsoA.refl _).tensor (m.ciso P)).hom_isIso
  natural {X Y P Q} f g := by
    have h : m.c.map (R.obj.map (F.map g)) ≫ₐ (m.ciso Q).hom =
        (m.ciso P).hom ≫ₐ S.obj.map (G.map g) := m.iso.natural g
    have hm : m.c.map (f ⊗ₐ R.obj.map (F.map g)) ≫ₐ (m.tc.mul _ _).inv =
        (m.tc.mul _ _).inv ≫ₐ m.c.map f ⊗ₐ m.c.map (R.obj.map (F.map g)) :=
      m.cT.mul_inv_nat f _
    simp only [mover]
    rw [← Mor.seq_assoc, hm, Mor.seq_assoc, Mor.seq_assoc, ← tMap_seq,
      ← tMap_seq, Mor.seq_aid, Mor.aid_seq, h]

private theorem cohSquare {C D : Ac} [Tensor C] [Tensor D] (F : TFun C D)
    (X : C) {Y Z T : C} {A B E : D} (i : Mor (Y ⊗ₒ Z) T) (j : Mor (A ⊗ₒ B) E)
    (p : Mor (F Y) A) (q : Mor (F Z) B) (r : Mor (F T) E)
    (h : (F.mul Y Z).hom ≫ₐ F.map i ≫ₐ r = p ⊗ₐ q ≫ₐ j) :
    F.map ((tAssoc X Y Z).hom ≫ₐ X ◁ₐ i) ≫ₐ (F.mul _ _).inv ≫ₐ F X ◁ₐ r =
      ((F.mul _ _).inv ≫ₐ _ ◁ₐ q) ≫ₐ ((F.mul _ _).inv ≫ₐ F X ◁ₐ p) ▷ₐ _ ≫ₐ
        (tAssoc (F X) A B).hom ≫ₐ F X ◁ₐ j := by
  let a := (F.mul X Y).tensor (.refl (F Z))
  have ha : ((F.mul X Y).hom ▷ₐ F Z).IsIso := a.hom_isIso
  apply (F.mul _ _).hom_isIso.cancel_left.mp
  apply ha.cancel_left.mp
  simp only [AF.map_seq, Mor.seq_assoc]
  rw [raₐ% F.assoc, ← raₐ% F.mul_nat_left]
  rw [raₐ% IsoA.hom_inv, raₐ% IsoA.hom_inv]
  rw [← wl_seq, ← wl_seq, h, wl_seq, raₐ% wr_seq_wl, raₐ% tMap_seq_tMap,
    Mor.seq_aid, raₐ% IsoA.hom_inv, raₐ% tAssoc_nat]

private theorem unitSquare {C D : Ac} [Tensor C] [Tensor D] (F : TFun C D)
    (X : C) {Y : C} {A : D} (i : IsoA (tUnit C) Y) (j : IsoA (tUnit D) A) (p : Mor (F Y) A)
    (h : F.unit.hom ≫ₐ F.map i.hom ≫ₐ p = j.hom) :
    F.map (X ◁ₐ i.inv ≫ₐ (tRUnit X).hom) =
      ((F.mul _ _).inv ≫ₐ _ ◁ₐ p) ≫ₐ F X ◁ₐ j.inv ≫ₐ (tRUnit (F X)).hom := by
  let a := (IsoA.refl (F X)).tensor (F.unit.trans (F.iso i))
  have ha : (F X ◁ₐ (F.unit.hom ≫ₐ F.map i.hom)).IsIso := a.hom_isIso
  apply (F.mul _ _).hom_isIso.cancel_left.mp
  apply ha.cancel_left.mp
  rw [wl_seq, Mor.seq_assoc, raₐ% F.mul_nat_left, ← F.map_seq,
    ← raₐ% wl_seq, i.hom_inv, tMap_aid, Mor.aid_seq, F.runit]
  rw [Mor.seq_assoc (F.mul _ _).inv, raₐ% IsoA.hom_inv, ← wl_seq,
    ← raₐ% wl_seq, Mor.seq_assoc, h, ← raₐ% wl_seq, j.hom_inv, tMap_aid, Mor.aid_seq]

theorem coh_mover : m.mover.Coh where
  toValid := m.valid_mover
  assoc X P Q := by
    refine cohSquare m.cT X (R.obj.map (F.mul P Q).hom) (S.obj.map (G.mul P Q).hom)
      (m.ciso P).hom (m.ciso Q).hom (m.ciso _).hom ?_
    rw [← Mor.seq_assoc]
    exact m.iso_mul P Q
  unit X := by
    refine unitSquare m.cT X (R.obj.iso F.unit) (S.obj.iso G.unit) (m.ciso _).hom ?_
    rw [← Mor.seq_assoc]
    exact m.iso_unit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover

open scoped Ac

variable {R S T : Arith} {W : Ac} [Tensor W]
variable {m : AddMap R S} {n : AddMap S T}
variable {F : TFun W R.B} {G : TFun W S.B} {H : TFun W T.B}

def seq (M : m.Mover F G) (N : n.Mover G H) : (m.seq n).Mover F H where
  app X P := n.c.map (M.app X P) ≫ₐ N.app _ _

theorem Valid.seq {M : m.Mover F G} {N : n.Mover G H} (hM : M.Valid) (hN : N.Valid) :
    (M.seq N).Valid where
  iso X P := (n.c.map_isIso (hM.iso X P)).seq (hN.iso _ _)
  natural f g := by
    simp only [Mover.seq, seq_c, AF.seq_obj, AF.seq_map]
    rw [← Mor.seq_assoc, ← n.c.map_seq, hM.natural, n.c.map_seq, Mor.seq_assoc, hN.natural,
      ← Mor.seq_assoc]

theorem Valid.natural_right {M : m.Mover F G} (h : M.Valid) {X Y} (f : Mor X Y) (P) :
    m.c.map (f ▷ₐ R.obj (F P)) ≫ₐ M.app Y P =
      M.app X P ≫ₐ m.c.map f ▷ₐ S.obj (G P) := by
  simpa only [AF.map_aid] using h.natural f (aid P)

theorem Coh.seq {M : m.Mover F G} {N : n.Mover G H} (hM : M.Coh) (hN : N.Coh) :
    (M.seq N).Coh where
  toValid := hM.toValid.seq hN.toValid
  assoc X P Q := by
    simp only [Mover.seq, seq_c, AF.seq_obj, AF.seq_map]
    rw [← Mor.seq_assoc, ← n.c.map_seq, hM.assoc]
    simp only [wr_seq, AF.map_seq, Mor.seq_assoc]
    rw [hN.assoc, raₐ% hN.natural_right]
  unit X := by
    simp only [Mover.seq, seq_c, AF.seq_obj, AF.seq_map]
    rw [hM.unit, n.c.map_seq, hN.unit, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover
