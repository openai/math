module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Formal.FormalProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeLess.CubeSum
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Slot calculus: permutations and concatenation

Any permutation preserving the labels gives a reindexing isomorphism
(with signs the induced signs on subsets). Concatenation corresponds
to composition of slots. These isomorphisms intertwine restriction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open scoped List
open OrderDual

namespace CubeLess

def dualPerm {I J : Type*} [LinearOrder I] [LinearOrder J] [Finite (Finset I)]
    [Finite (Finset J)]
    (e : I ≃ J) : (cubeLess I).dual.Change (cubeLess J).dual 0 where
  e := (perm e).dual
  sign i := sign e (ofDual i)
  inc i j := perm_inc e (ofDual j) (ofDual i)
  deg i := by
    simp [perm_apply]

end CubeLess

namespace Slot

/-- A bijection preserving labels on lists. -/
structure Reindex {A : Type*} (xs ys : List A) where
  e : Fin xs.length ≃ Fin ys.length
  label : ∀ i, xs.get i = ys.get (e i)

variable {A : Type*} {xs ys : List A}

theorem reindex_exists (h : xs ~ ys) : Nonempty (Reindex xs ys) := by
  classical
  have card (zs : List A) (a : A) :
      Fintype.card {i // zs.get i = a} = (zs.map (fun b => if b = a then 1 else 0)).sum := by
    rw [Fintype.card_subtype,Finset.card_filter]
    rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
    let f : A → ℕ := fun b => if b = a then 1 else 0
    change ((List.finRange zs.length).map (f ∘ zs.get)).sum = _
    rw [← List.map_map,List.map_get_finRange]
  let e (a : A) : {i // xs.get i = a} ≃ {i // ys.get i = a} :=
    Fintype.equivOfCardEq (by rw [card,card]; exact (h.map _).sum_eq)
  exact ⟨⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩⟩

def blocks (xs ys : List A) :
    CubeLess.Blocks (Fin xs.length) (Fin ys.length) (Fin (xs ++ ys).length) where
  e := finSumFinEquiv.trans (finCongr List.length_append.symm)
  inl _ _ h := h
  inr _ _ h := Nat.add_lt_add_left h _
  cross i _ := Nat.lt_add_right _ i.isLt

lemma blocks_inl (xs ys : List A) (i : Fin xs.length) :
    (xs ++ ys).get ((blocks xs ys).e (.inl i)) = xs.get i := by
  simp [blocks,List.getElem_append_left]

lemma blocks_inr (xs ys : List A) (j : Fin ys.length) :
    (xs ++ ys).get ((blocks xs ys).e (.inr j)) = ys.get j := by
  simp [blocks,List.getElem_append_right]

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {ps qs : List (Cut T)}
  {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

namespace Reindex

variable (u : Reindex ps qs)

def change : (slotFormal ps).Change (slotFormal qs) where
  toChange := CubeLess.dualPerm u.e
  weight i := by
    change -(∑ j ∈ ofDual i, (ps.get j).1) = -(∑ j ∈ (ofDual i).map u.e.toEmbedding, (qs.get j).1)
    rw [Finset.sum_map]
    simp only [u.label, Equiv.coe_toEmbedding]

lemma change_e (s) :
    u.change.e (index ps s) = index qs (s.map u.e.toEmbedding) := rfl

lemma change_sign (s) :
    u.change.sign (index ps s) = CubeLess.sign u.e s := rfl

/-- Isomorphism induced by reindexing. -/
def iso : slot ps (C := C) ≅ slot qs := u.change.iso

@[reassoc]
lemma res_iso (R : ChDiagram T C) :
    res ps R ≫ u.iso.hom.app R = res qs R :=
  u.change.incl_iso R (point ps) (point qs)
    (by simp [point_base,change_e]) (by simp [point_base,change_sign])

end Reindex

/-- Isomorphism induced by *some* reindexing. -/
def perm (h : ps ~ qs) : slot ps (C := C) ≅ slot qs := (reindex_exists h).some.iso

@[reassoc]
lemma res_perm (h : ps ~ qs) (R : ChDiagram T C) :
    res ps R ≫ (perm h).hom.app R = res qs R :=
  Reindex.res_iso ..

variable (ps qs)

def appendChange :
    ((slotFormal ps).prod (slotFormal qs)).Change (slotFormal (ps ++ qs)) where
  e := (blocks ps qs).dual
  sign _ := 1
  deg x := by rw [add_zero]; exact (blocks ps qs).deg _
  inc x y := by
    simp only [Units.val_one,mul_one,one_mul]
    exact (blocks ps qs).inc x y
  weight x := by
    obtain ⟨s,t,rfl⟩ : ∃ s t, x = ⟨index ps s,index qs t⟩ := ⟨_,_,rfl⟩
    change (slotFormal ps).weight (index ps s) + (slotFormal qs).weight (index qs t) =
      (slotFormal _).weight (index _ ((blocks ps qs).combine (s,t)))
    simp only [weight_index,CubeLess.Blocks.combine_apply,Finset.sum_map,
      Finset.sum_disjSum,Equiv.coe_toEmbedding,blocks_inl,blocks_inr]
    rw [neg_add]

lemma appendChange_e (s t) :
    (appendChange ps qs).e ⟨index ps s,index qs t⟩ =
    index _ ((blocks ps qs).combine (s,t)) := rfl

/-- Concatenating corresponds to first acting by qs, then acting by ps. -/
def append : slot (ps ++ qs) (C := C) ≅ slot qs ⋙ slot ps :=
  ((slotFormal ps).actProd (slotFormal qs) ≪≫ (appendChange ps qs).iso).symm

def appendIso (R : ChDiagram T C) :
    (slot (ps ++ qs)).obj R ≅ (slot ps).obj ((slot qs).obj R) :=
  (append ps qs).app R

@[reassoc]
lemma res_appendIso (R : ChDiagram T C) :
    res (ps ++ qs) R ≫ (appendIso ps qs R).hom =
      res qs R ≫ res ps ((slot qs).obj R) := by
  rw [← cancel_mono (appendIso ps qs R).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change (point _).incl R = ((point qs).incl R ≫ (point ps).incl ((slotFormal qs).act.obj R)) ≫
    ((slotFormal ps).mulIso (slotFormal qs) R).hom ≫ (appendChange ps qs).iso.hom.app R
  rw [Category.assoc,Formal.Point.incl_mulIso_assoc]
  symm
  apply Formal.Change.incl_iso
  · change (appendChange ps qs).e (⟨_,_⟩) = _
    simp [point_base,appendChange_e,CubeLess.Blocks.empty]
  · rfl

@[reassoc]
lemma appendIso_naturality {R S : ChDiagram T C} (a : R ⟶ S) :
    (slot (ps ++ qs)).map a ≫ (appendIso ps qs S).hom =
    (appendIso ps qs R).hom ≫ (slot ps).map ((slot qs).map a) :=
  (append ps qs).hom.naturality a

/-- Restrict by prepending more cuts. -/
def restrict (R : ChDiagram T C) : (slot qs).obj R ⟶ (slot (ps ++ qs)).obj R :=
  res ps _ ≫ (appendIso ps qs R).inv

@[reassoc]
lemma restrict_appendIso (R : ChDiagram T C) :
    restrict ps qs R ≫ (appendIso ps qs R).hom = res ps _ := by
  simp [restrict]

@[reassoc]
lemma res_restrict (R : ChDiagram T C) :
    res qs R ≫ restrict ps qs R = res (ps ++ qs) R := by
  rw [← cancel_mono (appendIso ps qs R).hom, Category.assoc, restrict_appendIso, res_appendIso]

@[reassoc]
lemma restrict_naturality {R S : ChDiagram T C} (a : R ⟶ S) :
    (slot qs).map a ≫ restrict ps qs S = restrict ps qs R ≫ (slot (ps ++ qs)).map a := by
  rw [← cancel_mono (appendIso ps qs S).hom, Category.assoc, restrict_appendIso,
    Category.assoc, appendIso_naturality, restrict_appendIso_assoc, res_naturality]

/-- Commutation with any operation, compatible with restriction. -/
def commute {I : Type*} [Preorder I] [Finite I] (F : Formal I T) :
    F.act ⋙ slot ps (C := C) ≅ slot ps ⋙ F.act :=
  (slotFormal ps).commute F

def commuteAt {I : Type*} [Preorder I] [Finite I] (F : Formal I T) (R : ChDiagram T C) :
    (slot ps).obj (F.act.obj R) ≅ F.act.obj ((slot ps).obj R) :=
  (slotFormal ps).commuteIso F R

@[reassoc]
lemma res_commute {I : Type*} [Preorder I] [Finite I] (F : Formal I T) (R : ChDiagram T C) :
    res ps (F.act.obj R) ≫ (commuteAt ps F R).hom = F.act.map (res ps R) :=
  (point ps).incl_commuteIso F R

def interchange (R : ChDiagram T C) :
    (slot ps).obj ((slot qs).obj R) ≅ (slot qs).obj ((slot ps).obj R) :=
  commuteAt ps (slotFormal qs) R

@[reassoc]
lemma res_interchange (R : ChDiagram T C) :
    res ps ((slot qs).obj R) ≫ (interchange ps qs R).hom =
    (slot qs).map (res ps R) :=
  res_commute ps (slotFormal qs) R

@[reassoc]
lemma map_res_interchange (R : ChDiagram T C) :
    (slot ps).map (res qs R) ≫ (interchange ps qs R).hom =
    res qs ((slot ps).obj R) :=
  (point qs).map_incl_commuteIso (slotFormal ps) R

end Slot
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
