module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TransRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hop

/-!
# Compatibility at representatives in coefficient comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory SharedCat

universe h

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {I' : Type*} [Finite I'] [LinearOrder I']
  {T' : Type*} [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
variable {J' : Type*} [Finite J'] [LinearOrder J']
  {U' : Type*} [AddCommGroup U'] [Preorder U'] [IsOrderedAddMonoid U']
variable {K' : Type*} [Finite K'] [LinearOrder K']
  {V' : Type*} [AddCommGroup V'] [Preorder V'] [IsOrderedAddMonoid V']

variable {τ : TMap₂ T U V} {σ : TMap₂ T' U' V'}
variable {α : TMap T T'} {β : TMap U U'} {γ : TMap V V'}
variable {x : T} {y : U} {z : V} {x' : T'} {y' : U'} {z' : V'}
variable {P Q R : Type*} [Category.{h} P] [Preadditive P]
  [Category.{h} Q] [Preadditive Q]
  [Category.{h} R] [Preadditive R]
variable {P' Q' R' : Type*} [Category.{h} P'] [Preadditive P']
  [Category.{h} Q'] [Preadditive Q']
  [Category.{h} R'] [Preadditive R']

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'} [i.Additive] [j.Additive] [k.Additive]
variable {sq : μ.Compare ν i j k}
variable {X : Sh I T (Obj P)}
variable {Y : Sh J U (Obj Q)}
variable {Z : Sh K V (Obj R)}
variable {X' : Sh I' T' (Obj P')}
variable {Y' : Sh J' U' (Obj Q')}
variable {Z' : Sh K' V' (Obj R')}

variable {S : Stack μ.day τ X Y Z} {S' : Stack ν.day σ X' Y' Z'}
variable {p : Txn (Obj.change i) α X X'} {q : Txn (Obj.change j) β Y Y'}
  {w : Txn (Obj.change k) γ Z Z'}

variable {a : P} {b : Q}
variable {r : RepAt X x a} {s : RepAt Y y b} {r' : RepAt X' x' (i.obj a)}
  {s' : RepAt Y' y' (j.obj b)}

lemma RepBy.Along.repMap {e : α x = x'}
    (h : r.Along i r' (p.skip e)) : p.repMap r r' e.le = 𝟙 _ := by
  cases e
  rw [Txn.skip_rfl] at h
  rw [Txn.repMap_self]
  exact (p.rel_repIso r r').unique ((r.skip_iff i r').mpr h.square)

/-- The coefficient comparison gives exactly the target stack comparison. -/
lemma Stack.TransAt.repIso
    (h : S.TransAt S' p q w sq.day x y)
    {e : α x = x'} {f : β y = y'} {d : γ (τ x y) = σ x' y'}
    (l : r.Along i r' (p.skip e)) (m : s.Along j s' (q.skip f))
    {t' : RepAt Z' (σ x' y') (k.obj (μ.obj a b))}
    (n : (r.viaStack S s).Along k t' (w.skip d)) :
    S'.repIso r' s' t' = sq.app a b := by
  have z := h.repMap r s (r.viaStack S s) r' s' t' e.le f.le d.le le_rfl le_rfl
  rw [l.repMap, m.repMap, n.repMap, BiAdd.map_id, repMap_self, repMap_self,
    RepBy.repIso_viaStack, Iso.refl_hom, k.map_id,
    Category.id_comp, Category.id_comp, Category.comp_id] at z
  exact Iso.ext z

lemma Stack.rep_eq {t : RepAt Z (τ x y) (μ.obj a b)}
    (e : S.repIso r s t = Iso.refl _) : t = r.viaStack S s :=
  RepBy.uniq_post _ t (S.rel_repIso r s t) (by rw [e]; exact r.rel_viaStack S s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
