module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Entree
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cross
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.AffineCross
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Filtered Künneth/base change theorem for qc separated schemes over fields -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space MVI

variable {K L : Type} [Field K] [Field L]

lemma res_mv (σ : K →+* L) {X A B C : FCx L}
    {a : X.Hom A} {b : X.Hom B} {c : A.Hom C} {d : B.Hom C} (h : FCx.MV a b c d) :
    FCx.MV (a.res σ) (b.res σ) (c.res σ) (d.res σ) :=
  fun p i => h p i

lemma rmv [Entree] (σ : K →+* L) {X A B C : Over (spec L)}
    {a : A ⟶ X} {b : B ⟶ X} {c : C ⟶ A} {d : C ⟶ B}
    (h : Binary a b c d) : FCx.MV (rmove σ a) (rmove σ b) (rmove σ c) (rmove σ d) :=
  res_mv σ (mv h)

structure ProdSq (σ : K →+* L) (X : Over (spec K)) (Y Z : Over (spec L)) where
  a : Skew σ Z X
  b : Z ⟶ Y
  sq : IsPullback a.f b.left X.hom (Y.hom ≫ sp σ)

variable {σ : K →+* L} {X X' : Over (spec K)} {Y Y' Z Z' : Over (spec L)}
    (t : ProdSq σ X Y Z)

def extMap := (cross t.a t.b).desc

-- Restriction in X
lemma north {i : X' ⟶ X} {j : Z' ⟶ Z} {p}
    (s : IsPullback p j.left i.left t.a.f) :
    ∃ t' : ProdSq σ X' Y Z', t'.a.f = p ∧
      (rmove σ j).comp (extMap t) = (extMap t').comp ((move i).tensor (FCx.id _)) := by
  have w : p ≫ X'.hom = Z'.hom ≫ sp σ := by
    rw [← Over.w i,s.w_assoc,t.a.w,Over.w_assoc]
  have q := s.paste_vert t.sq
  rw [Over.w] at q
  refine ⟨⟨⟨p,w⟩, j ≫ t.b, q⟩,rfl,?_⟩
  rw [← rmove_id]
  exact cross_square _ _ _ _ _ _ _ s.w.symm (Category.comp_id _).symm

-- Restriction in Y
lemma east {i : Y' ⟶ Y} {j : Z' ⟶ Z} {p}
    (s : IsPullback p j.left i.left t.b.left) :
    ∃ t' : ProdSq σ X Y' Z', t'.b.left = p ∧
      (rmove σ j).comp (extMap t) = (extMap t').comp ((FCx.id _).tensor (rmove σ i)) := by
  have w : p ≫ Y'.hom = Z'.hom := by
    rw [← Over.w i,s.w_assoc,Over.w,Over.w]
  have w' : (j.left ≫ t.a.f) ≫ X.hom = Z'.hom ≫ sp σ := by
    rw [Category.assoc,t.a.w,Over.w_assoc]
  have q := (s.paste_vert t.sq.flip).flip
  rw [Over.w_assoc] at q
  refine ⟨⟨⟨_,w'⟩, Over.homMk p w, q⟩,rfl,?_⟩
  rw [← move_id]
  exact cross_square _ _ _ _ _ _ _ (Category.comp_id _).symm (Over.OverMorphism.ext s.w.symm)

def ok (σ : K →+* L) (X : Over (spec K)) (Y : Over (spec L)) : Prop :=
  ∀ ⦃Z⦄ (t : ProdSq σ X Y Z), (extMap t).Good

variable [Entree]

lemma global_ok [QcSepScheme X.left] [QcSepScheme Y.left] : ok σ X Y := by
  refine induction_affine (X:=X) (fun {U} _ => ok σ U Y) ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ h _ _ _ _ _ A B C Z t
    obtain ⟨_,_,_,_,_,_,_,_,_,_,m,a,b,c⟩ := h.base (Y:=Z) t.a.f
    obtain ⟨u,rfl,i⟩ := north t a
    obtain ⟨v,_,j⟩ := north t b
    obtain ⟨w,_,k⟩ := north u c
    exact ((mv h).tensor _).good (rmv σ m) i j k (A u) (B v) (C w)
  intro U _ _ hu
  refine induction_affine (X:=Y) (fun {V} _ => ok σ U V) ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ h _ _ _ _ _ A B C Z t
    obtain ⟨_,_,_,_,_,_,_,_,_,_,m,a,b,c⟩ := h.base (Y:=Z) t.b.left
    obtain ⟨u,rfl,i⟩ := east t a
    obtain ⟨v,_,j⟩ := east t b
    obtain ⟨w,_,k⟩ := east u c
    exact ((rmv σ h).tensor' _).good (rmv σ m) i j k (A u) (B v) (C w)
  intro V _ _ hv Z t
  have hz := ((hu.affine (IsAffine.spec _) U.hom).base t.sq).isAffine hv
  exact affine_cross _ _ t.sq hu hv hz (fun _ => Entree.affine _ hu)
    (fun _ => Entree.affine _ hv) (fun _ => Entree.affine _ hz)

public theorem cross_qi [QcSepScheme X.left] [QcSepScheme Y.left]
    (a : Skew σ Z X) (b : Z ⟶ Y) (sq : IsPullback a.f b.left X.hom (Y.hom ≫ sp σ)) :
    (cross a b).desc.Good :=
  global_ok ⟨a,b,sq⟩

public theorem exterior_qi {Y Z : Over (spec K)} [QcSepScheme X.left] [QcSepScheme Y.left]
    (a : Z ⟶ X) (b : Z ⟶ Y) (sq : IsPullback a.left b.left X.hom Y.hom) :
    (exterior a b).desc.Good :=
  cross_good a b (cross_qi _ b sq)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
