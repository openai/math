module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag
import Mathlib.Tactic.LinearCombination

/-!
Transport scalar multiplication via an equivalence of algebra categories.
A split surjection of algebras has square-zero kernel iff it admits a Fold:
a fiberwise addition law compatible with zero; necessarily then given by
the obvious additive formula. This allows pulling scalar actions back
with ring action laws and naturality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Limits

namespace FieldRead

variable {k l : Type} [Field k] [Field l]

/-- Split surjection to A. -/
structure Spl (A : CommAlgCat.{0} k) where
  T : CommAlgCat.{0} k
  i : A ⟶ T
  r : T ⟶ A
  w : i ≫ r = 𝟙 _

namespace Spl

variable {A B : CommAlgCat.{0} k} (S : Spl A)

def map (F : CommAlgCat.{0} k ⥤ CommAlgCat.{0} l) : Spl (F.obj A) :=
  ⟨F.obj S.T, F.map S.i, F.map S.r, by rw [← F.map_comp,S.w,F.map_id]⟩

def Nil : Prop := ∀ x y : S.T, S.r x = 0 → S.r y = 0 → x * y = 0

@[simp] lemma ri (x : A) : S.r (S.i x) = x := congrArg (· x) S.w

lemma nil_step (h : S.Nil) (x y : S.T) :
    (x - S.i (S.r x)) * (y - S.i (S.r y)) = 0 :=
  h _ _ (by simp) (by simp)

/-- Scalar endomorphism of split square-zero extension. -/
def scale (h : S.Nil) (a : A) : S.T ⟶ S.T :=
  CommAlgCat.ofHom
    { toFun := fun x => S.i (S.r x) + S.i a * (x - S.i (S.r x))
      map_zero' := by simp
      map_add' := by intros; simp only [map_add]; ring
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [map_mul]
        linear_combination (S.i a - S.i a ^ 2) * S.nil_step h x y
      commutes' := fun c => by simp }

variable (h : S.Nil)

lemma scale_apply (a : A) (x : S.T) :
    S.scale h a x = S.i (S.r x) + S.i a * (x - S.i (S.r x)) := rfl

lemma i_scale (a : A) : S.i ≫ S.scale h a = S.i := by
  ext; simp [scale_apply]

lemma scale_proj (a : A) (x : S.T) : S.r (S.scale h a x) = S.r x := by simp [scale_apply]

lemma scale_r (a : A) : S.scale h a ≫ S.r = S.r := by ext; exact scale_proj S h a _

lemma scale_one : S.scale h 1 = 𝟙 _ := by ext; simp [scale_apply]

lemma scale_mul (a b : A) : S.scale h (a*b) = S.scale h a ≫ S.scale h b := by
  ext
  rw [scale_apply, CommAlgCat.comp_apply, scale_apply, scale_proj, scale_apply, map_mul]
  ring

lemma scale_add (a b : A) (x : S.T) :
    S.scale h (a+b) x = S.scale h a x + S.scale h b x - S.i (S.r x) := by
  simp only [scale_apply, map_add]
  ring

lemma scale_nat (S' : Spl B) (h' : S'.Nil) (f : A ⟶ B) (g : S.T ⟶ S'.T)
    (e₁ : S.i ≫ g = f ≫ S'.i) (e₂ : S.r ≫ f = g ≫ S'.r) (a : A) :
    S.scale h a ≫ g = g ≫ S'.scale h' (f a) := by
  have e₁' (x) : g (S.i x) = S'.i (f x) := congrArg (· x) e₁
  have e₂' (x) : f (S.r x) = S'.r (g x) := congrArg (· x) e₂
  ext
  simp [scale_apply,e₁',e₂']

/-- A fold diagram tests square-zero categorically. -/
structure Fold where
  W : CommAlgCat.{0} k
  p : W ⟶ S.T
  q : W ⟶ S.T
  sq : IsPullback p q S.r S.r
  u : S.T ⟶ W
  v : S.T ⟶ W
  up : u ≫ p = 𝟙 _
  uq : u ≫ q = S.r ≫ S.i
  vp : v ≫ p = S.r ≫ S.i
  vq : v ≫ q = 𝟙 _
  fold : W ⟶ S.T
  uf : u ≫ fold = 𝟙 _
  vf : v ≫ fold = 𝟙 _

lemma fold_exists : S.Nil → Nonempty S.Fold := by
  intro h
  suffices ∀ (W : CommAlgCat.{0} k) (p q : W ⟶ S.T), IsPullback p q S.r S.r → Nonempty S.Fold from
    this _ _ _ (.of_hasPullback ..)
  intro W p q s
  have e (x) : S.r (q x) = S.r (p x) := congrArg (· x) s.w.symm
  let f : W ⟶ S.T := CommAlgCat.ofHom
    { toFun := fun x => p x + q x - S.i (S.r (p x))
      map_zero' := by simp
      map_add' := by intros; simp only [map_add]; ring
      map_one' := by simp
      map_mul' := by
        intro x y
        have h₁ := S.nil_step h (p x) (q y)
        have h₂ := S.nil_step h (q x) (p y)
        rw [e] at h₁ h₂
        simp only [map_mul]
        linear_combination - h₁ - h₂
      commutes' := fun _ => by simp }
  obtain ⟨u,up,uq⟩ := s.exists_lift (𝟙 _) (S.r ≫ S.i) (by simp [S.w])
  obtain ⟨v,vp,vq⟩ := s.exists_lift (S.r ≫ S.i) (𝟙 _) (by simp [S.w])
  refine ⟨⟨W,p,q,s,u,v,up,uq,vp,vq,f,?_,?_⟩⟩
  · ext x
    change (u ≫ p) x + (u ≫ q) x - S.i (S.r ((u ≫ p) x)) = _
    simp [up,uq]
  · ext x
    change (v ≫ p) x + (v ≫ q) x - S.i (S.r ((v ≫ p) x)) = _
    simp [vp,vq]

namespace Fold

variable {S} (D : S.Fold)

def map (F : CommAlgCat.{0} k ⥤ CommAlgCat.{0} l) [F.IsEquivalence] :
    (S.map F).Fold := by
  refine ⟨_, F.map D.p, F.map D.q, D.sq.map F, F.map D.u, F.map D.v, ?_, ?_, ?_, ?_,
    F.map D.fold, ?_, ?_⟩ <;>
    simp only [Spl.map, ← F.map_comp,D.up,D.uq,D.vp,D.vq,D.uf,D.vf,F.map_id]

open Polynomial in
lemma ext {x y} (h : D.p x = D.p y) (h' : D.q x = D.q y) : x = y := by
  let e (x) : CommAlgCat.of k k[X] ⟶ D.W := CommAlgCat.ofHom (aeval x)
  have eqn (x) : e x X = x := aeval_X _
  have E : e x = e y := by
    apply D.sq.hom_ext
    all_goals
      apply ConcreteCategory.ext
      apply Polynomial.algHom_ext
    · change D.p (e x X) = D.p (e y X)
      rw [eqn,eqn,h]
    · change D.q (e x X) = D.q (e y X)
      rw [eqn,eqn,h']
  rw [← eqn x, E, eqn]

lemma pu (x) : D.p (D.u x) = x := congrArg (· x) D.up
lemma qu (x) : D.q (D.u x) = S.i (S.r x) := congrArg (· x) D.uq
lemma pv (x) : D.p (D.v x) = S.i (S.r x) := congrArg (· x) D.vp
lemma qv (x) : D.q (D.v x) = x := congrArg (· x) D.vq
lemma fu (x) : D.fold (D.u x) = x := congrArg (· x) D.uf
lemma fv (x) : D.fold (D.v x) = x := congrArg (· x) D.vf

include D in
lemma nil : S.Nil := by
  intro x y hx hy
  have E : D.u x * D.v y = 0 := D.ext (by simp [pv,hy]) (by simp [qu,hx])
  simpa [fu,fv] using congrArg (fun t => D.fold t) E

lemma fold_apply (w) : D.fold w = D.p w + D.q w - S.i (S.r (D.p w)) := by
  have e : S.r (D.q w) = S.r (D.p w) := congrArg (· w) D.sq.w.symm
  have E : w = D.u (D.p w) + D.v (D.q w) - D.u (S.i (S.r (D.p w))) :=
    D.ext (by simp [pu,pv,e]) (by simp [qu,qv])
  simpa [fu,fv] using congrArg (fun t => D.fold t) E

end Fold

variable (F : CommAlgCat.{0} k ⥤ CommAlgCat.{0} l) [F.IsEquivalence]

lemma nil_map (h : S.Nil) : (S.map F).Nil :=
  (Classical.choice (S.fold_exists h) |>.map F).nil

/-- Transport the scalar action back across equivalence. -/
def lower (a : F.obj A) : S.T ⟶ S.T :=
  F.preimage ((S.map F).scale (S.nil_map F h) a)

lemma lower_image (a : F.obj A) : F.map (S.lower h F a) = (S.map F).scale (S.nil_map F h) a :=
  F.map_preimage _

lemma i_lower (a) : S.i ≫ S.lower h F a = S.i := by
  apply F.map_injective
  rw [F.map_comp, lower_image]
  exact i_scale (S.map F) _ _

lemma lower_r (a) : S.lower h F a ≫ S.r = S.r := by
  apply F.map_injective
  rw [F.map_comp, lower_image]
  exact scale_r (S.map F) _ _

lemma lower_nat (S' : Spl B) (h' : S'.Nil) (f : A ⟶ B) (g : S.T ⟶ S'.T)
    (e₁ : S.i ≫ g = f ≫ S'.i) (e₂ : S.r ≫ f = g ≫ S'.r) (a) :
    S.lower h F a ≫ g = g ≫ S'.lower h' F (F.map f a) := by
  apply F.map_injective
  rw [F.map_comp, F.map_comp, lower_image, lower_image]
  refine scale_nat _ (S.nil_map F h) _ (S'.nil_map F h') (F.map f) (F.map g) ?_ ?_ a <;>
    simp only [map, ← F.map_comp,e₁,e₂]

lemma lower_one : S.lower h F 1 = 𝟙 _ := by
  apply F.map_injective
  rw [lower_image,F.map_id]
  exact scale_one _ _

lemma lower_mul (a b) : S.lower h F (a*b) = S.lower h F a ≫ S.lower h F b := by
  apply F.map_injective
  rw [F.map_comp, lower_image, lower_image, lower_image]
  exact scale_mul _ _ _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma lower_add (a b) (x : S.T) :
    S.lower h F (a+b) x = S.lower h F a x + S.lower h F b x - S.i (S.r x) := by
  obtain ⟨D⟩ := S.fold_exists h
  obtain ⟨f,hp,hq⟩ := D.sq.exists_lift (S.lower h F a) (S.lower h F b) (by rw [lower_r,lower_r])
  have e : S.lower h F (a+b) = f ≫ D.fold := by
    apply F.map_injective
    rw [lower_image,F.map_comp]
    ext y
    change (S.map F).scale _ (a+b) y = (D.map F).fold (F.map f y)
    rw [scale_add, (D.map F).fold_apply]
    have p := congrArg (fun z => F.map z y) hp
    have q := congrArg (fun z => F.map z y) hq
    simp only [F.map_comp, CommAlgCat.comp_apply, lower_image] at p q
    unfold Fold.map
    dsimp only
    erw [p,q,scale_proj]
    rfl
  rw [e,CommAlgCat.comp_apply,D.fold_apply]
  rw [show D.p (f x) = _ from congrArg (· x) hp, show D.q (f x) = _ from congrArg (· x) hq]
  rw [show S.r (S.lower h F a x) = _ from congrArg (· x) (S.lower_r h F a)]

end Spl

end FieldRead
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
