module

public import OAI.NumberTheory.Langlands.AG.BComplex.Tensor
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Triangles and tensor
-/

@[expose] public section
open TensorProduct
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {P P' : BComplex R} {Q Q' : BComplex S} {Z Z' : BComplex T}

/-- Shift through tensor -/
def sh (P P' : BComplex R) : Hom (P.shift.tensor P') (P.tensor P').shift where
  m := LinearMap.id
  p_m i z := by
    change (P.tensor P').p (i+1) z = _
    rw [LinearMap.id_apply]
    induction z using tensorInd P.shift P' with
    | mem n x y h =>
      rw [p_tmul _ _ (show P.Deg (n+1) x from h),p_tmul _ _ h, show i+1-(n+1)=i-n by omega]
    | add _ _ i j => rw [map_add,map_add,i,j]
  d_m z := by
    change -(P.tensor P').d z = _
    rw [LinearMap.id_apply]
    induction z using tensorInd P.shift P' with
    | mem n x y h =>
      rw [d_tmul,d_tmul,h.sign,(show P.Deg (n+1) x from h).sign]
      have e : P.shift.d x = -P.d x := rfl
      rw [e]
      split_ifs <;> first | omega | simp [neg_tmul,add_comm]
    | add _ _ i j => rw [map_add,map_add,neg_add,i,j]

lemma sh_nat (f : Map σ P Q) (g : Map σ P' Q') :
    (f.tensor g).shift.comp (sh P P') ≈ₕ (sh Q Q').comp (f.shift.tensor g) :=
  Rel.refl _

variable {A B C : BComplex R}

def tcM (f : Hom A B) (P : BComplex R) :
    ((cone f).tensor P).M ≃ₗ[R] (cone (f.tensor P.id)).M :=
  prodLeft R R B.M A.M P.M

lemma tc_tmul (f : Hom A B) (P : BComplex R) (b a x) :
    (tcM f P).toLinearMap ((b,a) ⊗ₜ x) = (b ⊗ₜ x, a ⊗ₜ x) :=
  prodLeft_tmul ..

lemma d_cone (f : Hom A B) (b a) :
    (cone f).d (b,a) = (B.d b + f.m a, -A.d a) := rfl

/-- Tensor commutes with cone -/
def tc (f : Hom A B) (P : BComplex R) :
    Hom ((cone f).tensor P) (cone (f.tensor P.id)) where
  m := (tcM f P).toLinearMap
  p_m i z := by
    induction z using tensorInd (cone f) P with
    | mem n y x h =>
      obtain ⟨b,a⟩ := y
      have hb : B.Deg n b := congrArg Prod.fst h
      have ha : A.Deg (n+1) a := congrArg Prod.snd h
      rw [tc_tmul,p_tmul _ _ h,tc_tmul]
      change ((B.tensor P).p i (b ⊗ₜ x), (A.tensor P).p (i+1) (a ⊗ₜ x)) = _
      rw [p_tmul _ _ hb,p_tmul _ _ ha,show i+1-(n+1)=i-n by omega]
    | add _ _ i j => rw [map_add,map_add,i,j,map_add,map_add]
  d_m z := by
    induction z using tensorInd (cone f) P with
    | mem n y x h =>
      obtain ⟨b,a⟩ := y
      have hb : B.Deg n b := congrArg Prod.fst h
      have ha : A.Deg (n+1) a := congrArg Prod.snd h
      have e : (cone f).sign (b,a) = (B.sign b,-A.sign a) := by
        rw [h.sign,hb.sign,ha.sign]
        split_ifs <;> first | omega | simp
      rw [tc_tmul,d_cone,d_tmul,d_tmul,d_tmul,tensor_m,d_cone,e,map_add,tc_tmul,tc_tmul,
        id_m,LinearMap.id_apply,add_tmul,neg_tmul,neg_tmul,neg_add]
      congr 1
      exact add_right_comm _ _ _
    | add _ _ i j => rw [map_add,map_add,i,j,map_add,map_add]

lemma tc_eqv (f : Hom A B) (P : BComplex R) : (tc f P).IsEqv :=
  isEqv_of_bijective (tcM f P).bijective

lemma tc_in (f : Hom A B) (P : BComplex R) :
    (tc f P).comp ((inCone f).tensor P.id) ≈ₕ inCone (f.tensor P.id) := by
  apply Rel.of
  apply tensor_ext
  intro b x
  rw [comp_m,tensor_m]
  change (tcM f P).toLinearMap ((b,0) ⊗ₜ x) = (b ⊗ₜ x,0)
  rw [tc_tmul,zero_tmul]

lemma tc_out (f : Hom A B) (P : BComplex R) :
    (outCone (f.tensor P.id)).comp (tc f P) ≈ₕ
      (sh A P).comp ((outCone f).tensor P.id) := by
  apply Rel.of
  apply tensor_ext
  rintro ⟨b,a⟩ x
  rw [comp_m,comp_m,tensor_m]
  change ((tcM f P).toLinearMap ((b,a) ⊗ₜ x)).2 = a ⊗ₜ x
  rw [tc_tmul]

lemma tensor_comp_rel (f : Map σ P Q) (g : Map σ P' Q') (i : Map τ Q Z) (j : Map τ Q' Z') :
    (i.tensor j).comp (f.tensor g) ≈ₕ (i.comp f).tensor (j.comp g) :=
  Rel.of (tensor_comp ..)

lemma Triangle.tensor {f : Hom A B} {g : Hom B C} {h : Hom C A.shift}
    (t : Triangle f g h) (P : BComplex R) :
    Triangle (f.tensor P.id) (g.tensor P.id) ((sh A P).comp (h.tensor P.id)) := by
  obtain ⟨e,he,hei,heo⟩ := t
  obtain ⟨i,a,b⟩ := tc_eqv f P
  have hi : i.IsEqv := ⟨_,b,a⟩
  refine ⟨(e.tensor P.id).comp i,(he.tensor (isEqv_id _)).comp hi, ?_, ?_⟩
  · have u := ((tc_in f P).symm.post i).trans (a.pre ((inCone f).tensor P.id))
    exact (u.post (e.tensor P.id)).trans
      ((tensor_comp_rel (inCone f) P.id e P.id).trans (hei.tensor₁ P.id))
  · have u := ((tensor_comp_rel e P.id h P.id).trans (heo.tensor₁ P.id)).post (sh A P)
    exact ((u.trans (tc_out f P).symm).pre i).trans (b.post (outCone _))

end OAI.NumberTheory.Langlands.AG.BComplex
