module

public import OAI.NumberTheory.Langlands.Arena.Crystal
public import OAI.NumberTheory.Langlands.Arena.Tensor
public import OAI.NumberTheory.Langlands.HTensor

/-!
# Tensor step for polarizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena

open Hyper
open scoped HTensor InnerProductSpace

variable {A B : Arena} {a : A} {b : B} {m n : ℤ}

def bothEquiv (f : A ≃L[ℂ] A) (g : B ≃L[ℂ] B) :
    A.tensor B ≃L[ℂ] A.tensor B :=
  ContinuousLinearEquiv.equivOfInverse'
    (both f.toContinuousLinearMap g.toContinuousLinearMap)
    (both f.symm.toContinuousLinearMap g.symm.toContinuousLinearMap)
    (box_ext fun _ _ => by simp)
    (box_ext fun _ _ => by simp)

lemma bothEquiv_box (f : A ≃L[ℂ] A) (g : B ≃L[ℂ] B) (x y) :
    bothEquiv f g (box x y) = box (f x) (g y) := both_box _ _ _ _

lemma bothEquiv_symm_box (f : A ≃L[ℂ] A) (g : B ≃L[ℂ] B) (x y) :
    (bothEquiv f g).symm (box x y) = box (f.symm x) (g.symm y) := both_box _ _ _ _

lemma expo_central (ha : A.gr.Homog 2 a) (x) : Commute (A.expo a) x := by
  obtain ⟨k, _, e⟩ := A.exists_expo_mul (A.nilpotent_two ha) 1
  simp only [mul_one] at e
  rw [e]
  exact Commute.sum_left _ _ _ (fun _ _ =>
    ((show Commute a x from A.central ha x).pow_left _).smul_left _)

lemma expo_box (ha : A.gr.Homog 2 a) (hb : B.gr.Homog 2 b) (x y) :
    (A.tensor B).expo (left A B a + right A B b) * box x y =
      box (A.expo a * x) (B.expo b * y) := by
  have hl := (left A B).homog ha
  have hr := (right A B).homog hb
  rw [(A.tensor B).expo_add ((A.tensor B).nilpotent_two hl)
      ((A.tensor B).nilpotent_two hr) ((A.tensor B).central hl _),
    mul_assoc,← left_right,(expo_central hr _).left_comm,
    ← A.map_expo _ (A.nilpotent_two ha), ← B.map_expo _ (B.nilpotent_two hb),
    ← map_mul, ← mul_assoc, ← map_mul,left_right]

@[elab_as_elim] lemma box_homog_cases {P : A.tensor B → Prop} {i}
    (x : A.tensor B) (hx : (A.tensor B).gr.Homog i x)
    (closed : IsClosed {x | P x})
    (box : ∀ j k x y, A.gr.Homog j x → B.gr.Homog k y → i = j+k → P (box x y))
    (add : ∀ x y, P x → P y → P (x+y)) : P x :=
  A.homog_tensor_induction B hx closed box add

/-- Weyl data on a tensor product. -/
def Weyl.tensor (p : A.Weyl m a) (q : B.Weyl n b) :
    (A.tensor B).Weyl (m+n) (left A B a + right A B b) where
  w := bothEquiv p.w q.w
  ample := ((left A B).homog p.ample).add ((right A B).homog q.ample)
  reverse {d x} hx :=
    box_homog_cases x hx
      (((A.tensor B).gr.isClosed _).preimage (bothEquiv p.w q.w).continuous)
      (fun j k x y hx hy he => by
        rw [bothEquiv_box,show 2*(m+n)-d=2*m-j+(2*n-k) by omega]
        exact homog_box (p.reverse hx) (q.reverse hy))
      (fun _ _ hx hy => by rw [map_add]; exact hx.add hy)
  bruhat x := by
    induction x using A.tensor_induction B with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [mul_add,hx,hy]
    | box x y =>
      have ha : A.gr.Homog 2 (-a) := by simpa using p.ample.smul (-1)
      have hb : B.gr.Homog 2 (-b) := by simpa using q.ample.smul (-1)
      rw [expo_box p.ample q.ample,bothEquiv_symm_box,expo_box p.ample q.ample,
        bothEquiv_symm_box,neg_add, ← map_neg, ← map_neg,expo_box ha hb,
        bothEquiv_box,p.bruhat,q.bruhat]

variable {j : A.JHom} {k : B.JHom} {t : A →L[ℂ] ℂ} {u : B →L[ℂ] ℂ}

def weave (t : A →L[ℂ] ℂ) (u : B →L[ℂ] ℂ) : A.tensor B →L[ℂ] ℂ :=
  lift ((ContinuousLinearMap.mul ℂ ℂ).bilinearComp t u)

lemma weave_box (x y) : weave t u (box x y) = t x * u y := lift_box _ _ _

lemma Focus.tensor (ht : A.Focus t m) (hu : B.Focus u n) :
    (A.tensor B).Focus (weave t u) (m+n) := by
  intro i x hx h
  refine box_homog_cases x hx (isClosed_eq (by fun_prop) continuous_const)
    (fun d e x y hx hy he => ?_) (fun _ _ hx hy => by rw [map_add,hx,hy,zero_add])
  rw [weave_box]
  by_cases he : d = m
  · rw [hu hy (by omega),mul_zero]
  · rw [ht hx he,zero_mul]

namespace Crystal

abbrev BridgeType (j : A.JHom) (t : A →L[ℂ] ℂ) (k : B.JHom) (u : B →L[ℂ] ℂ) :=
  (A.tensor B).Crystal (tensMap j k) (weave t u)

/-- Witness that the completion for the tensor is given by Hilbert tensor. -/
structure Bridge (C : A.Crystal j t) (D : B.Crystal k u) (F : BridgeType j t k u) where
  e : F ≃ₗᵢ[ℂ] C ⊗₂[ℂ] D
  e_box (x y) : e (F.i (box x y)) = C.i x ⊗₂ₜ[ℂ] D.i y

namespace Bridge

variable {C : A.Crystal j t} {D : B.Crystal k u} {F : BridgeType j t k u} (r : Bridge C D F)

include r in
lemma inner_box (x y z w) :
    ⟪F.i (box x y), F.i (box z w)⟫_ℂ = ⟪C.i x,C.i z⟫_ℂ * ⟪D.i y,D.i w⟫_ℂ := by
  rw [← r.e.inner_map_map,r.e_box,r.e_box,HTensor.inner_tmul]

variable (f : C ≃L[ℂ] C) (g : D ≃L[ℂ] D)

def mapAux : C ⊗₂[ℂ] D ≃L[ℂ] C ⊗₂[ℂ] D :=
  ContinuousLinearEquiv.equivOfInverse'
    (HTensor.map f.toContinuousLinearMap g.toContinuousLinearMap)
    (HTensor.map f.symm.toContinuousLinearMap g.symm.toContinuousLinearMap)
    (HTensor.ext fun _ _ => by simp)
    (HTensor.ext fun _ _ => by simp)

def map : F ≃L[ℂ] F := by
  let l := r.e.toContinuousLinearEquiv
  exact l.trans ((mapAux f g).trans l.symm)

lemma e_map_box (x y) :
    r.e (r.map f g (F.i (box x y))) = f (C.i x) ⊗₂ₜ[ℂ] g (D.i y) := by
  change r.e (r.e.symm (HTensor.map _ _ (r.e _))) = _
  rw [r.e.apply_symm_apply,r.e_box,HTensor.map_tmul]
  rfl

private lemma sign_change (m n d e d' : ℤ) (c : ℂ) (h : d' ≠ d → c = 0)
    (he : m = 2*n-e) :
    sgn ℂ (m*d') * c = sgn ℂ (d*e) * c := by
  by_cases hd : d' = d
  · subst d' m
    rw [show (2*n-e)*d = n*d+n*d + -(d*e) by ring,
      sgn_add,sgn_add,sgn_sq,one_mul,sgn_neg]
  · rw [h hd,mul_zero,mul_zero]

variable (p : C.Polar m a) (q : D.Polar n b)

private lemma pure_polar (ht : A.Focus t (2*m))
    {d e d' : ℤ} {x y z} (hx : A.gr.Homog d x) (hy : B.gr.Homog e y)
    (hz : A.gr.Homog d' z) (w) :
    weave t u (bothEquiv p.w q.w (box x y) * tensMap j k (box z w)) =
      turn (d+e) * ⟪r.map p.s q.s (F.i (box z w)), r.map p.s q.s (F.i (box x y))⟫_ℂ := by
  rw [bothEquiv_box,tensMap_box,box_mul_sgn (q.reverse hy) (j.homog hz),
    map_smul,smul_eq_mul,weave_box,
    sign_change (2*n-e) n d e d' _ (fun h => by
      rw [ht (A.homog_mul (p.reverse hx) (j.homog hz)) (by omega),zero_mul]) rfl,
    p.polar hx,q.polar hy,turn_add,
    ← r.e.inner_map_map (r.map p.s q.s _),r.e_map_box,r.e_map_box,HTensor.inner_tmul]
  ring

def tensor (ht : A.Focus t (2*m)) :
    F.Polar (m+n) (left A B a + right A B b) where
  toWeyl := p.toWeyl.tensor q.toWeyl
  big := r.map p.big q.big
  big_i x := by
    change r.map p.big q.big (F.i x) = F.i (bothEquiv p.w q.w x)
    have := map_continuous F.i
    induction x using A.tensor_induction B with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | box =>
      apply r.e.injective
      rw [r.e_map_box,bothEquiv_box,r.e_box,p.big_i,q.big_i]
  s := r.map p.s q.s
  polar {i x} hx y := by
    change weave t u (bothEquiv p.w q.w x * tensMap j k y) = _
    have hi := map_continuous F.i
    have hj := map_continuous (tensMap j k)
    refine box_homog_cases x hx (isClosed_eq (by fun_prop) (by fun_prop))
      (fun d e v w hv hw he => ?_)
      (fun _ _ hx hy => by simp [add_mul,hx,hy,inner_add_right,mul_add])
    subst i
    induction y using A.box_induction B with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [mul_add,hx,hy,inner_add_left]
    | box _ _ _ _ hz _ => exact r.pure_polar p q ht hv hw hz _

end Bridge
end Crystal
end OAI.NumberTheory.Langlands.Arena
