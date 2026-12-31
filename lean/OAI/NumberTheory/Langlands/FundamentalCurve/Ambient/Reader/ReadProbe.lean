module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Probe
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
Probe detection: linear interpolation of infinitesimally-close
algebra maps exhibits elements of any algebra as split coordinates
of its probe maps, readable even on injective scalar extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function
open scoped TensorProduct
open Algebra.TensorProduct

namespace Reader

variable {k A B Q P T : Type} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
variable [CommRing Q] [Algebra k Q] [CommRing P] [Algebra k P] [CommRing T] [Algebra k T]
variable {f g : Q →ₐ[k] P} (h : ∀ x y, (g x - f x) * (g y - f y) = 0)

private def send (h : ∀ x y, (g x - f x) * (g y - f y) = 0) (a : A) : Q →ₐ[k] (A ⊗[k] P) where
  toFun x := 1 ⊗ₜ f x + a ⊗ₜ (g x - f x)
  map_one' := by simp; rfl
  map_zero' := by simp
  commutes' x := by
    simp only [AlgHom.commutes, sub_self, TensorProduct.tmul_zero, add_zero]
    exact includeRight.commutes x
  map_add' x y := by rw [map_add, map_add, add_sub_add_comm,
    TensorProduct.tmul_add, TensorProduct.tmul_add, add_add_add_comm]
  map_mul' x y := by
    have e : g x * g y - f x * f y = f x * (g y - f y) + (g x - f x) * f y := by
      rw [← sub_eq_zero]
      convert h x y using 1
      ring
    simp only [map_mul, add_mul, mul_add, tmul_mul_tmul, h, TensorProduct.tmul_zero,
      add_zero, one_mul, mul_one]
    rw [e, TensorProduct.tmul_add, ← add_assoc, add_right_comm]

private def read (d : P →ₗ[k] k) := (TensorProduct.rid k A).toLinearMap ∘ₗ d.lTensor A

private lemma move (i : A →ₐ[k] B) (a : A) :
    (map i (.id k P)).comp (send h a) = send h (i a) := by
  ext x
  simp [send]

private lemma eval (j : P →ₐ[k] T) (d : T →ₗ[k] k) {x} (hd : d (j (g x - f x)) = 1) (a : A) :
    read d (map (.id k A) j (send h a x)) - d (j (f x)) • (1:A) = a := by
  simp only [send, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_add,
    map_tmul, AlgHom.coe_id, id_eq]
  simp only [read, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rw [hd, one_smul, add_sub_cancel_left]

private lemma read_map (i : A →ₐ[k] B) (d : P →ₗ[k] k) (x) :
    read d (map i (.id k P) x) = i (read d x) := by
  induction x with
  | tmul => simp [read]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

include h

/-- Suppose a square of Hom-sets (into various products Q-B-T etc)
has a "return diagonal" r. Then i already has an inverse. -/
lemma bijective (hne : f ≠ g)
    (i : A →ₐ[k] B) (j : P →ₐ[k] T) (hj : Injective j)
    (r : (Q →ₐ[k] (B ⊗[k] P)) → (Q →ₐ[k] (A ⊗[k] T)))
    (h₁ : ∀ m, r ((map i (.id k P)).comp m) = (map (.id k A) j).comp m)
    (h₂ : ∀ m, (map i (.id k T)).comp (r m) = (map (.id k B) j).comp m) :
    Bijective i := by
  obtain ⟨x,hx⟩ : ∃ x, g x ≠ f x := by
    by_contra! e
    exact hne (DFunLike.ext _ _ e).symm
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one k
    (show j (g x - f x) ≠ 0 by rwa [Ne, map_eq_zero_iff _ hj, sub_eq_zero])
  let inv (b : B) := read d (r (send h b) x) - d (j (f x)) • (1:A)
  have hL (a) : inv (i a) = a := by
    dsimp only [inv]; rw [← move, h₁]
    exact eval h j d hd a
  refine ⟨LeftInverse.injective hL, fun b => ⟨inv b, ?_⟩⟩
  dsimp only [inv]; rw [map_sub, ← read_map, ← AlgHom.comp_apply, h₂, map_smul, map_one]
  exact eval h j d hd b

end Reader
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
