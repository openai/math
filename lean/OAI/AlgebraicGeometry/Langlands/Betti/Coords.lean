module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade
import Mathlib.Tactic.LinearCombination

/-!
Wirtinger axes and the complex cotangent basis.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open scoped ComplexConjugate
open Complex (I)
variable {n : ℕ}

/-- Tangent unit vector. -/
def unitVec (i : Fin n) : V n := Pi.single i 1

lemma v_repr (x : V n) : ∑ i, x i • unitVec i = x := by
  simp only [unitVec, ← Pi.single_smul, smul_eq_mul, mul_one]
  exact Finset.univ_sum_single x

lemma v_repr_real (x : V n) :
    ∑ i, ((x i).re • unitVec i + (x i).im • (I • unitVec i)) = x := by
  simp only [← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  exact v_repr x

namespace Cot

lemma ext_axes {f g : Cot n}
    (hr : ∀ i, f (unitVec i) = g (unitVec i))
    (hi : ∀ i, f (I • unitVec i) = g (I • unitVec i)) : f = g := by
  ext x : 1
  rw [← v_repr_real x]
  simp only [map_sum, map_add, map_smul, hi, hr]

def z (i : Fin n) : Cot n := ContinuousLinearMap.proj i

def b (i : Fin n) : Cot n := Complex.conjCLE.toContinuousLinearMap.comp (z i)

lemma z_apply (i : Fin n) (x) : z i x = x i := rfl

lemma b_apply (i : Fin n) (x) : b i x = conj (x i) := rfl

private lemma add_smul' (r s : ℂ) (f : Cot n) :
    (r+s) • f = r • f + s • f := add_smul r s f

def encode : (V n × V n) →ₗ[ℂ] Cot n where
  toFun p := (∑ i, p.1 i • z i) + ∑ i, p.2 i • b i
  map_add' := by
    intro p q
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_smul', Finset.sum_add_distrib]
    exact add_add_add_comm ..
  map_smul' := by
    intros
    simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_assoc, ← Finset.smul_sum, smul_add]

lemma encode_apply (p : V n × V n) (x) :
    encode p x = (∑ i, p.1 i * x i) + ∑ i, p.2 i * conj (x i) := by
  simp [encode, z_apply, b_apply]

lemma encode_unitVec (p : V n × V n) (i : Fin n) :
    encode p (unitVec i) = p.1 i + p.2 i := by
  simp [encode_apply, unitVec, Pi.single_apply, apply_ite]

lemma encode_I_unitVec (p : V n × V n) (i : Fin n) :
    encode p (I • unitVec i) = p.1 i * I - p.2 i * I := by
  simp [encode_apply, unitVec, Pi.single_apply, apply_ite, sub_eq_add_neg]

def iso : (V n × V n) ≃ₗ[ℂ] Cot n where
  __ := encode
  invFun f :=
    (fun i => (f (unitVec i) - f (I • unitVec i) * I) / 2,
     fun i => (f (unitVec i) + f (I • unitVec i) * I) / 2)
  left_inv := by
    intro p
    simp only [LinearMap.toFun_eq_coe, encode_unitVec, encode_I_unitVec,
      sub_mul, mul_assoc, Complex.I_mul_I]
    exact Prod.ext (funext fun i => by dsimp; ring) (funext fun i => by dsimp; ring)
  right_inv := by
    intro f
    simp only [LinearMap.toFun_eq_coe]
    apply ext_axes
    · intro i
      rw [encode_unitVec]
      ring
    · intro i
      rw [encode_I_unitVec]
      linear_combination -(f (I • unitVec i)) * Complex.I_mul_I

lemma iso_apply (p : V n × V n) :
    iso p = (∑ i, p.1 i • z i) + ∑ i, p.2 i • b i := rfl

private lemma zero_smul' (f : Cot n) : (0 : ℂ) • f = 0 := zero_smul ℂ f

lemma iso_z (i : Fin n) : iso (unitVec i, 0) = z i := by
  simp [iso_apply, zero_smul', unitVec, Pi.single_apply]

lemma iso_b (i : Fin n) : iso (0, unitVec i) = b i := by
  simp [iso_apply, zero_smul', unitVec, Pi.single_apply]

lemma of_complexLinear (f : V n →L[ℂ] ℂ) :
    (f.restrictScalars ℝ : Cot n) = ∑ i, f (unitVec i) • z i := by
  ext x : 1
  change f x = _
  conv_lhs => rw [← v_repr x]
  simp [z_apply, mul_comm]

end Cot

namespace Blade

def dz (i : Fin n) := cov (Cot.z i)
def db (i : Fin n) := cov (Cot.b i)

lemma cc_dz (i : Fin n) : cc (dz i) = db i := cc_cov _
lemma cc_db (i : Fin n) : cc (db i) = dz i := by rw [← cc_dz, cc_cc]
lemma flip_dz (i : Fin n) : flip (dz i) = -dz i := flip_cov _
lemma flip_db (i : Fin n) : flip (db i) = -db i := flip_cov _

lemma dz_mul (i : Fin n) (a) : dz i * a = flip a * dz i := cov_mul ..
lemma db_mul (i : Fin n) (a) : db i * a = flip a * db i := cov_mul ..

lemma cov_iso (p : V n × V n) :
    cov (Cot.iso p) = (∑ i, p.1 i • dz i) + ∑ i, p.2 i • db i := by
  simp [dz, db, Cot.iso_apply]

lemma cov_complex (f : V n →L[ℂ] ℂ) :
    cov (f.restrictScalars ℝ) = ∑ i, f (unitVec i) • dz i := by
  simp only [Cot.of_complexLinear, map_sum, map_smul, dz]

lemma pull_dz {m : ℕ} (L : V m →L[ℂ] V n) (i : Fin n) :
    pull (L.restrictScalars ℝ) (dz i) = ∑ j, L (unitVec j) i • dz j := by
  rw [dz, pull_cov]
  exact cov_complex ((ContinuousLinearMap.proj i).comp L)

lemma pull_db {m : ℕ} (L : V m →L[ℂ] V n) (i : Fin n) :
    pull (L.restrictScalars ℝ) (db i) = ∑ j, conj (L (unitVec j) i) • db j := by
  rw [← cc_dz, pull_cc, pull_dz]
  simp only [map_sum, cc_smul, cc_dz]

@[elab_as_elim]
lemma induction_z {P : Blade n → Prop} (one : P 1)
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (r : ℂ) a, P a → P (r • a))
    (dz : ∀ i a, P a → P (dz i * a))
    (db : ∀ i a, P a → P (db i * a)) (a : Blade n) : P a := by
  have zero : P 0 := by simpa using smul 0 _ one
  refine induction one add smul ?_ a
  intro f b hb
  obtain ⟨p, rfl⟩ := Cot.iso.surjective f
  simp only [cov_iso, add_mul, Finset.sum_mul, smul_mul_assoc]
  apply add
  · exact Finset.sum_induction _ _ add zero (fun i _ => smul _ _ (dz i b hb))
  · exact Finset.sum_induction _ _ add zero (fun i _ => smul _ _ (db i b hb))

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
