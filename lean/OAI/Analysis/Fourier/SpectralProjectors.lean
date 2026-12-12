module

public import OAI.Analysis.PermutationMatrix
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Spectral projectors of finite additive actions

The character averages of a permutation action are orthogonal idempotents. Their generating
matrix is multiplicative and transforms by relabeling under a change of marking.
-/

@[expose] public noncomputable section

namespace OAI.Analysis.Fourier
open Matrix
open Equiv (Perm)

variable {N : ℕ} [NeZero N] {ζ : ℂ} {J m : Type}

section
variable [DecidableEq m] [Fintype J] [DecidableEq J]

/-- The Fourier projector onto the given frequency of the additive action. -/
def spectralProjector (ζ : ℂ) (P : (J → ZMod N) → Perm m) (j : J → ZMod N) : Matrix m m ℂ :=
  (Fintype.card (J → ZMod N) : ℂ)⁻¹ •
    ∑ d, (ζ ^ (-(j ⬝ᵥ d)).val) • (P d).pmat ℂ

/-- The generating matrix whose coefficients are the Fourier projectors. -/
def characterMatrix {A : Type*} [CommSemiring A] [Algebra ℂ A] (ζ : ℂ) (P : (J → ZMod N) → Perm m) (v : J → A) : Matrix m m A :=
  ∑ j : J → ZMod N, (∏ k, (v k) ^ (j k).val) • (spectralProjector ζ P j).map (algebraMap ℂ A)

end

/-! ## Scalar phases -/

section
variable (hζ : IsPrimitiveRoot ζ N)
include hζ

lemma powVal_add (x y : ZMod N) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val :=
  (AddChar.zmodChar N hζ.pow_eq_one).map_add_eq_mul _ _

lemma powVal_nsmul (n : ℕ) (x : ZMod N) :
    ζ ^ (n • x).val = (ζ ^ x.val) ^ n :=
  (AddChar.zmodChar N hζ.pow_eq_one).map_nsmul_eq_pow _ _

lemma powVal_mul (x y : ZMod N) :
    ζ ^ (x * y).val = (ζ ^ x.val) ^ y.val := by
  rw [← powVal_nsmul hζ, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm y]

lemma powVal_sum (s : Finset J) (f : J → ZMod N) :
    ζ ^ (∑ j ∈ s, f j).val = ∏ j ∈ s, ζ ^ (f j).val := by
  classical
  induction s using Finset.induction_on <;> simp_all [powVal_add hζ]

lemma powVal_eq_one (x : ZMod N) : ζ ^ x.val = 1 ↔ x = 0 :=
  AddChar.IsPrimitive.zmod_char_eq_one_iff N
    (AddChar.zmodChar_primitive_of_primitive_root N hζ) x

omit [NeZero N] in
lemma powVal_primitive (χ : (ZMod N)ˣ) : IsPrimitiveRoot (ζ ^ χ.val.val) N :=
  hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime χ)

variable [Fintype J] [DecidableEq J]

-- Orthogonality of the additive characters indexed by frequency tuples.
private lemma sum_powVal_dot (j : J → ZMod N) :
    ∑ d : J → ZMod N, ζ ^ (j ⬝ᵥ d).val =
      if j = 0 then (Fintype.card (J → ZMod N) : ℂ) else 0 := by
  by_cases hj : j = 0
  · simp [hj]
  rw [ite_eq_right hj]
  let ψ : AddChar (J → ZMod N) ℂ :=
    { toFun := fun d => ζ ^ (j ⬝ᵥ d).val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intro a b; simp only [dotProduct_add, powVal_add hζ] }
  change ∑ d, ψ d = 0
  rw [AddChar.sum_eq_zero_iff_ne_zero]
  intro he
  apply hj
  funext k
  have : ψ (Pi.single k 1) = 1 := by rw [he]; rfl
  change ζ ^ (j ⬝ᵥ (Pi.single k 1)).val = 1 at this
  simpa using (powVal_eq_one hζ _).mp this

end

/-! ## Fourier projectors -/

variable [Fintype J] [DecidableEq J] [DecidableEq m]

section

variable (hζ : IsPrimitiveRoot ζ N) {P : (J → ZMod N) → Perm m}
  (hP : ∀ d e, P (d + e) = P d * P e)
include hζ hP

lemma sum_spectralProjector : ∑ j, spectralProjector ζ P j = 1 := by
  have hp : P 0 = 1 := by simpa using (hP 0 0).symm
  unfold spectralProjector
  rw [← Finset.smul_sum, Finset.sum_comm]
  have key (j d : J → ZMod N) : -(j ⬝ᵥ d) = (-d) ⬝ᵥ j := by
    rw [neg_dotProduct, dotProduct_comm j]
  simp_rw [key, ← Finset.sum_smul, sum_powVal_dot hζ]
  simp [ite_smul, hp, smul_smul]

variable [Fintype m]

lemma pmat_mul_spectralProjector (d j : J → ZMod N) :
    (P d).pmat ℂ * spectralProjector ζ P j = (ζ ^ (j ⬝ᵥ d).val) • spectralProjector ζ P j := by
  unfold spectralProjector
  rw [Matrix.mul_smul, smul_comm (ζ ^ _), Matrix.mul_sum]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft d) _ _ fun e => ?_
  rw [Matrix.mul_smul, show Equiv.addLeft d e = d + e from rfl, hP, Equiv.pmat_mul_perm, smul_smul,
      ← powVal_add hζ, dotProduct_add, neg_add, add_neg_cancel_left]

lemma spectralProjector_eq_zero {d j : J → ZMod N}
    (hd : P d = 1) (hne : j ⬝ᵥ d ≠ 0) :
    spectralProjector ζ P j = 0 := by
  have hzero : (ζ ^ (j ⬝ᵥ d).val - 1) • spectralProjector ζ P j = 0 := by
    rw [sub_smul, ← pmat_mul_spectralProjector hζ hP, hd, Equiv.pmat_one, one_mul, one_smul, sub_self]
  rwa [smul_eq_zero, sub_eq_zero, powVal_eq_one hζ, or_iff_right hne] at hzero

lemma spectralProjector_mul (j k : J → ZMod N) :
    spectralProjector ζ P j * spectralProjector ζ P k = if j = k then spectralProjector ζ P j else 0 := by
  have key (d : J → ZMod N) :
      -(j ⬝ᵥ d) + k ⬝ᵥ d = (k - j) ⬝ᵥ d := by
    rw [sub_dotProduct, sub_eq_neg_add]
  conv_lhs => lhs; rw [spectralProjector]
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [Matrix.smul_mul, pmat_mul_spectralProjector hζ hP, smul_smul, ← powVal_add hζ, key]
  simp only [← Finset.sum_smul, sum_powVal_dot hζ, sub_eq_zero, eq_comm (a := k)]
  split_ifs
  · subst k
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  · rw [zero_smul, smul_zero]

end

/-! ## RegisterFamily -/

variable {A : Type*} [CommSemiring A] [Algebra ℂ A]

section

variable (hζ : IsPrimitiveRoot ζ N) {P : (J → ZMod N) → Perm m}
  (hP : ∀ d e, P (d + e) = P d * P e)
include hζ hP

variable [Fintype m]

lemma characterMatrix_one : characterMatrix ζ P (1 : J → A) = 1 := by
  simp only [characterMatrix, Pi.one_apply, one_pow, Finset.prod_const_one, one_smul,
    ← RingHom.mapMatrix_apply, ← map_sum, sum_spectralProjector hζ hP, map_one]

lemma characterMatrix_mul (v w : J → A) : characterMatrix ζ P (v * w) = characterMatrix ζ P v * characterMatrix ζ P w := by
  unfold characterMatrix
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum]
  simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, spectralProjector_mul hζ hP]
  rw [Fintype.sum_eq_single j]
  · simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib, ite_true]
  · intro k hk
    rw [ite_eq_right (Ne.symm hk), Matrix.map_zero _ (map_zero _), smul_zero]

lemma characterMatrix_phase (d : J → ZMod N) :
    characterMatrix ζ P (fun k => algebraMap ℂ A (ζ ^ (d k).val)) = (P d).pmat A := by
  calc
    _ = ∑ j, ((P d).pmat ℂ * spectralProjector ζ P j).map (algebraMap ℂ A) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pmat_mul_spectralProjector hζ hP, dotProduct_comm j, dotProduct, powVal_sum hζ]
      simp only [powVal_mul hζ, ← map_pow, ← map_prod]
      ext
      simp only [Matrix.smul_apply, map_apply, smul_eq_mul, map_mul]
    _ = _ := by
      simp_rw [← RingHom.mapMatrix_apply]
      rw [← map_sum, ← Matrix.mul_sum, sum_spectralProjector hζ hP, mul_one,
          RingHom.mapMatrix_apply, Equiv.pmat_map]

end

/-! ## Naturality -/

lemma map_spectralProjector (σ : ℂ →+* ℂ) (ζ : ℂ) (P : (J → ZMod N) → Perm m) (j) :
    (spectralProjector ζ P j).map σ = spectralProjector (σ ζ) P j := by
  ext
  simp [spectralProjector, Matrix.sum_apply, Equiv.pmat_apply, apply_ite σ]

lemma map_characterMatrix {B : Type*} [CommSemiring B] [Algebra ℂ B] (σ : A →ₐ[ℂ] B)
    (ζ : ℂ) (P : (J → ZMod N) → Perm m) (v : J → A) :
    (characterMatrix ζ P v).map σ = characterMatrix ζ P (σ ∘ v) := by
  ext
  simp [characterMatrix, Matrix.sum_apply]

/-! ## Covariance -/

variable [Fintype m]
variable (hζ : IsPrimitiveRoot ζ N) {P : (J → ZMod N) → Perm m}
  (χ : (ZMod N)ˣ) (e : Perm J) (g : Perm m)
  (hg : ∀ d, g * P d = P ((χ⁻¹).val • (d ∘ e)) * g)
include hζ hg

lemma spectralProjector_relabel (j : J → ZMod N) :
    g.pmat ℂ * spectralProjector ζ P j = spectralProjector (ζ ^ χ.val.val) P (j ∘ e) * g.pmat ℂ := by
  unfold spectralProjector
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  let ρ := Equiv.arrowCongr e.symm (Units.mulLeft χ⁻¹)
  refine Fintype.sum_equiv ρ _ _ fun d => ?_
  rw [show ρ d = (χ⁻¹).val • (d ∘ e) from rfl,
      ← powVal_mul hζ, dotProduct_smul, comp_equiv_dotProduct_comp_equiv, smul_eq_mul,
      mul_neg, Units.mul_inv_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
      ← Equiv.pmat_mul_perm, ← Equiv.pmat_mul_perm, hg]

lemma characterMatrix_relabel (v : J → A) :
    g.pmat A * characterMatrix ζ P v = characterMatrix (ζ ^ χ.val.val) P (v ∘ e) * g.pmat A := by
  unfold characterMatrix
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Equiv.pmat_map g (algebraMap ℂ A)]
  let ρ := Equiv.arrowCongr e.symm (Equiv.refl (ZMod N))
  refine Fintype.sum_equiv ρ _ _ fun j => ?_
  have hmon : ∏ k, ((v ∘ e) k) ^ ((j ∘ e) k).val = ∏ k, (v k) ^ (j k).val :=
    Fintype.prod_equiv e _ _ fun _ => rfl
  rw [show ρ j = j ∘ e from rfl, hmon, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, spectralProjector_relabel hζ χ e g hg]

end OAI.Analysis.Fourier
