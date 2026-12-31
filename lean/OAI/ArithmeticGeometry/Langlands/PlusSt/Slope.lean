module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.RawFrame
public import OAI.ArithmeticGeometry.Langlands.FF.Scalar
import OAI.NumberTheory.Langlands.TensorBase

/-!
# Frobenius valuation bound

On positive periods Frobenius powers are bounded (even contractive for
each polynomial coefficient and Gauss norm). This excludes eigenvalues
of negative valuation, also after coefficient extension.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands

open FF Filter Topology Polynomial TensorBase
open scoped TensorProduct

variable [Theory] {p : ℕ} [Fact p.Prime]

private theorem phi_coeff (f : Poly p) (n : ℕ) :
    (phi p f).coeff n = (p : ℚ_[p]) ^ n • B.frob p _ (f.coeff n) := by
  induction f using Polynomial.induction_on generalizing n with
  | C a =>
    rw [phi, aevalTower_C]
    change (C (B.frob p _ a)).coeff n = _
    cases n <;> simp [coeff_C]
  | add _ _ h k => rw [map_add, coeff_add, h, k, coeff_add, map_add, smul_add]
  | monomial _ _ h =>
    have e : phi p X = (p : ℚ_[p]) • X := by
      rw [phi, aevalTower_X, Algebra.smul_def, map_natCast]
    rw [pow_succ, ← mul_assoc, map_mul, e, mul_smul_comm, coeff_smul]
    cases n with
    | zero => simp
    | succ n => rw [coeff_mul_X, coeff_mul_X, h, smul_smul, pow_succ']

private theorem gauss_phi_iterate (f : Poly p) (n m : ℕ) :
    B.gauss 1 (((phi p)^[m] f).coeff n) ≤ B.gauss 1 (f.coeff n) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', phi_coeff, B.gauss_smul, norm_pow, Padic.norm_p]
    refine le_trans (mul_le_of_le_one_left (B.gauss_nonneg ..)
      (pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (one_lt_p p)).le)) (le_trans ?_ ih)
    simpa only [pow_one] using B.gauss_frob_pow_le one_pos 1 _

local notation "E" => QpBar p
local notation "k" => ℚ_[p]
local notation "Φ" => phiL p (QpBar p)

open IntermediateField in
omit [Theory] in
private theorem shrinks (L : Module.Dual k E) {a : E} (ha : ‖a‖ < 1) (b : E) :
    Tendsto (fun n : ℕ => L (a ^ n * b)) atTop (𝓝 0) := by
  let A := k⟮a⟯
  let f : A →ₗ[k] k := L.comp ((LinearMap.mulRight k b).comp A.val.toLinearMap)
  have : FiniteDimensional k A :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  let x : A := ⟨a, mem_adjoin_simple_self k a⟩
  have h := (f.continuous_of_finiteDimensional.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := x) ha)
  rw [map_zero] at h
  simpa [f, x, Function.comp_def] using h

private theorem decay (L : Module.Dual k E) {a : E} (ha : ‖a‖ < 1)
    (x : E ⊗[k] Poly p) (n : ℕ) (s : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      B.gauss 1 ((TensorBase.coeff L (a ^ m • Φ^[s m] x)).coeff n) < ε := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    filter_upwards [hx, hy] with m hm hm'
    rw [iterate_map_add, smul_add, map_add, coeff_add]
    exact (B.gauss_add ..).trans_lt (max_lt hm hm')
  | tmul b f =>
    have h := (shrinks L ha b).norm.mul_const (B.gauss 1 (f.coeff n))
    rw [norm_zero, zero_mul] at h
    filter_upwards [h.eventually (gt_mem_nhds hε)] with m hm
    have e (m) : Φ^[m] (b ⊗ₜ f) = b ⊗ₜ (phi p)^[m] f := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
    rw [e, TensorProduct.smul_tmul', smul_eq_mul, coeff_tmul, coeff_smul, B.gauss_smul]
    exact (mul_le_mul_of_nonneg_left (gauss_phi_iterate ..) (norm_nonneg _)).trans_lt hm

private theorem iterate_smul (s : ℕ) (a : E) (x : E ⊗[k] Poly p) :
    Φ^[s] (a • x) = a • Φ^[s] x := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

public theorem norm_le_one_of_eigen {x : E ⊗[k] Poly p} (hx : x ≠ 0)
    {z : E} {s : ℕ} (hz : Φ^[s] x = z • x) : ‖z‖ ≤ 1 := by
  by_contra! h
  have h0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
  apply hx
  refine coeff_ext fun L => ?_
  rw [map_zero]
  ext n
  rw [coeff_zero]
  by_contra hn
  obtain ⟨m, hm⟩ := (decay L (a := z⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)
    x n (fun i => s*i) (B.gauss_pos 1 hn)).exists
  have e : Φ^[s*m] x = z ^ m • x := by
    clear hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih,
        iterate_smul, hz, smul_smul, pow_succ]
  rw [e, inv_pow, inv_smul_smul₀ (pow_ne_zero _ h0)] at hm
  exact lt_irrefl _ hm

omit [Theory] in
private theorem nonzero {α ι K A : Type} [Fintype ι] [DecidableEq ι]
    [Field K] [CommRing A] [Algebra K A]
    {v : Matrix α ι K} (hv : v ≠ 0) {P Q : Matrix ι ι A}
    {t : A} (ht : t ≠ 0) (e : P * Q = t • (1 : Matrix ι ι _)) :
    v.map (algebraMap K A) * P ≠ 0 := by
  intro e0
  have e1 := congrArg (· * Q) e0
  rw [Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.mul_one, Matrix.zero_mul] at e1
  apply hv
  ext a b
  have u := Matrix.ext_iff.mpr e1 a b
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm,
    ← Algebra.smul_def, Matrix.zero_apply] at u
  exact (smul_eq_zero.mp u).resolve_right ht

namespace RawFrame

variable {H ι α : Type} [Fintype ι] [DecidableEq ι] {w : ℕ} {i : H → Gp p}
  {ρ : H → Matrix ι ι (QpBar p)} {F N : Matrix ι ι (QpBar p)}
  (r : RawFrame w F N i ρ)

local notation "ιP" => algebraMap E (E ⊗[k] Poly p)

private theorem iterate_v (v : Matrix α ι E) (s : ℕ) :
    (v.map ιP * r.P).map Φ^[s] = (v * F ^ s).map ιP * r.P := by
  induction s with
  | zero =>
    rw [pow_zero, Matrix.mul_one]
    rfl
  | succ s ih =>
    rw [Function.iterate_succ', ← Matrix.map_map, ih, Matrix.map_mul, r.phi_P]
    have c (u : Matrix α ι E) : (u.map ιP).map Φ = u.map ιP :=
      Matrix.ext fun _ _ => (Φ).commutes _
    rw [c, ← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_assoc, pow_succ]

variable [Theta] [TLaws]

private theorem t_pow (n : ℕ) : tL p E ^ n ≠ 0 := by
  rw [tL, Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow]
  intro e
  obtain ⟨L, h⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero (α := E))
  have e := congrArg (TensorBase.coeff L) e
  rw [coeff_tmul, h, one_smul, map_zero] at e
  exact C_ne_zero.mpr ((t_regular (p := p) (A := Cp p) .allPlus).pow n).ne_zero e

include r in
public theorem bound {v : Matrix α ι E} (hv : v ≠ 0) {s : ℕ} {z : E}
    (e : v * F ^ s = z • v) : ‖z‖ ≤ 1 := by
  by_contra h
  have ev := r.iterate_v v s
  have ev' : (z • v).map ιP = z • v.map ιP :=
    Matrix.ext fun a b => by
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
        map_mul, ← Algebra.smul_def]; rfl
  rw [e, ev', Matrix.smul_mul] at ev
  have e0 : v.map ιP * r.P = 0 := by
    ext a b
    by_contra ne
    exact h (norm_le_one_of_eigen ne (Matrix.ext_iff.mpr ev a b))
  exact nonzero hv (t_pow _) r.PQ e0

end RawFrame
end OAI.ArithmeticGeometry.Langlands.PlusSt
