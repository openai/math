module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EmbeddingBasic
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.Polynomial.Lifts

public import Mathlib.RingTheory.Idempotents
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Mask

/-! # Channel weights and arithmetic units

Also rational representation channels: weights by rationality of traces;
and integrality from Newton identities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Joint.Channels

/-! ## Channel splitting and log-moduli -/

open scoped TensorProduct

variable (K : Type*) [Field K] [NumberField K]

abbrev E := K →ₐ[ℚ] ℂ
abbrev Split := (E K → ℂ) × ℂ

def equiv : ℂ ⊗[ℚ] (K × ℚ) ≃ₐ[ℂ] Split K :=
  (Algebra.TensorProduct.prodRight ..).trans <| AlgEquiv.prodCongr
    (Common.embeddingEquiv ..) (Algebra.TensorProduct.rid ..)

private lemma equiv_tmul (z : ℂ) (x : K × ℚ) :
    equiv K (z ⊗ₜ x) = (fun i => z * i x.1, z * x.2) := by
  simp [equiv, Algebra.TensorProduct.prodRight_tmul, AlgEquiv.prodCongr_apply]
  exact ⟨by ext; simp, by rw [Rat.smul_def, mul_comm]⟩

variable {K} {B : Type*} [Ring B] [Algebra ℚ B] [Algebra ℂ B]
  (ρ : K × ℚ →ₐ[ℚ] B)

/-- Scalar extension to complex channels plus a residual idempotent. -/
def split : Split K →ₐ[ℂ] B :=
  (AlgHom.liftEquiv ℚ ℂ _ B ρ).comp (equiv K).symm.toAlgHom

private lemma split_equiv (z : ℂ) (x : K × ℚ) :
    split ρ (equiv K (z ⊗ₜ x)) = z • ρ x := by
  unfold split
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  rfl

lemma split_rat (x : K) (q : ℚ) :
    split ρ (fun i => i x, q) = ρ (x, q) := by
  simpa [equiv_tmul] using split_equiv ρ 1 (x, q)

lemma split_induction (P : Split K → Prop) (zero : P 0)
    (gen : ∀ (x : K) (q : ℚ) (z : ℂ), P (z • (fun i : E K => i x, (q : ℂ))))
    (add : ∀ x y, P x → P y → P (x+y)) (x : Split K) : P x := by
  obtain ⟨x, rfl⟩ := (equiv K).surjective x
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset x
  rw [map_sum]
  refine Finset.sum_induction _ P add zero ?_
  rintro ⟨_, _⟩ _
  rw [equiv_tmul]
  exact gen _ _ _

open scoped Classical in
def projector (i : E K) : Split K := (Pi.single i 1, 0)

lemma proj_idem (i : E K) : IsIdempotentElem (projector i) := by
  classical
  simp [IsIdempotentElem, projector, ← Pi.single_mul]

section
variable {A : Type*} [Ring A] [Algebra ℚ A] [Algebra ℂ A] (f : K × ℚ →ₐ[ℚ] A)
open scoped Classical

abbrev ringlet (i : E K) := split f (projector i)

lemma ringlets : OrthogonalIdempotents (ringlet f) := by
  have h : OrthogonalIdempotents (projector (K := K)) := by
    refine ⟨proj_idem, ?_⟩
    intro i j h
    exact Prod.ext ((CompleteOrthogonalIdempotents.single _).ortho h) (mul_zero _)
  exact h.map (split f).toRingHom

lemma ringlet_resolve (x : K) : f (x,0) = ∑ i : E K, i x • ringlet f i := by
  rw [← split_rat]
  simp_rw [ringlet, ← map_smul, ← map_sum]
  congr 1
  apply Prod.ext
  · ext j : 1; simp [projector, Prod.fst_sum, Pi.single_apply]
  · simp [projector, Prod.snd_sum]

lemma ringlet_central (a : A) (h : ∀ x, Commute (f x) a) (x) :
    Commute (split f x) a := by
  induction x using split_induction with
  | zero => rw [map_zero]; exact .zero_left _
  | gen => rw [map_smul, split_rat]; exact (h _).smul_left _
  | add _ _ i j => rw [map_add]; exact i.add_left j

end

/-- A log-modulus `d` and a rank `r`, with the dilation formula. -/
structure Log (d r : B → ℝ) : Prop where
  mul : ∀ a b, IsUnit a → IsUnit b → d (a * b) = d a + d b
  dil : ∀ e, IsIdempotentElem e → ∀ z : ℂ, z ≠ 0 →
    d (1 + (z - 1) • e) = r e * Real.log ‖z‖

variable {d r : B → ℝ} (h : Log d r)
include h

omit [Algebra ℚ B] in
lemma Log.two (e : B) (he : IsIdempotentElem e) :
    d (1 + e) = r e * Real.log 2 := by
  simpa [show (2:ℂ) - 1 = 1 by norm_num] using h.dil e he 2 (by norm_num)

lemma Log.formula (x : K) (hx : x ≠ 0) :
    d (ρ (x, 1)) = ∑ i : E K, r (split ρ (projector i)) * Real.log ‖i x‖ := by
  classical
  let y (i : E K) : Split K := (Pi.mulSingle i (i x), 1)
  have hy i : IsUnit (y i) :=
    Prod.isUnit_iff.mpr ⟨(isUnit_iff_ne_zero.mpr ((map_ne_zero_iff i i.injective).mpr hx)).map
      (MonoidHom.mulSingle (fun _ => ℂ) i), isUnit_one⟩
  have hd i : y i = 1 + (i x - 1) • projector i := by
    apply Prod.ext
    · ext j : 1
      obtain rfl | ne := eq_or_ne j i
      · simp [y, projector]
      · simp [y, projector, ne]
    · simp [y, projector]
  have he : (fun i : E K => i x, ((1:ℚ):ℂ)) = ∏ i, y i := by
    apply Prod.ext
    · rw [Prod.fst_prod]
      ext i : 1
      rw [Finset.prod_apply]
      simp [y]
    · simp [y, Prod.snd_prod]
  rw [← split_rat, he]
  generalize (Finset.univ : Finset (E K)) = s
  induction s using Finset.induction with
  | empty =>
    have : d 1 = 0 := by simpa using h.mul 1 1 isUnit_one isUnit_one
    simp [this]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, map_mul,
      h.mul _ _ ((hy _).map _) ((IsUnit.prod_iff.mpr (fun j _ => hy j)).map _), ih,
      hd, map_add, map_one, map_smul,
      h.dil _ ((proj_idem i).map _) _ ((map_ne_zero_iff i i.injective).mpr hx)]

lemma Log.weight (sym : ∀ i j, r (split ρ (projector i)) = r (split ρ (projector j)))
    (i : E K) :
    r (split ρ (projector i)) = r (ρ (1, 0)) / Module.finrank ℚ K := by
  have H := h.formula ρ 2 (by norm_num)
  rw [show ((2, 1):K × ℚ) = 1 + (1, 0) from Prod.ext (one_add_one_eq_two).symm (add_zero _).symm,
    map_add, map_one, h.two _ ((show IsIdempotentElem ((1, 0):K × ℚ) by
      simp [IsIdempotentElem]).map ρ)] at H
  have H' : r (ρ (1, 0)) = r (split ρ (projector i)) * Module.finrank ℚ K := by
    apply mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    rw [H, mul_comm _ (Module.finrank ℚ K : ℝ), mul_assoc, ← AlgHom.card ℚ K ℂ,
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sym j i, map_ofNat]; simp
  rw [H', mul_div_cancel_right₀ _ (by exact_mod_cast Module.finrank_pos.ne')]

omit h

/-! ## Unit rigidity -/

open scoped ComplexConjugate
open NumberField

def conjug (i : E K) : E K :=
  (starRingEnd ℂ).toRatAlgHom.comp i

lemma conjug_apply (i : E K) (x : K) : conjug i x = conj (i x) := rfl

lemma dirichlet (w : E K → ℝ) (sym : ∀ i, w (conjug i) = w i)
    (unit : ∀ u : (𝓞 K)ˣ, 0 ≤ ∑ i : E K, w i * Real.log ‖i (u : K)‖)
    (i j : E K) : w i = w j := by
  -- Put all the positive log at a minimum-weight place.
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ w ⟨i, Finset.mem_univ _⟩
  let v (a : E K) := InfinitePlace.mk a.toRingHom
  obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit K (v k)
  have hneg a (ha : w a ≠ w k) : Real.log ‖a (u : K)‖ < 0 := by
    refine hu (v a) (fun e => ha ?_)
    rcases InfinitePlace.mk_eq_iff.mp e with e|e
    · rw [show a = k from AlgHom.ext (RingHom.congr_fun e)]
    · rw [← show conjug a = k from AlgHom.ext (RingHom.congr_fun e), sym]
  have zero : ∑ a : E K, Real.log ‖a (u : K)‖ = 0 := by
    rw [← Real.log_prod, ← norm_prod, ← Algebra.norm_eq_prod_embeddings,
      eq_ratCast, Complex.norm_ratCast, ← Rat.cast_abs, Units.norm]; simp
    exact fun _ _ => by simp
  suffices ∀ a, w a = w k by rw [this i, this j]
  intro b
  by_contra hb
  apply (unit u).not_gt
  calc
    _ < ∑ a : E K, w k * Real.log ‖a (u : K)‖ := by
      apply Finset.sum_lt_sum
      · intro a ha
        obtain e|e := eq_or_ne (w a) (w k)
        · rw [e]
        exact mul_le_mul_of_nonpos_right (hk a ha) (hneg _ e).le
      exact ⟨b, Finset.mem_univ _, mul_lt_mul_of_neg_right
        ((hk b (Finset.mem_univ _)).lt_of_ne (Ne.symm hb)) (hneg b hb)⟩
    _ = 0 := by rw [← Finset.mul_sum, zero, mul_zero]

/-! ## Trace rigidity -/

lemma rational (t : Split K →ₗ[ℂ] ℂ)
    (rat : ∀ x, t (fun i => i x, 0) ∈ (⊥ : Subalgebra ℚ ℂ))
    (i j : E K) (n : ℕ) (hn : t (projector i) = n) :
    t (projector j) = n := by
  classical
  let u := ((AlgHom.pi fun i : E K => i).toLinearMap.prod
    (0 : K →ₗ[ℚ] ℂ))
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  obtain ⟨a, ha⟩ := ((Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)).surjective
    (p.comp ((t.restrictScalars ℚ).comp u))
  have htrace (x : K) : t (fun i => i x, 0) = ∑ i : E K, i a * i x := by
    have h : Algebra.trace ℚ K (a * x) = p (t (fun i => i x, 0)) :=
      DFunLike.congr_fun ha x
    obtain ⟨q, hq⟩ := rat x
    change algebraMap ℚ ℂ q = _ at hq
    simp_rw [← map_mul]
    rw [← trace_eq_sum_embeddings, h, ← hq,
      show p ((algebraMap ℚ ℂ) q) = q from DFunLike.congr_fun hp q]
  have hc (x : Split K) : t (x.1, 0) = ∑ i : E K, i a * x.1 i := by
    induction x using split_induction with
    | zero => simp; exact map_zero t
    | add x y hx hy =>
      rw [show ((x+y).1, 0) = (x.1, (0:ℂ)) + (y.1, 0) by simp, map_add, hx, hy]
      simp [mul_add, Finset.sum_add_distrib]
    | gen x q z =>
      change t (z • (fun i => i x), 0) = ∑ i : E K, i a * (z * i x)
      rw [← smul_zero z (M := ℂ), ← Prod.smul_mk, map_smul, htrace, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
  have he (k : E K) : t (projector k) = k a := by
    simpa [projector, Pi.single_apply] using hc (projector k)
  have : a = n := i.injective (by rw [map_natCast, ← hn]; exact (he i).symm)
  rw [he, this, map_natCast]

end BSD.P5.Joint.Channels

namespace BSD.Newton
open Matrix Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R]

/-- Jacobi's formula over a polynomial ring. -/
lemma derivative_det (M : Matrix ι ι R[X]) :
    derivative M.det = (M.adjugate * M.map derivative).trace := by
  let b (i j : ι) := derivative (M j i)
  have hc (i : ι) :
      (M.adjugate * M.map derivative).diag i = (M.updateCol i (b i)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp_rw [trace, hc, det_apply']
  simp only [map_sum, derivative_mul, derivative_intCast, zero_mul, zero_add,
    derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  conv_rhs => rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), updateCol_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ (updateCol_ne (Finset.mem_erase.mp hj).1 ..).symm

/-- The Newton identities, with traces of powers; no characteristic restrictions. -/
lemma coeff_newton (A : Matrix ι ι R) (n : ℕ) :
    (n+1 : R) * A.charpolyRev.coeff (n+1) =
      -∑ i ∈ Finset.range (n+1), A.charpolyRev.coeff (n-i) * (A^(i+1)).trace := by
  let B : Matrix ι ι R[X] := C.mapMatrix A
  let M := 1 - (X : R[X]) • B
  let T (k : ℕ) := (M.adjugate * B^k).trace
  have htr (k : ℕ) : (B^k).trace = C ((A^k).trace) := by
    unfold B
    rw [← map_pow]
    simp only [trace, map_sum]
    rfl
  have hr (k : ℕ) : T k = X * T (k+1) + M.det * C ((A^k).trace) := by
    rw [← sub_eq_iff_eq_add', ← htr]
    have h := congrArg (fun W ↦ (W * B^k).trace) M.adjugate_mul
    have hm : M.adjugate * M = M.adjugate - (X : R[X]) • (M.adjugate * B) := by
      unfold M
      rw [mul_sub, mul_one, mul_smul_comm]
    rw [hm, sub_mul, smul_mul_assoc, mul_assoc, ← pow_succ', trace_sub,
      smul_mul_assoc, one_mul, trace_smul, trace_smul] at h
    exact h
  have hc (m k : ℕ) : (T k).coeff m =
      ∑ i ∈ Finset.range (m+1), M.det.coeff (m-i) * (A^(i+k)).trace := by
    induction m generalizing k with
    | zero => rw [hr, coeff_add, coeff_mul_C]; simp
    | succ m ih =>
      rw [hr, coeff_add, coeff_X_mul, coeff_mul_C, Finset.sum_range_succ', ih]
      simp only [Nat.add_sub_add_right, Nat.sub_zero, zero_add, add_right_comm _ 1 k, add_assoc]
  have hM : M.map derivative = - B := by
    ext i j : 2
    have hB : B i j = C (A i j) := rfl
    simp [M, hB, Matrix.one_apply, apply_ite, derivative_mul]
  have hd : derivative M.det = - T 1 := by
    unfold T
    rw [derivative_det, hM, mul_neg, trace_neg, pow_one]
  rw [mul_comm, ← coeff_derivative]
  change (derivative M.det).coeff n = _
  rw [hd, coeff_neg, hc]
  rfl

variable [Algebra ℚ R]

lemma coeff_newton' (A : Matrix ι ι R) (n : ℕ) :
    A.charpolyRev.coeff (n+1) = (n+1 : ℚ)⁻¹ •
      -∑ i ∈ Finset.range (n+1), A.charpolyRev.coeff (n-i) * (A^(i+1)).trace := by
  have aux (x : R) : (n+1 : ℚ) • x = (n+1 : R) * x := by
    rw [Algebra.smul_def, map_add, map_one, map_natCast]
  rw [← coeff_newton, ← aux]
  rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

lemma coeff_charpolyRev_mem (A : Matrix ι ι R) (S : Subalgebra ℚ R)
    (h : ∀ n : ℕ, (A^(n+1)).trace ∈ S) (n : ℕ) :
    A.charpolyRev.coeff n ∈ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_eval_zero, eval_charpolyRev]; exact S.one_mem
    | succ n =>
      rw [coeff_newton']
      exact S.smul_mem (S.neg_mem (sum_mem fun i _ ↦ S.mul_mem (ih _ (by omega)) (h i))) _

lemma coeff_charpoly_mem (A : Matrix ι ι R) (S : Subalgebra ℚ R)
    (h : ∀ n : ℕ, (A^(n+1)).trace ∈ S) (n : ℕ) :
    A.charpoly.coeff n ∈ S := by
  simpa only [← reverse_charpoly, coeff_reverse, revAt_invol] using
    coeff_charpolyRev_mem A S h (revAt A.charpoly.natDegree n)

end BSD.Newton

namespace BSD.P5.Joint

open Matrix Polynomial
open scoped ComplexConjugate

variable {A : Type*} [Ring A] [Algebra ℚ A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure MatrixData (σ : A →ₐ[ℚ] Matrix ι ι ℂ) : Prop where
  injective : Function.Injective σ
  trace_rat (x : A) : (σ x).trace ∈ (⊥ : Subalgebra ℚ ℂ)

namespace MatrixData
variable {σ : A →ₐ[ℚ] Matrix ι ι ℂ} (h : MatrixData σ)
include h

lemma coeff_rat (x : A) (n : ℕ) :
    (σ x).charpoly.coeff n ∈ (⊥ : Subalgebra ℚ ℂ) := by
  apply Newton.coeff_charpoly_mem
  intro i
  rw [← map_pow]
  exact h.trace_rat _

lemma charpoly (x : A) : ∃ p : ℚ[X], p.Monic ∧ p.map (algebraMap ℚ ℂ) = (σ x).charpoly ∧
    aeval x p = 0 := by
  obtain ⟨p,hp⟩ : (σ x).charpoly ∈ lifts (algebraMap ℚ ℂ) :=
    (lifts_iff_coeff_lifts _).mpr fun n ↦ h.coeff_rat x n
  change p.map (algebraMap ℚ ℂ) = _ at hp
  refine ⟨p, monic_of_injective (algebraMap ℚ ℂ).injective ?_, hp, h.injective ?_⟩
  · rw [hp]; exact (σ x).charpoly_monic
  · rw [← aeval_algHom_apply, map_zero,
      aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℚ ℂ _).symm, hp,
      aeval_self_charpoly]

lemma integral (x : A) : IsIntegral ℚ x := by
  obtain ⟨p,hm,_,ha⟩ := h.charpoly x
  exact ⟨p,hm,ha⟩

end MatrixData
namespace Channels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma matrix_weight {K : Type*} [Field K] [NumberField K]
    (ρ : K × ℚ →ₐ[ℚ] Matrix ι ι ℂ)
    (rat : ∀ x, (ρ x).trace ∈ (⊥ : Subalgebra ℚ ℂ))
    (i : E K) :
    ((split ρ (projector i)).rank : ℝ) = (ρ (1, 0)).rank / (Module.finrank ℚ K : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  have hz : IsIdempotentElem (ρ (1,0)) := IsIdempotentElem.map (by simp [IsIdempotentElem]) ρ
  suffices (ρ (1,0)).trace =
      Module.finrank ℚ K * ((ringlet ρ i).rank : ℂ) by
    rw [Mask.trace_proj hz] at this
    rw [mul_comm]
    exact_mod_cast this.symm
  rw [ringlet_resolve ρ 1, Matrix.trace_sum, ← AlgHom.card ℚ K ℂ,
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_one, one_smul]
  let t := (Matrix.traceLinearMap ι ℂ ℂ).comp (split ρ).toLinearMap
  exact rational t (fun x => by
    change (split ρ _).trace ∈ _
    simpa [← split_rat] using rat (x, 0)) i j _ (Mask.trace_proj ((ringlets ρ).idem i))

end Channels
end BSD.P5.Joint

end OAI.NumberTheory.BirchSwinnertonDyer
