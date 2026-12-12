module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Hermite

/-!
# Integral Hermite transport matrix

This is the node-change matrix for §7 (`transport:hermite`) with a
per-node change of input basis, to keep it integral.

Taylor sampling determines a polynomial of degree less than the total number
of sample slots, over any field, provided the nodes are distinct. For each
input slot we exhibit an integral polynomial of such degree: its samples vanish
at every other input node, and the samples for its own node give an invertible
triangular block. Our matrix consists of the samples of these polynomials at
the *output* nodes; in other words this implements the node change of the manuscript
after independent mixing at each input node.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

/-- A node number and Taylor order. -/
abbrev Slot (m ν : ℕ) := Fin m × Fin ν

variable {R : Type*} [CommRing R] {m ν : ℕ}

/-- Nodes `x + j`; `x` is the shift. Sample at these nodes through order `ν - 1`. -/
def sample (x : R) : R[X] →ₗ[R] (Slot m ν → R) :=
  LinearMap.pi fun j => (lcoeff R j.2.val).comp (taylor (x + j.1.val))

/-- Integral node-local basis polynomial. -/
def fundamental (R : Type*) [CommRing R] (j : Slot m ν) : R[X] :=
  (X - C (j.1.val : R)) ^ j.2.val *
    ∏ k ∈ Finset.univ.erase j.1, (X - C (k.val : R)) ^ ν

/-- The Hermite transport matrix from nodes starting at 0 to nodes starting at `x`. -/
def matrix (x : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => sample x (fundamental R j) i

lemma sample_apply (x : R) (f : R[X]) (j : Slot m ν) :
    sample x f j = (taylor (x + j.1.val) f).coeff j.2.val := rfl

variable {K : Type*} [Field K]

lemma zero_of_sample_zero
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (x : K) (f : K[X]) (hd : f.degree < (↑(m * ν) : WithBot ℕ))
    (hf : sample (m := m) (ν := ν) x f = 0) :
    f = 0 := by
  by_contra hn
  rw [degree_eq_natDegree hn, Nat.cast_lt] at hd
  have hinj' : Function.Injective (fun j : Fin m => x + (j.val : K)) :=
    fun _ _ e => hinj (add_left_cancel e)
  have ha := OAI.NumberTheory.Transcendence.Hermite.sum_multiplicity_le f hinj'
  refine (ha.trans_lt hd).not_ge ?_
  calc
    m * ν = ∑ _j : Fin m, ν := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      by_contra! hc
      have hz := congrFun hf (j, ⟨_, hc⟩)
      exact hn ((taylor_eq_zero _ _).mp (trailingCoeff_eq_zero.mp hz))

lemma matrix_map {S : Type*} [CommRing S] (x : R) (φ : R →+* S) :
    (matrix (m := m) (ν := ν) x).map φ = matrix (φ x) := by
  ext i j
  simp only [matrix, Matrix.map_apply, Matrix.of_apply, sample_apply, ← coeff_map,
    map_taylor, fundamental, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_prod, map_X, _root_.map_add, map_natCast φ, map_C]

lemma slot_bound (j : Slot m ν) : j.2.val + (m - 1) * ν < m * ν := by
  have hm : 0 < m := j.1.pos
  calc
    _ < ν + (m - 1) * ν := Nat.add_lt_add_right j.2.isLt _
    _ = _ := by rw [← one_add_mul, show 1 + (m - 1) = m by omega]

lemma fundamental_degree (j : Slot m ν) :
    (fundamental R j).degree < ↑(m * ν) := by
  have hx (i h : ℕ) : ((X - C (i : R)) ^ h).natDegree ≤ h :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left h (natDegree_X_sub_C_le (i : R)))
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  refine lt_of_le_of_lt ?_ (slot_bound j)
  exact natDegree_mul_le.trans (Nat.add_le_add (hx ..)
    ((natDegree_prod_le ..).trans <| (Finset.sum_le_sum fun i _ => hx i.val ν).trans (by simp)))

lemma fundamental_off (i j : Slot m ν) (h : i.1 ≠ j.1) :
    sample (0 : R) (fundamental R j) i = 0 := by
  have hi : i.1 ∈ Finset.univ.erase j.1 := by simpa using h
  obtain ⟨g, hg⟩ : (X - C (i.1.val : R)) ^ ν ∣ fundamental R j :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  rw [sample_apply, zero_add, hg, taylor_mul, taylor_pow, map_sub, taylor_X,
    taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_right i.2.isLt.not_ge]

/-- Linear independence via dual functionals separating pivots of any given weight
while killing vectors of strictly higher weight. -/
lemma independent_triangle {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module K M]
    {v : ι → M} (w : ι → ℕ) (d : ι → M →ₗ[K] K)
    (diag : ∀ i, d i (v i) ≠ 0) (off : ∀ i j, i ≠ j → w i ≤ w j → d i (v j) = 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  induction i using (measure w).wf.induction with
  | h i ih =>
    have hi := congrArg (d i) h
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_] at hi
    · exact (mul_eq_zero.mp hi).resolve_right (diag i)
    · intro j _ hj
      rcases lt_or_ge (w j) (w i) with hj' | hj'
      · rw [ih j hj', zero_mul]
      · rw [off i j (Ne.symm hj) hj', mul_zero]

/-- Taylor sampling restricted by degree. -/
def sampleLT (x : R) : degreeLT R (m * ν) →ₗ[R] (Slot m ν → R) :=
  (sample x).comp (degreeLT R (m * ν)).subtype

lemma ker_sampleLT (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (sampleLT (ν := ν) (m := m) x).ker = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun f h =>
    Subtype.ext (zero_of_sample_zero hinj x _ (mem_degreeLT.mp f.2) h)

lemma det_ne_zero (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (matrix (m := m) (ν := ν) x).det ≠ 0 := by
  let v : Slot m ν → degreeLT K (m * ν) :=
    fun j => ⟨fundamental K j, mem_degreeLT.mpr (fundamental_degree j)⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  change LinearIndependent K (sampleLT x ∘ v)
  refine LinearIndependent.map' ?_ _ (ker_sampleLT hinj x)
  refine independent_triangle (fun j => j.2.val)
    (fun j => (LinearMap.proj j).comp (sampleLT 0)) ?_ ?_
  · intro j
    change sample (0 : K) (fundamental K j) j ≠ 0
    rw [sample_apply, zero_add, fundamental, taylor_mul, taylor_pow, map_sub, taylor_X,
      taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      taylor_coeff_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hi).1.symm))
  · intro i j h hj
    change sample (0 : K) (fundamental K j) i = 0
    by_cases hi : i.1 = j.1
    · rw [sample_apply, zero_add, hi, fundamental, taylor_mul, taylor_pow, map_sub,
        taylor_X, taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_right]
      exact fun h' => h (Prod.ext hi (Fin.ext (le_antisymm hj h')))
    exact fundamental_off _ _ hi

lemma det_ne_zero_int (t : ℤ) : (matrix (m := m) (ν := ν) t).det ≠ 0 := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  intro h
  apply det_ne_zero (m := m) (ν := ν)
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) (φ t)
  rw [← matrix_map]
  change (φ.mapMatrix _).det = 0
  rw [← φ.map_det, h, map_zero]

end OAI.NumberTheory.ABC.Transport.Hermite
