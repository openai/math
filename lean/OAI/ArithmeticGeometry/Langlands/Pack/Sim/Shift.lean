module

public import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Mirror
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Preserving a transcendental value

At some horizon, the value remains transcendental over the low
field. The trick is to shift to a new horizon if a low equation
occurs, using the size of its vpolyuation.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim
open Filter Real Finset

variable {K F : Type} [NormedField K] [Field F] {s : Horizon}

private def atMag (y : ℕ → K) (tiny : s.Tiny y) (ne : ∀ᶠ n in fog, y n ≠ 0) :
    {t : Horizon // ∀ᶠ n in fog, s.H n ≤ t.H n ∧ ‖y n‖ = exp (-t.H n)} := by
  let h n := -log ‖y n‖
  have rate : ∀ᶠ n in fog, s.H n ≤ h n ∧ ‖y n‖ = exp (-h n) := by
    filter_upwards [tiny (-1),ne] with n small nn
    have pos := norm_pos_iff.mpr nn
    have e : ‖y n‖ = exp (-h n) := by simp [h,exp_log pos]
    rw [e,neg_one_mul,exp_le_exp,neg_le_neg_iff] at small
    exact ⟨small,e⟩
  exact ⟨⟨h,tendsto_atTop_mono' _ (rate.mono fun _ p ↦ p.1) s.big⟩,rate⟩

private theorem cliff (M : Mirror s K F) (y : ℕ → K)
    (size : ∀ᶠ n in fog, ‖y n‖ = exp (-s.H n)) {v : F} (h : M.Lifts y v) :
    v⁻¹ ∉ M.slowRing := by
  have vn : v ≠ 0 := by
    intro e
    obtain ⟨_,lt,eq⟩ := (((h.zero.mp e).lt (-1)).and size).exists
    rw [eq,neg_one_mul] at lt
    exact lt_irrefl _ lt
  rintro ⟨x,slow,hx⟩
  have tiny := ((h.mul hx).eq M.one_lifts).mp (mul_inv_cancel₀ vn)
  obtain ⟨n,mag,err,rate,big⟩ := (size.and ((tiny (-(1/2))).and
    ((slow (1/2) (by norm_num)).and (s.big.eventually (eventually_ge_atTop 4))))).exists
  let a := (1/2)*s.H n
  have low : ‖y n * x n‖ ≤ exp (-a) := by
    rw [norm_mul,mag]
    apply (mul_le_mul_of_nonneg_left rate (exp_pos _).le).trans_eq
    rw [← exp_add]
    congr 1; unfold a; ring
  rw [neg_mul] at err
  have gap : exp (-a) < 1/2 := by
    rw [exp_neg, ← one_div, one_div_lt_one_div (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp a, show 2 ≤ a by unfold a; linarith]
  have one := norm_sub_le (y n * x n) (y n * x n - 1)
  rw [sub_sub_cancel,norm_one] at one
  change _ ≤ exp (-a) at err
  linarith

private def vpoly (x : K) {d : ℕ} (z : Fin d → ℕ → ℤ) (n : ℕ) : K :=
  ∑ j, (z j n : K) * x ^ j.val

open Polynomial in
private theorem vpoly_ne [CharZero K] {x : K} (hx : Transcendental ℚ x)
    {d : ℕ} (z : Fin d → ℕ → ℤ) (n : ℕ) (i) (ne : z i n ≠ 0) :
    vpoly x z n ≠ 0 := by
  intro h
  let p : ℚ[X] := ∑ j, C (z j n : ℚ) * X ^ j.val
  have e : aeval x p = 0 := by simpa [p,vpoly] using h
  have ci : p.coeff i.val = z i n := by
    unfold p
    rw [finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro j _ hj
      rw [coeff_C_mul_X_pow]
      split
      · exact (hj (Fin.ext (by omega))).elim
      · rfl
  have t := transcendental_iff.mp hx p e
  rw [t,coeff_zero] at ci
  exact ne (by exact_mod_cast ci.symm)

private theorem vpoly_lifts (M : Mirror s K F) (x : K) {d : ℕ}
    (z : Fin d → ℕ → ℤ) (p : Fin d → M.low)
    (hp : ∀ i, M.Pen (z i) (p i)) :
    M.Lifts (vpoly x z) (∑ i, p i • (M.incl x) ^ i.val) := by
  simp_rw [← map_pow]
  exact Mirror.Lifts.sum (fun i ↦ (hp i).lifts.mul (M.const_lifts _)) univ

private theorem relation [CharZero K] (M : Mirror s K F)
    {x : K} (hx : Transcendental ℚ x) (alg : IsAlgebraic M.low (M.incl x)) :
    ∃ (d : ℕ) (z : Fin d → ℕ → ℤ), (∀ i, s.Slow (z i)) ∧
      s.Tiny (vpoly x z) ∧ ∀ᶠ n in fog, vpoly x z n ≠ 0 := by
  obtain ⟨p,ne,e⟩ := alg
  let d := p.natDegree + 1
  obtain ⟨r,rn,-,clear⟩ := M.common (fun i : Fin d ↦ p.coeff i.val)
  let q (i : Fin d) := r * p.coeff i.val
  have has (i) : ∃ z, M.Pen z (q i) := clear i
  choose z hz using has
  refine ⟨_,z,fun i ↦ (hz i).slow,(vpoly_lifts M x z q hz).zero.mp ?_,?_⟩
  · unfold q
    simp_rw [mul_smul]
    rw [← smul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ p.coeff j • _ ^ j),
      ← Polynomial.aeval_eq_sum_range, e, smul_zero]
  · let i : Fin d := ⟨p.natDegree,Nat.lt_succ_self _⟩
    have qi : q i ≠ 0 := mul_ne_zero rn (Polynomial.leadingCoeff_ne_zero.mpr ne)
    filter_upwards [(hz i).nonzero (fun g ↦ qi (Subtype.ext g))] with n nz
    exact vpoly_ne hx z n i nz

private theorem inside [Ground K] (M : Mirror s K F)
    (x : K) (alg : IsAlgebraic M.low (M.incl x))
    {d : ℕ} (p : Fin d → M.low) :
    (∑ i, p i • (M.incl x) ^ i.val)⁻¹ ∈ M.slowRing := by
  let S : Subalgebra M.low F :=
    { M.slowRing with algebraMap_mem' := fun a ↦ M.low_slowRing a }
  let v := ∑ i, p i • (M.incl x) ^ i.val
  have hv : v ∈ S := S.sum_mem (fun i _ ↦
    S.smul_mem (S.pow_mem (M.incl_slowRing x) _) (p i))
  have vi : IsIntegral M.low v := by
    apply IsIntegral.sum
    intro i _
    rw [Algebra.smul_def]
    exact (isIntegral_algebraMap).mul (alg.isIntegral.pow _)
  have le : Algebra.adjoin M.low ({v} : Set F) ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hv)
  exact le vi.inv_mem_adjoin

public theorem preserve_transcendental [Ground K] [CharZero K]
    (x : K) (hx : Transcendental ℚ x) :
    ∃ (s : Horizon) (F : Type) (_ : Field F) (M : Mirror s K F),
      Transcendental M.low (M.incl x) := by
  obtain ⟨E,_,⟨A⟩⟩ := Mirror.exists_field Horizon.standard K
  by_cases alg : IsAlgebraic A.low (A.incl x)
  swap; · exact ⟨_,_,_,A,alg⟩
  obtain ⟨d,z,slow,tiny,ne⟩ := relation A hx alg
  obtain ⟨s,size⟩ := atMag _ tiny ne
  obtain ⟨F,_,⟨M⟩⟩ := Mirror.exists_field s K
  refine ⟨_,_,_,M,fun e ↦ ?_⟩
  have slow' (i) : s.Slow (z i) := by
    intro a ha
    filter_upwards [size,slow i a ha] with n hn zn
    exact zn.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn.1 ha.le))
  choose p hp using fun i ↦ M.realize (slow' i)
  exact cliff M _ (size.mono fun _ h ↦ h.2)
    (vpoly_lifts M x z p hp) (inside M x e p)

end OAI.ArithmeticGeometry.Langlands.Pack.Sim
