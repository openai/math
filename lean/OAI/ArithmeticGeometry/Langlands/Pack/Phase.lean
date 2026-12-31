module

public import OAI.ArithmeticGeometry.Langlands.Pack.Ground
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Pi.Interval

/-!
# Finite phase interpolation

Arithmetic side of simulating a phase sensor. For points `z i` in
the ground field with all short integer combinations separated,
we may find a scalar `a`, to controlled precision, such that the
phases of `a * z i` simultaneously approximate arbitrary targets.
Compare Paper 8 function-field simulations.

We average over finitely many possible `a`, with a sample ensuring
orthogonality of frequency vectors drawn from a given box. We weight
samples with the squared norm of a character sum. First moment errors
for the resulting distribution come exactly from boundary terms of
the box.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Finset
open scoped ComplexConjugate

local notation "T" => AddCircle (1 : ℝ)

def e (x : T) : ℂ := x.toCircle

lemma e_add (x y : T) : e (x+y) = e x * e y := by
  simp [e, AddCircle.toCircle_add]
lemma e_neg (x : T) : e (-x) = conj (e x) := by
  rw [e, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]; rfl
lemma e_nsmul (n : ℕ) (x : T) : e (n • x) = e x ^ n := by
  simp [e, AddCircle.toCircle_nsmul]
lemma e_zero : e 0 = 1 := by simpa using e_nsmul 0 0

open Real in
lemma loss (x : T) : ‖x‖^2 ≤ 1 - (e x).re := by
  obtain ⟨⟨y,hy₁,hy₂⟩, rfl⟩ := (AddCircle.equivIco (1:ℝ) (-(1/2))).symm.surjective x
  change ‖(y : T)‖^2 ≤ 1 - (e ↑y).re
  have hy : |y| ≤ 1/2 := abs_le.mpr ⟨hy₁, by linarith⟩
  rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2 (by simpa using hy),
    sq_abs, e, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re]
  have hc := cos_le_one_sub_mul_cos_sq (x := 2*π*y) (by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    nlinarith [pi_pos])
  rw [show 2/π^2 * (2*π*y)^2 = 8*y^2 by field_simp; ring] at hc
  linarith [sq_nonneg y]

variable {K : Type} [NormedField K]
variable {b : PhaseBase K}

lemma zeroFamily (hb : GoodPhase b) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (u : A → K),
      ∑ i, e (b (u i)) = 0 := by
  obtain ⟨n,x,hn,bx⟩ := hb.hit
  refine ⟨Fin n, inferInstance, ⟨⟨0, by omega⟩⟩, fun i ↦ i.val • x, ?_⟩
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have ne : e (b x) ≠ 1 := by
    intro h
    have h' := loss (b x)
    rw [h, Complex.one_re, sub_self, bx,
      (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2] at h'
    · exact not_lt_of_ge h' (by positivity)
    · rw [abs_of_pos (by positivity), abs_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn'

  simp only [map_nsmul, e_nsmul]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ e (b x)^i), geom_sum_eq ne,
    ← e_nsmul, bx, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_inv_cancel₀ hn₀.ne', AddCircle.coe_period, e_zero, sub_self, zero_div]

lemma quadrature (hb : GoodPhase b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (d : ι → K) (δ : ℝ), 0 < δ →
      ∀ S : Finset ι, (∀ i ∈ S, δ ≤ ‖d i‖) →
        ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (a : Ω → K),
          (∀ j, ‖a j‖ ≤ S.card * (C / δ)) ∧
          ∀ i ∈ S, ∑ j, e (b (a j * d i)) = 0 := by
  classical
  obtain ⟨A,_,_,u,hu⟩ := zeroFamily hb
  let C := 1 + ∑ k, ‖u k‖
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro ι d δ hδ S
  induction S using Finset.induction with
  | empty =>
    intro
    exact ⟨Unit, inferInstance, inferInstance, 0, by simp⟩
  | @insert i S hi ih =>
    intro h
    have hdi := h i (mem_insert_self ..)
    have hd' : d i ≠ 0 := norm_pos_iff.mp (hδ.trans_le hdi)
    obtain ⟨Ω,_,_,a,ha,hb'⟩ := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    refine ⟨Ω × A, inferInstance, inferInstance, fun x ↦ a x.1 + u x.2 / d i, ?_, ?_⟩
    · intro ⟨j,k⟩
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      apply norm_add_le_of_le (ha j)
      rw [norm_div]
      have hk : ‖u k‖ ≤ C := by
        unfold C
        exact (single_le_sum (f := fun k ↦ ‖u k‖) (fun _ _ ↦ norm_nonneg _) (mem_univ k)).trans
          (le_add_of_nonneg_left zero_le_one)
      gcongr
    · intro l hl
      rw [Fintype.sum_prod_type]
      simp_rw [add_mul, map_add, e_add, ← mul_sum, ← sum_mul]
      rcases mem_insert.mp hl with rfl | hl
      · simp_rw [div_mul_cancel₀ _ hd']
        rw [hu, mul_zero]
      · rw [hb' _ hl, zero_mul]

section
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
variable (φ : Ω → (ι → ℤ) →+ T)

def packet (B : Finset (ι → ℤ)) (j : Ω) :=
  ‖∑ k ∈ B, e (φ j k)‖^2

omit [DecidableEq ι] in
lemma packet_moment (B : Finset (ι → ℤ)) (w : ι → ℤ)
    (h : ∀ k ∈ B, ∀ l ∈ B, w + k ≠ l → ∑ j, e (φ j (w + k - l)) = 0) :
    ∑ j, (e (φ j w)).re * packet φ B j =
      #{k ∈ B | w + k ∈ B} * (Fintype.card Ω : ℝ) := by
  have hc : ∑ j, e (φ j w) * (packet φ B j : ℂ) =
      #{k ∈ B | w + k ∈ B} * (Fintype.card Ω : ℂ) := by
    simp only [packet, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_sum, ← mul_assoc]
    simp_rw [mul_sum _ _ (e _), sum_mul, mul_sum, ← e_neg, ← e_add,
      ← map_neg, ← map_add, ← sub_eq_add_neg]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    apply sum_congr rfl
    intro k hk
    rw [sum_comm]
    split
    · rename_i hm
      rw [sum_eq_single_of_mem _ hm (fun l hl ne ↦ h _ hk l hl (Ne.symm ne))]
      simp [e_zero]
    · rename_i hm
      exact sum_eq_zero fun l hl ↦ h _ hk l hl (by rintro rfl; contradiction)
  simpa using congrArg Complex.re hc

/-- First moment for shifts by a standard unit vector. -/
lemma box_moment (N : ℕ)
    (h : ∀ v : ι → ℤ, (∀ i, |v i| ≤ N) → v ≠ 0 → ∑ j, e (φ j v) = 0)
    (w : ι → ℤ) (hw : 0 ≤ w) (hw' : ∀ i, w i ≤ 1) (hn : 0 < N) :
    ∑ j, (e (φ j w)).re * packet φ (Icc 0 fun _ ↦ N-1) j =
      (∏ i, ((N : ℝ) - w i)) * Fintype.card Ω := by
  let b : ι → ℤ := fun _ ↦ N-1
  rw [packet_moment φ (Icc 0 b) w]
  · have : {k ∈ Icc 0 b | w + k ∈ Icc 0 b} = Icc 0 (b-w) := by
      ext k
      simp only [mem_filter, mem_Icc, le_sub_iff_add_le', and_assoc]
      exact and_congr_right fun hk ↦
        ⟨fun h ↦ h.2.2, fun h ↦
          ⟨(le_add_of_nonneg_left hw).trans h, add_nonneg hw hk, h⟩⟩
    rw [this, Pi.card_Icc, Nat.cast_prod]
    congr 1
    apply prod_congr rfl
    intro i _
    simp only [Pi.sub_apply, Pi.zero_apply, b, Int.card_Icc, sub_zero]
    specialize hw' i
    exact_mod_cast show (((N:ℤ)-1-w i+1).toNat : ℤ) = N-w i from by omega
  · intro k hk l hl ne
    apply h _ _ (sub_ne_zero.mpr ne)
    intro i
    have hk₁ : 0 ≤ k i := (mem_Icc.mp hk).1 i
    have hk₂ : k i ≤ N-1 := (mem_Icc.mp hk).2 i
    have hl₁ : 0 ≤ l i := (mem_Icc.mp hl).1 i
    have hl₂ : l i ≤ N-1 := (mem_Icc.mp hl).2 i
    have hw₁ : 0 ≤ w i := hw i
    specialize hw' i
    simp only [Pi.sub_apply, Pi.add_apply, abs_le]
    omega

lemma box_hit [Nonempty Ω] {N : ℕ}
    (h : ∀ v : ι → ℤ, (∀ i, |v i| ≤ N) → v ≠ 0 → ∑ j, e (φ j v) = 0)
    (hn : 0 < N) (ε : ℝ) (hε : 0 < ε) (hcard : (Fintype.card ι : ℝ) < N * ε^2) :
    ∃ j, ∀ i : ι, ‖φ j (Pi.single i 1)‖ ≤ ε := by
  have hn₀ : 0 < (N:ℝ) := by positivity
  let p := packet φ (Icc 0 fun _ ↦ N-1)
  have hp : ∀ j, 0 ≤ p j := fun _ ↦ sq_nonneg _
  let M := (∏ _i : ι, (N:ℝ)) * (Fintype.card Ω:ℝ)
  have he : ∑ j, p j = M := by
    simpa [e_zero,M,p] using box_moment φ N h 0 le_rfl (by simp) hn
  let L (i : ι) (j : Ω) := 1 - (e (φ j (Pi.single i 1))).re
  have hL : ∀ i j, 0 ≤ L i j := fun _ _ ↦ (sq_nonneg _).trans (loss _)
  have moment (i : ι) : (∑ j, L i j * p j) * N = M := by
    simp only [L, sub_mul, one_mul, sum_sub_distrib, he]
    rw [box_moment φ N h (Pi.single i 1) ?_ ?_ hn]
    · have hr : (∏ i', ((N:ℝ) - ↑((Pi.single i 1 : ι → ℤ) i'))) =
          (N-1) * ∏ _i' ∈ univ.erase i, (N:ℝ) := by
        rw [← mul_prod_erase _ _ (mem_univ i), Pi.single_eq_same, Int.cast_one]
        congr 1
        exact prod_congr rfl fun i' hi' ↦ by simp [(mem_erase.mp hi').1]
      rw [hr]
      unfold M
      rw [← mul_prod_erase _ _ (mem_univ i)]
      ring
    · intro i'
      simp only [Pi.zero_apply, Pi.single_apply]; split <;> simp
    · intro i'
      simp only [Pi.single_apply]; split <;> simp
  by_contra! hh
  have hM : 0 < M := by unfold M; positivity
  apply (mul_lt_mul_of_pos_right hcard hM).not_ge
  calc
    _ = (∑ j, ε^2 * p j) * N := by rw [← mul_sum, he]; ring
    _ ≤ (∑ j, ∑ i, L i j * p j) * N := by
      apply mul_le_mul_of_nonneg_right _ hn₀.le
      apply sum_le_sum
      intro j _
      obtain ⟨i,hi⟩ := hh j
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (hp j)
      apply le_trans _ (single_le_sum (f := fun i ↦ L i j) (fun i _ ↦ hL i j) (mem_univ i))
      exact (pow_le_pow_left₀ hε.le hi.le 2).trans (loss _)
    _ = _ := by rw [sum_comm, sum_mul]; simp [moment]

end

public theorem phase_interpolation (hb : GoodPhase b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] (z : ι → K) (y : ι → AddCircle (1 : ℝ))
      (δ ε : ℝ) (N : ℕ), 0 < δ → 0 < ε → (Fintype.card ι : ℝ) < N * ε^2 →
      (∀ v : ι → ℤ, (∀ i, |v i| ≤ N) → v ≠ 0 → δ ≤ ‖∑ i, (v i : K) * z i‖) →
        ∃ a : K, ‖a‖ ≤ (2*(N:ℝ)+1)^Fintype.card ι * (C / δ) ∧
          ∀ i, dist (b (a * z i)) (y i) ≤ ε := by
  classical
  obtain ⟨C,hC,hq⟩ := quadrature hb
  refine ⟨C,hC,?_⟩
  intro ι _ z y δ ε N hδ hε hcard hz
  have hn : 0 < N := Nat.pos_of_ne_zero (by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at hcard
    exact (Nat.cast_nonneg _).not_gt hcard)
  let B := Icc (fun _ : ι ↦ -(N : ℤ)) (fun _ ↦ N)
  let d (v : ι → ℤ) := ∑ i, (v i : K) * z i
  have hB (v : ι → ℤ) : v ∈ B.erase 0 ↔ v ≠ 0 ∧ ∀ i, |v i| ≤ N := by
    simp only [B,mem_erase,mem_Icc,Pi.le_def,abs_le,forall_and]
  have hd (v) (hv : v ∈ B.erase 0) := hz v ((hB v).mp hv).2 ((hB v).mp hv).1
  obtain ⟨Ω,_,_,a,ha,hs⟩ := hq d δ hδ (B.erase 0) hd
  let t (v : ι → ℤ) := -(∑ i, v i • y i)
  let φ (j : Ω) : (ι → ℤ) →+ T :=
    { toFun v := b (a j * d v) + t v
      map_zero' := by simp [d,t]
      map_add' := by
        intro v w
        simp only [d,t,Pi.add_apply, Int.cast_add, add_mul, add_smul, sum_add_distrib,
          mul_add, map_add]
        abel }
  have hop (v : ι → ℤ) (hv : ∀ i, |v i| ≤ N) (ne : v ≠ 0) :
      ∑ j, e (φ j v) = 0 := by
    change ∑ j, e (b (a j * d v) + t v) = 0
    simp_rw [e_add, ← sum_mul]
    rw [hs v ((hB v).mpr ⟨ne,hv⟩), zero_mul]
  obtain ⟨j,hj⟩ := box_hit φ hop hn ε hε hcard
  refine ⟨a j,(ha j).trans ?_,?_⟩
  · have hBcard : B.card = (2*N+1)^Fintype.card ι := by
      simp only [B,Pi.card_Icc, Int.card_Icc, prod_const, card_univ]
      congr 1
      omega
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (card_erase_le ..).trans hBcard.le
  · intro i
    specialize hj i
    change ‖b (a j * d (Pi.single i 1)) + t (Pi.single i 1)‖ ≤ ε at hj
    rw [dist_eq_norm, sub_eq_add_neg]
    simpa [d,t,Pi.single_apply, apply_ite] using hj

end OAI.ArithmeticGeometry.Langlands.Pack
