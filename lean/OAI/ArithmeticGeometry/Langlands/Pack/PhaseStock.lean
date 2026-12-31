module

public import OAI.ArithmeticGeometry.Langlands.Pack.Phase
public import OAI.ArithmeticGeometry.Langlands.Pack.Height

/-!
# Using phase interpolation

A phase interpolation bound on integer combinations; its application
to number stocks.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Finset Real

abbrev Tor := AddCircle (1 : ℝ)

variable {K : Type} [NontriviallyNormedField K] {b : PhaseBase K}

/-- An explicit phase extrapolation bound for basis combinations. -/
def PhaseNet (b : PhaseBase K) (C : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (z : ι → K) (y : ι → Tor) (t R : ℝ),
    1 ≤ t → (Fintype.card ι : ℝ) ≤ exp t →
    (∀ v : ι → ℤ, (∀ i, |(v i : ℝ)| ≤ exp (10*t)) → v ≠ 0 →
      exp (-R) ≤ ‖∑ i, (v i : K) * z i‖) →
      ∃ a : K, ‖a‖ ≤ exp (12*t*Fintype.card ι + R + C) ∧
        ∀ v : ι → ℤ, (∀ i, |(v i : ℝ)| ≤ exp t) →
          dist (b (a * (∑ i, (v i : K) * z i))) (∑ i, v i • y i) ≤ exp (-t)

theorem phaseNet (hb : GoodPhase b) : ∃ C : ℝ, 0 < C ∧ PhaseNet b C := by
  obtain ⟨C,hC,h⟩ := phase_interpolation hb
  refine ⟨C,hC,?_⟩
  intro ι _ z y t R ht hdim hz
  let N := ⌈exp (9*t)⌉₊
  have hN : (N : ℝ) ≤ exp (10*t) := by
    apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    calc
      _ ≤ exp (9*t) + exp (9*t) := by gcongr; exact one_le_exp (by linarith)
      _ ≤ _ := (exp_add_one_pair _).trans (exp_le_exp.mpr (by linarith))
  have vol : 2*(N : ℝ)+1 ≤ exp (12*t) := by
    apply le_trans _ (exp_le_exp.mpr (show 10*t+2 ≤ 12*t by linarith))
    rw [exp_add]
    have he := one_le_exp (show 0 ≤ 10*t by linarith)
    nlinarith [add_one_le_exp 2]
  have cmp : (Fintype.card ι : ℝ) < N * exp (-(3*t))^2 := by
    apply lt_of_le_of_lt hdim
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _))
    rw [pow_two, ← exp_add, ← exp_add, exp_lt_exp]
    linarith
  obtain ⟨a,ha,he⟩ := h z y (exp (-R)) _ N (exp_pos _) (exp_pos _) cmp
    (fun v hv ↦ hz v fun i ↦ le_trans (by exact_mod_cast hv i) hN)
  refine ⟨a,ha.trans ?_,fun v hv ↦ ?_⟩
  · rw [add_assoc, mul_comm (12*t), exp_add, exp_nat_mul, add_comm R C,
      show C + R = C - -R by ring, exp_sub]
    gcongr
    linarith [add_one_le_exp C]
  · rw [mul_sum, map_sum, dist_eq_norm, ← sum_sub_distrib]

    calc
      _ ≤ ∑ _i : ι, exp t * exp (-(3*t)) := by
        apply norm_sum_le_of_le
        intro i _
        rw [mul_left_comm, ← zsmul_eq_mul, map_zsmul, ← smul_sub]
        apply (norm_zsmul_le ..).trans
        simp only [dist_eq_norm] at he
        exact mul_le_mul (hv i) (he i) (norm_nonneg _) (exp_pos _).le
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        apply (mul_le_mul_of_nonneg_right hdim (by positivity)).trans_eq
        rw [← exp_add t, ← exp_add]
        congr 1; ring

namespace NF

variable {E : Type} [Field E] [NumberField E]

/-- Linear-cost phase interpolation on stocks. May clear denominators
by the `d` argument and scale all shifts by `u`. -/
def ProbeBound (f : E →+* K) (b : PhaseBase K) (C : ℝ) : Prop :=
  ∀ (t : ℝ) (d : ℕ) (u : K), C ≤ t →
    0 < d → (d : ℝ) ≤ exp t → exp (-t) ≤ ‖u‖ →
    ∀ Ψ : E →+ Tor, ∃ a : K, ‖a‖ ≤ exp (C*t) ∧
      ∀ x : E, Fits (d*x) t → dist (b (a * (u * f x))) (Ψ x) ≤ exp (-t)

theorem basis_sum (v : Axis E → ℤ) :
    ∑ i, (v i : E) * basis E i = latticePoint v := by
  simpa [Rat.smul_def] using coord_sum (latticePoint v)

theorem map_basis_sum (f : E →+* K) (v : Axis E → ℤ) :
    ∑ i, (v i : K) * f (basis E i) = f (latticePoint v) := by
  simp [← basis_sum]

theorem sep_basis {f : E →+* K} {D : ℝ} (h : Overhead f D) {t : ℝ} (ht : 0 ≤ t)
    (v : Axis E → ℤ) (hv : ∀ i, |(v i : ℝ)| ≤ exp t) (ne : v ≠ 0) :
    exp (-(rank E*t+D)) ≤ ‖∑ i, (v i : K) * f (basis E i)‖ := by
  have w : Fits (latticePoint v) t :=
    ⟨integral_latticePoint _,wide_le.mpr fun i ↦ by simpa using hv i⟩
  have n : latticePoint v ≠ 0 := by
    intro e
    apply ne
    funext i
    simpa using congrArg (fun x ↦ coord x i) e
  rw [map_basis_sum, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), mul_comm]
  exact (bump_bounds K (one_le_exp ht)).1.trans (h.lower w n)

theorem probeBound [Ground K] (f : E →+* K) (hb : GoodPhase b) :
    ∃ C, 1 ≤ C ∧ ProbeBound f b C := by
  obtain ⟨D,o⟩ := overhead f
  obtain ⟨P,hP,net⟩ := phaseNet hb
  let C := 22 * (rank E : ℝ) + D + P + 2
  have D1 := o.one
  have C1 : 1 ≤ C := by unfold C; linarith [(rank E).cast_nonneg (α := ℝ)]
  refine ⟨C,C1,?_⟩
  intro t d u ht dp hd hu Ψ
  have t1 := C1.trans ht
  have un := norm_pos_iff.mp ((exp_pos _).trans_le hu)
  have dn : (d:E) ≠ 0 := by exact_mod_cast dp.ne'
  have r1 := rank_one E
  have r : (rank E : ℝ) ≤ exp t := by
    unfold C at ht
    linarith [add_one_le_exp t]
  obtain ⟨a,ha,he⟩ := net (fun i ↦ f (basis E i)) (fun i ↦ Ψ (basis E i / d))
    t _ t1 r (sep_basis o (by linarith))
  refine ⟨a*d/u,?_,fun x hx ↦ ?_⟩
  · have nd : ‖(d : K)‖ ≤ d := by simpa using Nat.norm_cast_le (α := K) d
    rw [norm_div,norm_mul]
    apply (div_le_div₀ (by positivity)
      (mul_le_mul ha (nd.trans hd) (by positivity) (by positivity)) (exp_pos _) hu).trans
    rw [← exp_add, ← exp_sub, exp_le_exp]
    unfold C rank
    nlinarith
  · choose v hv using icoord hx.int
    have hw (i) : |(v i : ℝ)| ≤ exp t := by
      simpa only [hv, Rat.cast_intCast] using wide_le.mp hx.wide i
    have e : latticePoint v = d * x := by
      apply coord.injective
      funext i; rw [coord_latticePoint,hv]
    have g : ∑ i, v i • Ψ (basis E i / d) = Ψ x := by
      simp only [← map_zsmul, ← map_sum]
      apply congrArg Ψ
      simp only [zsmul_eq_mul, div_eq_mul_inv, ← mul_assoc, ← sum_mul, basis_sum, e]
      rw [← div_eq_mul_inv,mul_div_cancel_left₀ x dn]
    specialize he v hw
    rw [map_basis_sum,e,map_mul f,map_natCast f,g,← mul_assoc] at he
    rw [← mul_assoc, div_mul_cancel₀ _ un]
    exact he

end NF
end OAI.ArithmeticGeometry.Langlands.Pack
