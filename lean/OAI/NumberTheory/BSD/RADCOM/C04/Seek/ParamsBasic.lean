module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Params
import OAI.NumberTheory.HeckeWeil.Money

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

/-! ### Identities -/

theorem Tn_eq_pow (g n : ℕ) : Tn g n = 2 ^ tStage g n := by
  rw [Tn, Nn, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
  unfold tStage
  congr 1
  ring

theorem cntPos_eq (g n : ℕ) : cntPos g n = (2 ^ torStage g n) ^ 2 := by
  rw [cntPos, Tn_eq_pow, Nn, show (4 : ℕ) = 2 ^ 2 from rfl]
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
  unfold tStage torStage
  congr 1
  ring

variable {g n : ℕ}

theorem cnt_zero (g n : ℕ) : cnt g n 0 = Tn g n ^ 2 * Nn n ^ 4 := rfl

theorem cnt_succ (n : ℕ) (i : Fin g) : cnt g n i.succ = cntPos g n := rfl

theorem cast_Nn (n : ℕ) : (Nn n : ℝ) = N n := by
  unfold Nn N
  push_cast
  rfl

theorem cast_Tn (g n : ℕ) : (Tn g n : ℝ) = T g n := by
  unfold Tn T
  rw [Nat.cast_pow, cast_Nn]

theorem cast_grids (g n : ℕ) : (grids g n : ℝ) = T g n ^ 2 * n ^ 8 := by
  unfold grids
  push_cast
  rw [cast_Tn]

theorem cast_cnt_zero (g n : ℕ) : (cnt g n 0 : ℝ) = T g n ^ 2 * N n ^ 4 := by
  rw [cnt_zero]
  push_cast
  rw [cast_Nn, cast_Tn]

theorem cast_cnt_succ (n : ℕ) (i : Fin g) : (cnt g n i.succ : ℝ) = T g n ^ 2 * N n := by
  rw [cnt_succ, cntPos]
  push_cast
  rw [cast_Nn, cast_Tn]

theorem v_zero (n : ℕ) (j : Axis g → ℕ) :
    v n j 0 = (scaleOne n (j 0) / N n ^ 2) ^ 2 := by
  simp [v, vOne]

theorem v_succ (n : ℕ) (j : Axis g → ℕ) (i : Fin g) :
    v n j i.succ = scaleOne n (j i.succ) / N n := by
  simp [v, vOne]

theorem ell_sq {W d : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d)
    (n : ℕ) (j : Axis g → ℕ) :
    ell W d n j ^ 2 = W * d * v n j 0 := by
  rw [ell, ellOne, mul_pow, Real.sq_sqrt (mul_nonneg hW hd), v_zero]

/-! ### Positivity -/

theorem N_pos (n : ℕ) : 0 < N n := by unfold N; positivity

theorem T_pos (g n : ℕ) : 0 < T g n := by unfold T N; positivity

theorem Tn_pos (g n : ℕ) : 0 < Tn g n := by rw [Tn_eq_pow]; positivity

theorem cnt_pos (g n : ℕ) (i : Axis g) : 0 < cnt g n i := by
  have := Tn_pos g n
  cases i using Fin.cases
  · rw [cnt_zero, Nn]
    positivity
  · rw [cnt_succ, cntPos_eq]
    positivity

theorem grids_pos (g : ℕ) (hn : 0 < n) : 0 < grids g n := by
  have := Tn_pos g n
  unfold grids
  positivity

variable {W d : ℝ} (hn : 0 < n)
include hn

theorem scaleOne_pos (u : ℕ) : 0 < scaleOne n u := by
  unfold scaleOne
  positivity

theorem vOne_pos (i : Axis g) (u : ℕ) : 0 < vOne n i u := by
  have := N_pos n
  unfold vOne scaleOne
  split <;> positivity

theorem ellOne_pos (hW : 0 < W) (hd : 0 < d) (u : ℕ) : 0 < ellOne W d n u := by
  unfold ellOne scaleOne N
  positivity

variable (j : Axis g → ℕ)

theorem v_pos (i : Axis g) : 0 < v n j i := vOne_pos hn _ _

theorem ell_pos (hW : 0 < W) (hd : 0 < d) : 0 < ell W d n j :=
  ellOne_pos hn hW hd _

theorem mass_pos : 0 < mass n j :=
  div_pos (Finset.prod_pos (fun i _ => v_pos hn j i))
    (by exact_mod_cast Nat.factorial_pos _)

theorem sd_pos : 0 < sd n j := by
  have := mass_pos hn j
  unfold sd
  positivity

theorem sd_sq : sd n j ^ 2 = 2 * mass n j / (g + 3 : ℝ) := by
  have := mass_pos hn j
  exact Real.sq_sqrt (by positivity)

theorem lam_pos : 0 < lam n j :=
  div_pos (mul_pos (T_pos g n) (mass_pos hn j)) (sd_pos hn j)

theorem K_pos (i : Axis g) : 0 < K n j i := by
  have := T_pos g n
  have := v_pos hn j i
  unfold K
  positivity

theorem lam_eq : lam n j = T g n * (g + 3 : ℝ) / 2 * sd n j := by
  rw [lam, div_eq_iff (sd_pos hn j).ne', mul_assoc, ← pow_two, sd_sq hn]
  field_simp

theorem K_eq (i : Axis g) : K n j i = T g n * lam n j / (sd n j * v n j i) := by
  have := T_pos g n
  have := sd_pos hn j
  have := v_pos hn j i
  rw [lam_eq hn, K]
  field_simp

omit hn

/-! ### Offset bins -/

section Bin
variable (hn' : 3 ≤ n)
include hn'

theorem binWidth_pos : 0 < binWidth n := by
  rw [binWidth]
  money only [hn']

theorem binWidth_le : binWidth n ≤ 1 / n := by
  rw [binWidth]
  money only [hn']

theorem binL_nonneg (b : ℕ) : 0 ≤ binL n b := by
  rw [binL]
  money only [hn']

theorem binL_lt (b : ℕ) : binL n b < binU n b := by
  exact lt_add_of_pos_right _ (binWidth_pos hn')

theorem bin_gap {b b' : ℕ} (h : b < b') :
    binU n b + 1 / (n : ℝ)^2 ≤ binL n b' := by
  calc
    _ = binL n (b+1) := by
      unfold binU binL binWidth
      push_cast
      ring
    _ ≤ _ := by
      unfold binL
      money only [hn', h]

theorem binU_le (b : Fin n) : binU n b ≤ 1 - 1 / n := by
  have h := bin_gap hn' b.isLt
  rw [binL] at h
  money only [hn', h]

theorem off_mem (b : ℕ) (t : Fin (grids g n)) :
    off g n b t ∈ Set.Ioc (binL n b) (binU n b) := by
  rw [off, binU]
  constructor <;> money only [t.isLt, binWidth_pos hn']

theorem off_mem' (b : Fin n) (t : Fin (grids g n)) :
    off g n b t ∈ Set.Ioc (0 : ℝ) (1 - 1 / n) :=
  Set.Ioc_subset_Ioc (binL_nonneg hn' b) (binU_le hn' b) (off_mem hn' b t)

omit hn' in
theorem off_sub (g n b t t' : ℕ) :
    off g n b t - off g n b t' = ((t : ℝ) - t') / grids g n * binWidth n := by
  unfold off
  ring

theorem exists_off (g b : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (binL n b) (binU n b)) :
    ∃ t : Fin (grids g n),
      off g n b t ∈ Set.Icc x (x + binWidth n / grids g n) := by
  rw [binU] at hx
  have h := binWidth_pos hn'
  have p := grids_pos g (show 0 < n by omega)
  let s := binWidth n / grids g n
  have hs : 0 < s := by unfold s; positivity
  let a := ⌈(x - binL n b) / s⌉₊
  have ha : 0 < a := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hx.1) hs)
  have ha' : a ≤ grids g n := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hs]
    unfold s
    money only [hx, h, p]
  refine ⟨⟨a-1, by omega⟩, ?_⟩
  change off g n b (a-1) ∈ Set.Icc x (x + s)
  rw [show off g n b (a-1) = binL n b + a * s from by
    rw [off, Nat.cast_sub ha]
    unfold s
    push_cast
    ring]
  have h₁ : x - binL n b ≤ a * s :=
    (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have h₂ : ((a:ℝ)-1) * s < x - binL n b :=
    (lt_div_iff₀ hs).mp <| sub_lt_iff_lt_add.mpr
      (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hx.1.le) hs.le))
  constructor <;> linarith only [h₁, h₂]

end Bin
end OAI.NumberTheory.BSD.RADCOM.Find
