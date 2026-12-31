module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Print
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Fits
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Accuracy

/-!
# Pixel: reach blur resolution with subquadratic rate

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Studio Scale Real  Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open scoped Slices
variable {I : ℕ → Type}

def gain (n : ℕ) : ℝ := n * √n

lemma gain_err (n) : exp (-gain n) = blur n := rfl

lemma gain_large : ∀ᶠ n in uf.f, 100 ≤ gain n := by
  filter_upwards [uf_le (eventually_ge_atTop 100)] with n hn
  have : (100:ℝ) ≤ n := by exact_mod_cast hn
  exact this.trans (le_mul_of_one_le_right (by positivity)
    (one_le_sqrt.mpr (by linarith)))

lemma gain_small (C : ℝ) : ∀ᶠ n in uf.f, C * gain n ≤ (n:ℝ)^2 := by
  filter_upwards [uf_le ((tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C))] with n hn
  change C ≤ √(n:ℝ) at hn
  unfold gain
  rw [mul_left_comm, sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
    (mul_self_sqrt (by positivity)).le

lemma gain_qp : QP' gain := by growth unfold [gain] [huge_N]

lemma gain_exp {f : ℕ → ℝ} (h : QP' f) :
    ∀ᶠ n in uf.f, f n ≤ exp (gain n) := by
  filter_upwards [blur_space' h 0] with n hn
  rw [← gain_err, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hn
  exact (le_abs_self _).trans (by simpa using hn)

lemma qp_const' (c : ℝ) : QP' (fun _ => c) := qp_std c

lemma qp_pow' {c} (h : QP' c) (n : ℕ) : QP' (fun i => c i ^ n) := by
  induction n with
  | zero => simpa using qp_const' 1
  | succ n ih => simpa only [pow_succ] using QP'.mul ih h

variable {B : Type} [Fintype B] {α : B → TimeGroup K → ℝ}

lemma gain_cap {l : LieQuotient K} (h : ∀ b, Letter l (α b)) (A : Allowance) :
    ∀ᶠ n in uf.f, ∀ b, ∃ C,
      Readable l C (α b) ∧ capObs C (A n) ≤ exp (gain n) := by
  refine eventually_all.mpr fun b => ?_
  obtain ⟨C,c⟩ := h b
  have qp : QP' (fun n => capObs C (A n)) :=
    QP'.mul (qp_const' 6) (QP'.mul (qp_const' C) (qp_pow' A.qp ⌈C⌉₊))
  filter_upwards [gain_exp qp] with n hn using ⟨_,c,hn⟩

variable (R : Rates K)

lemma toll_rows (l) {A H L : RowSeq I ℝ}
    (a : RowQP A) (h : RowQP H) (u : RowQP L) :
    RowQP (fun n i => R.toll l (A n i) (H n i) (L n i)) :=
  (((RowQP.const _).mul (a.pow _)).mul h).mul u

lemma toll_qp (l) (A : Allowance) : QP' (fun n => R.toll l (A n) (A n) 1) :=
  QP'.mul (QP'.mul (QP'.mul (qp_const' (max 1 (R.price l))) (qp_pow' A.qp 32)) A.qp) (qp_const' 1)

variable [R.Valid]
include R in
lemma allow_fit {l₀ : LieQuotient K} (h : ∀ b, Letter l₀ (α b))
    {E : HS I K} (e : 0 ≤ E) (s : E.Short) :
    ∀ᶠ l : LieQuotient K in atTop, ∀ᶠ A : Allowance in atTop, ∀ᶠ n in uf.f, ∀ i,
      ∃ P, Print (reps E n i) P ∧ Fits l (A n) (gain n) P α := by
  filter_upwards [eventually_ge_atTop l₀, allow_print e s] with l hl hp
  filter_upwards [hp] with A hp
  have tq := toll_qp R l A
  have co := gain_exp (QP'.mul (qp_const' (Fintype.card B)) (QP'.add tq tq))
  filter_upwards [hp,gain_large,gain_cap (fun b => (h b).mono hl) A,co] with n hp g cap c i
  obtain ⟨P,pr,b⟩ := hp i
  refine ⟨P,pr,g,b.mono le_rfl le_rfl (by linarith),le_trans ?_ c,cap⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add (b.rated R).mass_le (b.rated R).moment_le) (by positivity)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
