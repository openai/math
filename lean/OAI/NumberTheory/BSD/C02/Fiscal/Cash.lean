module

public import OAI.NumberTheory.BSD.C02.Fiscal.Config
public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.BSD.C02.Compare.Comb

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill

open RankCircuits NumberField Filter
open scoped Topology

section Factor
variable {A B : Slot} {K : Type} [Field K]

/-- Crude size bound in log units. -/
def SmallMat {α β : Type} (M : Matrix α β ℂ) (T : ℝ) : Prop :=
  ∀ i j, ‖M i j‖ ≤ Real.exp T

def Cheap (b : Comb ℂ A) (T : ℝ) : Prop :=
  SmallMat b.mat T ∧ SmallMat b.inv T

abbrev emb (σ : Arch K) (b : Comb (𝓞 K) A) : Comb ℂ A :=
  b.map (σ.comp (algebraMap (𝓞 K) K))

abbrev embZ (b : Comb ℤ A) : Comb ℂ A :=
  b.map (algebraMap ℤ ℂ)

/-- Invertible rectangular matrix. -/
structure Patch (A B : Slot) where
  mat : Matrix A B ℂ
  inv : Matrix B A ℂ
  right [DecidableEq A] : mat * inv = 1
  left [DecidableEq B] : inv * mat = 1

def Patch.Cheap (M : Patch A B) (T : ℝ) : Prop :=
  SmallMat M.mat T ∧ SmallMat M.inv T

def Patch.Triangular (M : Patch B B) (score : B → ℝ) : Prop :=
  ∀ i j, score i < score j → M.mat i j = 0 ∧ M.inv i j = 0

/-- Factorization certificate for a column comb, with log lengths `l`. -/
structure QR (b : Comb ℂ A) (l : b.col → ℝ) (T : ℝ) : Prop where
  sum_eq_zero : ∑ i, l i = 0
  factors : ∃ (U : Patch A b.col) (V : Patch b.col b.col),
    U.Cheap T ∧ V.Cheap T ∧ V.Triangular b.score ∧
    ∀ [DecidableEq b.col],
      b.mat = U.mat * Matrix.diagonal (fun i => (Real.exp (l i) : ℂ)) * V.mat

end Factor

variable {K : Type} [Field K]

structure Cash (K : Type) [Field K] where
  X : Slot
  I : ℕ+ → Slot
  g : (t : ℕ+) → Comb (𝓞 K) (I t)
  h : (t : ℕ+) → Comb ℤ (I t * X)
  /-- displacement of columns from center at size 1 -/
  u : FloorSpace ℝ
  /-- displacement of rows from center at size 1 -/
  v : FloorSpace ℝ
  u_ne_v : u ≠ v
  dim_bound : ∃ C : ℝ, ∀ᶠ t in divF, Real.log (Fintype.card (I t)) ≤ C * Real.sqrt t
  a : ℝ
  b : ℝ
  B : ℝ
  a_nonneg : 0 ≤ a
  b_pos : 0 < b
  B_nonneg : 0 ≤ B
  g_bound : ∀ᶠ t in divF, ∀ i, |(g t).score i| ≤ a
  h_bound : ∀ᶠ t in divF, ∀ i, |(h t).score i| ≤ b
  /-- log lengths (not divided by temperature yet) -/
  ell : (σ : Arch K) → (t : ℕ+) → (g t).col → ℝ
  ell_bound (σ) : ∀ᶠ t in divF, ∀ i, |ell σ t i| ≤ B * t
  qr (σ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in divF, QR (emb σ (g t)) (ell σ t) (ε * t)
  cheap (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in divF, Cheap (embZ (h t)) (ε * t)

namespace Cash
variable (w : Cash K)

def A : ℝ := dist w.u w.v

theorem A_pos : 0 < w.A := dist_pos.mpr w.u_ne_v

/-- Matrix rent (normalization per unit size). -/
def rent (t : ℕ+) : ℝ :=
  w.A * Real.log (Fintype.card (w.I t)) - w.a - w.b

def tilt (σ : Arch K) (t : ℕ+) : ℝ :=
  (∑ i, Real.exp ((w.g t).score i / w.A) * (w.ell σ t i / t)) /
    (∑ i, Real.exp ((w.g t).score i / w.A))

def charge (σ : Arch K) : ℝ :=
  limUnder divF (w.tilt σ) + 4 * w.B * Real.sqrt (w.b / w.A)

/-- Matrix coefficient for symbol `x`. -/
def coeff (t : ℕ+) (x : w.X) (i : (w.g t).col) (j : (w.h t).col) : K :=
  ∑ k, ((w.g t).mat k i : K) * (w.h t).mat (k, x) j

lemma dim : Tendsto (fun t => Real.log (Fintype.card (w.I t)) / (t : ℝ)) divF (𝓝 0) := by
  obtain ⟨C,hC⟩ := w.dim_bound
  have ht : Tendsto (fun t : ℕ+ => Real.sqrt t) divF atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_real
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop ht (a := C))
  · exact .of_forall fun t =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity)
  · filter_upwards [hC] with t h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    grw [h]
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)]

end Cash


abbrev Objects.cash (K : Type) [Field K] : Objects where
  payload := Cash K
  X w := w.X

end OAI.NumberTheory.BSD.C02.Mill
