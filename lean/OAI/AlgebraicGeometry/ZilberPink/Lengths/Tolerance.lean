module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Complexity
public import OAI.AlgebraicGeometry.ZilberPink.Lengths.DiskCover
public import OAI.AlgebraicGeometry.ZilberPink.Lengths.UniformBounds

/-!
# Prices and tolerances for synchronizing one length

Adapts OAI.NumberTheory.Transcendence Current.LengthProof and uses the preceding budgets.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open Nonstandard

structure Settings where
  N : ℕ
  T : ℝ
  tol : ℝ

instance : Nonempty Settings := ⟨⟨0,0,0⟩⟩

namespace Settings

variable (P : Settings)

def D := Sizing.sizeFee P.N

def heat := 1 + P.T^2 * P.D / (P.tol/2)
def coeff := (P.heat+P.T) * √P.D / P.heat
def ε := P.tol/2 / (4+2*P.coeff) / 100
def J := max 1 (Sizing.minJ P.ε P.T P.N)
def cutoff := Sizing.cutoff P.ε P.T P.J P.N
def τ := (P.ε/4) / (1 + max 0 (Sizing.priceCeil P.ε P.T P.J P.N * P.N))
def clip := span P.D P.T P.J (P.ε/4)
def format (t : ℝ) (M : ℕ) := max (Sizing.bound P.ε P.T P.J t P.heat P.N) M

def fare (t : ℝ) (M : ℕ) (C : ℝ) := tariff (P.format t M) C P.clip P.ε * M

instance : SafeBudget Settings where
  Safe p := Standard ☆(p.N) ∧ SafeBill ☆(p.T) ∧ SafeBill ☆(p.tol)

@[fun_prop] lemma N_budgeted : Budgeted N := by
  eventually M =>
  exact fun _ h => h.1

@[fun_prop] lemma T_budgeted : Budgeted T := by
  eventually M =>
  exact fun _ h => h.2.1

@[fun_prop] lemma tol_budgeted : Budgeted tol := by
  eventually M =>
  exact fun _ h => h.2.2

@[fun_prop] lemma D_budgeted :
    Budgeted fun x : Settings =>
      D x := by
  unfold D
  fun_prop (disch := positivity)

@[fun_prop] lemma heat_budgeted :
    Budgeted fun x : Settings =>
      heat x := by
  unfold heat
  fun_prop (disch := positivity)

@[fun_prop] lemma coeff_budgeted :
    Budgeted fun x : Settings =>
      coeff x := by
  unfold coeff
  fun_prop (disch := positivity)

@[fun_prop] lemma ε_budgeted :
    Budgeted fun x : Settings =>
      ε x := by
  unfold ε
  fun_prop (disch := positivity)

@[fun_prop] lemma J_budgeted :
    Budgeted fun x : Settings =>
      J x := by
  unfold J
  fun_prop (disch := positivity)

@[fun_prop] lemma cutoff_budgeted :
    Budgeted fun x : Settings =>
      cutoff x := by
  unfold cutoff
  fun_prop (disch := positivity)

@[fun_prop] lemma τ_budgeted :
    Budgeted fun x : Settings =>
      τ x := by
  unfold τ
  fun_prop (disch := positivity)

@[fun_prop] lemma clip_budgeted :
    Budgeted fun x : Settings =>
      clip x := by
  unfold clip
  fun_prop (disch := positivity)

@[fun_prop] lemma format_budgeted :
    Budgeted fun x : Settings × ℝ × ℕ =>
      format x.1 x.2.1 x.2.2 := by
  unfold format
  fun_prop (disch := positivity)

@[fun_prop] lemma totalCharge_budgeted :
    Budgeted fun x : Settings × ℝ × ℕ × ℝ =>
      fare x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold fare
  fun_prop (disch := positivity)

structure Good : Prop where
  T_nonneg : 0 ≤ P.T
  tol_pos : 0 < P.tol

lemma D_nonneg : 0 ≤ P.D := by unfold D Sizing.sizeFee; positivity

lemma J_one : 1 ≤ P.J := le_max_left ..
lemma J_nonneg : 0 ≤ P.J := zero_le_one.trans P.J_one

lemma clip_pos : 0 < P.clip := zero_lt_one.trans_le (span_one ..)

namespace Good

variable {P} (h : P.Good)
include h

lemma heat_pos : 0 < P.heat := by
  have := h.tol_pos
  have := P.D_nonneg
  unfold heat; positivity

lemma coeff_nonneg : 0 ≤ P.coeff := by
  have := h.heat_pos
  have := h.T_nonneg
  unfold coeff; positivity

lemma ε_pos : 0 < P.ε := by
  have := h.coeff_nonneg
  have := h.tol_pos
  unfold ε; positivity

lemma τ_pos : 0 < P.τ := by
  have := h.ε_pos
  unfold τ; positivity

lemma totalCharge_nonneg (t : ℝ) (M : ℕ) {C : ℝ} (hc : 0 < C) : 0 ≤ P.fare t M C :=
  mul_nonneg (costEstimate_pos _ hc P.clip_pos h.ε_pos).le (Nat.cast_nonneg _)

lemma small {f} (le : f ≤ Sizing.priceCeil P.ε P.T P.J P.N) : f * P.N * P.τ ≤ P.ε/4 := by
  let b := max 0 (Sizing.priceCeil P.ε P.T P.J P.N * P.N)

  have hb : 0 ≤ b := le_max_left ..
  have := (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg P.N)).trans (le_max_right 0 _)
  have hf : f * P.N ≤ 1+b := this.trans (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_right hf h.τ_pos.le).trans (mul_div_cancel₀ _ (by positivity)).le

lemma funded :
    4*(100*P.ε) + 2*(100*P.ε * P.coeff + P.T^2*P.D/(2*P.heat)) ≤ P.tol := by
  have := h.heat_pos
  have := h.coeff_nonneg
  have a : 100*P.ε * (4+2*P.coeff) = P.tol/2 := by
    rw [ε,mul_div_cancel₀ _ (by norm_num),div_mul_cancel₀ _ (by positivity)]
  have b : P.T^2*P.D / P.heat ≤ P.tol/2 :=
    (div_le_iff₀ h.heat_pos).mpr ((div_le_iff₀' (half_pos h.tol_pos)).mp
      (le_add_of_nonneg_left zero_le_one))
  rw [mul_comm 2 P.heat, ← div_div]
  linarith

end Good
end Settings
end OAI.AlgebraicGeometry.ZilberPink.Lengths
