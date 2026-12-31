module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Bare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lit
import OAI.NumberTheory.Langlands.Price.Rank
import Mathlib.Tactic.Positivity

/-!
# From lit readings to weak visibility
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open Detect.Signal

variable {C : TriCat.{0}} {P : ℝ → Price C}

/-- Visibility paid by a lit (complex) reading. Used with a real part;
one can also take any reading bounded above by its norm. -/
lemma bareBeacon_of_lit
    {a : Bow C} {G : Detect.Signal.Grid} {g : ℕ} {r s K : ℝ} {f : C → ℝ} {z : C → ℂ}
    (h : Glow.Lit P g a r z s K)
    (hg : g ≤ G.g) (hr : 0 ≤ r) (hs : s ≤ 7/16)
    (hf : ∀ X, |f X| ≤ ‖z X‖) : BareBeacon P G a f r := by
  refine ⟨max 0 K, max 0 K, ?_⟩
  intro i j hj big p X narrow
  have jj : (1:ℝ) ≤ j := by exact_mod_cast hj
  have large : K * j^g ≤ G.b^i := by
    refine le_trans ?_ big
    apply mul_le_mul (le_max_right ..) _ (by positivity) (le_max_left ..)
    exact (pow_le_pow_right₀ jj hg).trans (by gcongr; linarith)
  have e : (P (G.b^i)).Icc (p+s) (p+1-s) X :=
    ⟨fun _ e => narrow.1 (e.trans_le (by gcongr)), (P _).low_mono narrow.2 (by gcongr)⟩
  have paid := h j hj (G.b^i) (one_le_pow₀ G.base.le) large e
  apply (hf X).trans (paid.trans ?_)
  unfold ρ
  refine mul_le_mul_of_nonneg_right ?_ (Price.rk_nonneg ..)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (le_max_right ..).trans
    (le_mul_of_one_le_right (le_max_left ..) (one_le_pow₀ (by norm_num)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
