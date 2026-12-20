module
public import OAI.NumberTheory.HeckeWeil.T.Strip.Sectors

/-!
# Entropy budget for the strip
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open Filter
open scoped Classical

namespace Strip

variable {K : Type} [Field K] {C : Tariff K} {P : Price Site C}
variable {r L J : ℝ} {s : Finset Plane} {k : ℕ}

variable {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]

variable {I O B D : Type} [Finite I] [Finite O] [Finite B] [Finite D]
variable [Nonempty B] [Nonempty D] [Nonempty O]

namespace Cargo

local notation "M" => (I ⊕ O)
local notation "R" => Rows I O B D

variable (t : Cargo K I O B D N)

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis

variable (P) (r)

/-- Dormant surplus in limit. -/
def dormantVol := P.vol r t.tail + P.flip.vol r t.cargo

/-- Mean surplus within dark part. -/
def darkMean :=
  Gibbs.blend (μ I) (μ O) (μ M) (P.flip.vol r t.short) (t.dormantVol P r)

/-- Overall mean surplus. -/
def mean :=
  Gibbs.blend (μ B) (μ D) (μ N) (P.flip.vol r t.g) (t.darkMean P r)

namespace Loaded
variable {t P} (w : t.Loaded s k)
include w

/-- Price lower bound, including both rents.  To absorb the normalization on
the dormant branch, pay extra entropy (boost first binary split rate by c). -/
lemma lower_finite (back : Backing P) (hL : 0 < L) (hJ : 0 < J) :
    ↑((L * Real.log (μ N) + (J + C.c) * Real.log (μ M * μ N)) + t.mean P r) ≤
      P.deck (t.base r s J) (t.offset C (t.loan P r J)) t.output (hub L) 0 +
        ↑(5 * fog C r s k) := by
  have hw := add_pos_of_pos_of_nonneg hJ C.c_nonneg
  rw [Real.log_mul (μ_pos M).ne' (μ_pos N).ne', mean]
  refine le_trans ?_ (w.both_cost r back hL hJ (t.loan P r J))
  refine Gibbs.blend_le_soft (by linarith [C.c_nonneg]) (μ_nn B) (μ_nn D) (μ_pos N) t.add_n ?_ ?_
  · intro hb
    rw [w.blue_ship P r hL hJ, net_quote w.full (μ_pos M),
      ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
    have hl := Real.log_le_log hb (show μ B ≤ μ N by rw [← t.add_n]; linarith [μ_nn D])
    linear_combination
      P.flip.net_ge r w.full J + mul_le_mul_of_nonneg_left hl C.c_nonneg + fog_nn C r s k
  · intro hd
    refine le_trans ?_ (w.split_cost P r hL hJ _)
    rw [add_right_comm _ (t.darkMean P r), darkMean]
    refine Gibbs.blend_le_soft hw (μ_nn I) (μ_nn O) (μ_pos M) add_m ?_ ?_
    · intro hi
      rw [w.dark_ship P r hL hJ, net_quote w.short hi, ← WithBot.coe_add, WithBot.coe_le_coe]
      have hl := Real.log_le_log hd (show μ D ≤ μ N by rw [← t.add_n]; linarith [μ_nn B])
      linear_combination P.flip.net_ge r w.short J + mul_le_mul_of_nonneg_left hl C.c_nonneg
    · intro ho
      rw [w.tail_ship, net_quote t.tail_full hd, ← WithBot.coe_add, WithBot.coe_le_coe,
        loan, surplus, Real.log_mul ho.ne' hd.ne', dust, ← μ, dormantVol]
      linear_combination P.net_ge r t.tail_full L + P.flip.net_ge r w.cargo J

lemma lower (back : Backing P) (hJ : 0 < J) :
    ↑((J + C.c) * Real.log (μ M * μ N) + t.mean P r - dust C N - 5 * fog C r s k) ≤
      P.balance (t.base r s J) (t.offset C (t.loan P r J)) t.output 0 := by
  refine ge_of_tendsto (P.balance_limit (w.offset_sc _) _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot
    (a := rent C N L + 5 * fog C r s k))).mp
  rw [← WithBot.coe_add, Price.due, add_assoc, ← WithBot.coe_add, neg_add_cancel_left]
  refine le_trans (le_of_eq ?_) (w.lower_finite r back hL hJ)
  rw [dust, rent, ← μ]
  congr 1; ring

lemma cancel (back : Backing P) :
    t.mean P r + t.h.lot C / μ N - 8 * fog C r s k ≤ P.flip.vol r t.cargo := by
  refine ge_of_tendsto (P.flip.net_lim r w.cargo) ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  have h := (add_le_add (w.lower r back hJ) le_rfl).trans (w.upper r back hJ)
  rw [← WithBot.coe_add, WithBot.coe_le_coe, surplus] at h
  linarith only [h]

/-- Strip with dual tail.  Both shores sent to infinity, positive first. -/
lemma intermediate (back : Backing P) :
    μ B * P.total r t.g + μ D * P.total r t.short + μ M * t.h.lot C +
      μ O * P.flip.total r t.tail - 8 * fog C r s k * μ M * μ N ≤
    P.total r t.cargo := by
  have hm := μ_pos M
  have hn := μ_pos N
  have h := mul_le_mul_of_nonneg_left (w.cancel r back.flip) (mul_pos hm hn).le
  rw [mean, darkMean, dormantVol, Price.flip_flip] at h
  unfold Gibbs.blend at h
  rw [Price.total, Price.total, Price.total, Price.total, ← μ, ← μ, ← μ, ← μ,
    show μ R = μ M * μ N - μ O * μ D from eq_sub_of_add_eq t.add_mass]
  linear_combination (norm := (field_simp; exact le_of_eq (by ring))) h

end Loaded
end Cargo
end Strip

end OAI.NumberTheory.HeckeWeil.T
