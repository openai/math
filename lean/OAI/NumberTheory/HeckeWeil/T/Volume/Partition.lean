module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Share

/-!
# Row partitions; fee API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open Filter
open scoped Classical

variable {K R : Type} [Field K] [Finite R]

open Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g : Gen K R}
variable {J : ℝ}

variable {I : Type} [Fintype I]

namespace Shares

omit [Finite R]

/-- Row block. -/
abbrev Fib (l : R → I) (i : I) := {x // l x = i}

/-- Generator restricted to row block. -/
def branch (g : Gen K R) (l : R → I) (i : I) := g.rows (Subtype.val : Fib l i → R)

omit [Fintype I] in
lemma branches (hg : g.Full) (l : R → I) : ∀ i, (branch g l i).Full :=
  fun _ => hg.rows Subtype.val_injective

omit [Fintype I] in
lemma fib_card (l : R → I) : Nat.card R = Nat.card (Σ i, Fib l i) :=
  (Nat.card_congr (Equiv.sigmaFiberEquiv l)).symm

lemma valid_fee [Fintype R] (l : R → I) (q : I → ℝ)
    (hq : ∀ x, 0 < q (l x)) (sum : ∑ x, q (l x) = 1) :
    Valid (Fib l) q := by
  constructor
  · rintro i ⟨⟨x, rfl⟩⟩; exact hq x
  · rw [← sum, ← Equiv.sum_comp (Equiv.sigmaFiberEquiv l), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = ∑ _ : Fib l i, q i := by simp [share, Nat.card_eq_fintype_card, mul_comm]
      _ = _ := Finset.sum_congr rfl fun x _ => congrArg q x.property.symm

end Shares

open Shares

namespace Price

variable (P : Price Site C) (r)
variable {l : R → I} {q : I → ℝ}

/-- Row fee encoding probability. -/
def reserve (C : Tariff K) (l : R → I) (q : I → ℝ) (J : ℝ) (x : R) :=
  (J + C.c) * Real.log (q (l x))

lemma reserve_gap (sees : g.Sees l) (hg : ∀ i, (branch g l i).Full)
    (ig : g.In s) (hq : Valid (Fib l) q) (hJ : 0 < J) :
    |P.feeReal r g J (reserve C l q J) - docket r P (branch g l) q J 0| ≤
      C.unit r s * Real.log (Nat.card I) := by
  let w := reserve C l q J
  have lo := P.band_lower r ig (hub J) w (row_zero r _ sees) (row_hub r g _ l)
  have hi := P.band_upper r ig (hub J) w (l ∘ Prod.fst)
  rw [norm_hub, abs_of_pos hJ] at lo hi
  have d : soft (J + C.c) (P.bLots r g (hub J) w (l ∘ Prod.fst)) =
      ↑(docket r P (branch g l) q J 0) := by
    rw [← docket_eq r P hg hq (by linarith [C.c_nonneg]), add_zero]
    refine soft_congr fun i => ?_
    rw [row_lots, ← band_const]
    refine congrArg (P.band r (branch g l i) (hub J)) ?_
    ext x; simp [w, reserve, x.property]
  rw [d] at lo hi
  rw [fee_band]
  change |(P.band r g (hub J) w).unbotD 0 - _| ≤ _
  generalize (P.band r g (hub J) w) = b at *
  cases b
  · simp at lo
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at lo hi
  rw [WithBot.unbotD_coe, abs_le]
  constructor <;> linarith

omit [Fintype I] in
lemma reserve_flat [Nonempty R] (hg : g.Full) (l : R → I) (J : ℝ) :
    P.feeReal r g J (reserve C l (per R) J) = P.net r g J := by
  unfold reserve per
  rw [fee_band, band_const, Real.log_inv, ← P.hub_coe r hg.tensor_ne_zero,
    mul_neg, ← WithBot.coe_add]; rfl

lemma t_split (hg : g.Full) (ig : g.In s) (sees : g.Sees l) :
    |P.total r g - ∑ i, P.total r (branch g l i)| ≤
      Nat.card R * (C.unit r s * Real.log (Nat.card I)) := by
  cases isEmpty_or_nonempty R
  · simp [total]
  have h := docket_total_lim r P (branches hg l) (fib_card l) (d := 0) tendsto_const_nhds
  rw [zero_mul, add_zero] at h
  refine le_of_tendsto (((P.net_lim r hg).const_mul (Nat.card R : ℝ)).sub h).abs ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← P.reserve_flat r hg l]
  exact mul_le_mul_of_nonneg_left
    (P.reserve_gap r sees (branches hg l) ig (flat (fib_card l)) hJ) (by positivity)

lemma f_lower (sees : g.Sees l) (hg : ∀ i, (branch g l i).Full)
    (ig : g.In s) (hq : Valid (Fib l) q) (hJ : 0 < J) :
    ∑ i, q i * P.total r (branch g l i) ≤ P.feeReal r g J (reserve C l q J) +
      10 * C.unit r s * Real.log (Nat.card I) := by
  have z := abs_le.mp ((P.reserve_gap r sees hg ig hq hJ).trans (log_factor ..))
  linarith [docket_ge r P hg hq hJ]

lemma f_upper (sees : g.Sees l) (hg : ∀ i, (branch g l i).Full)
    (ig : g.In s) (hq : Valid (Fib l) q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J in atTop,
      P.feeReal r g J (reserve C l q J) ≤
        (∑ i, q i * P.total r (branch g l i)) +
        10 * C.unit r s * Real.log (Nat.card I) + ε := by
  filter_upwards [eventually_gt_atTop 0, (docket_zero_lim r P hg hq).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ he))] with J hJ j
  have z := abs_le.mp ((P.reserve_gap r sees hg ig hq hJ).trans (log_factor ..))
  change _ < _ at j
  linarith

end Price

lemma Law.t_split (L : Law Site C) (r : ℝ) {l : R → I}
    (hg : g.Full) (ig : g.In s) (sees : g.Sees l) :
    |L.total r g - ∑ i, L.total r (branch g l i)| ≤
      Nat.card R * (10 * C.unit r s * Real.log (Nat.card I)) := by
  simp only [← L.avg_total]
  rw [← L.avg_sum, ← L.avg_sub]
  exact L.abs_avg_le ((Price.total_bnd r hg).sub (.sum _ (fun i _ =>
    Price.total_bnd r (branches hg l i)))) (fun P _ =>
      (P.t_split r hg ig sees).trans
        (mul_le_mul_of_nonneg_left (Price.log_factor ..) (by positivity)))

instance : FeeAPI where
  fee_prod P r _ _ _ hg _ hh := P.fee_product r hg hh
  fee_concat P r _ _ _ _ hg _ ig _ ht _ hJ := P.fee_stack r hg ig ht hJ
  fee_wire P r _ _ hJ := P.fee_bridge r hJ
  fee_shift P r _ _ hg := P.fee_plus r hg
  fee_lower P r _ _ _ _ sees hg _ ig _ hq sum _ hJ :=
    P.f_lower r sees hg ig (valid_fee _ _ hq sum) hJ
  fee_upper P r _ _ _ _ sees hg _ ig _ hq sum _ he :=
    P.f_upper r sees hg ig (valid_fee _ _ hq sum) he

end OAI.NumberTheory.HeckeWeil.T
