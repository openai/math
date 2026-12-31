module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Job

/-!
# Powered rank estimates

Eventually used for early/late splitting, feedback and pair calibration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C]

section

variable (k : Kit C)

lemma rank_power (X : C) (s : Shape) :
    k.rank (s.pow X) = k.rank X ^ Fintype.card s.pos := by
  induction s with
  | one => rw [Fintype.card_empty,pow_zero]; exact k.rank_unit
  | leaf => rw [Fintype.card_unit,pow_one]
  | pair _ _ a b =>
    rw [Fintype.card_sum,pow_add,← a,← b]
    exact k.rank_tensor ..

lemma rank_eval_le (s : Shape) (X : s.pos → C) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ j, k.rank (X j) ≤ r) :
    k.rank (s.eval X) ≤ r ^ Fintype.card s.pos := by
  induction s with
  | one => rw [Fintype.card_empty,pow_zero]; exact k.rank_unit.le
  | leaf => rw [Fintype.card_unit,pow_one]; exact h ()
  | pair _ _ a b =>
    rw [Fintype.card_sum,pow_add,Shape.eval_pair,k.rank_tensor]
    exact mul_le_mul (a _ fun _ => h _) (b _ fun _ => h _) (k.rank_nonneg _) (pow_nonneg hr _)

lemma fits_power (X : C) {r} (h : k.fits X r) (s : Shape) :
    k.fits (s.pow X) (r * Fintype.card s.pos) := by
  induction s with
  | one => rw [Fintype.card_empty,Nat.cast_zero,mul_zero]; exact k.fits_unit
  | leaf => rw [Fintype.card_unit,Nat.cast_one,mul_one]; exact h
  | pair _ _ a b => rw [Fintype.card_sum,Nat.cast_add,mul_add]; exact a.tensor b

variable (t : Timer I)

lemma rank_port (X : C) (i) : k.rank (port t X i) = k.rank X ^ t.n i := by
  rw [port,rank_power,card_phase]

lemma fits_port {X : C} {r} (h : k.fits X r) (i) :
    k.fits (port t X i) (r * t.N i) := by
  unfold Timer.N port
  simpa only [card_phase] using fits_power k X h (phase t i)

lemma port_bounds {X : C} (good : k.good X) (pos : 0 < k.rank X) :
    PortBounds t k (port t X) where
  stable :=
    let ⟨_,g⟩ := good
    ⟨_,.of_forall (fits_port k t g)⟩
  logs := by
    refine ⟨|log (k.rank X)|,.of_forall fun i => ?_⟩
    rw [rank_port,log_pow,abs_mul,abs_of_nonneg (t.N_nonneg i)]
    exact ⟨pow_pos pos _,(mul_comm ..).le⟩

/-- Packed memories have a uniform exponential rank bound. -/
lemma packed_rank {L : Type} [Finite L] (M : L → C) :
    ∃ r, ∀ (i) (l : words t L i), k.rank ((phase t i).eval (M ∘ l)) ≤ exp (r*t.N i) := by
  obtain ⟨r,g⟩ := (Set.finite_range (k.rank ∘ M)).bddAbove
  refine ⟨r,fun i l => ?_⟩
  have h j : k.rank ((M ∘ l) j) ≤ exp r :=
    (g (Set.mem_range_self (l j))).trans ((lt_add_one r).le.trans (add_one_le_exp _))
  simpa only [card_phase,← exp_nat_mul,mul_comm _ r] using rank_eval_le k _ _ (exp_nonneg _) h

end

variable {t : Timer I} {k : Kit C} {H : Type} {x : Tray I C H}

abbrev Tray.srcRank (x : Tray I C H) (k : Kit C) (i : I) := k.rank (x.src.obj i)
abbrev Tray.tgtRank (x : Tray I C H) (k : Kit C) (i : I) := k.rank (x.tgt.obj i)

lemma Tray.Valid.srcBound (h : x.Valid t k) :
    ExpBound t (x.srcRank k) x.src.energy 0 :=
  h.src.healthy.sized.expBound

lemma Tray.Valid.tgtBound (h : x.Valid t k) :
    ExpBound t (x.tgtRank k) x.src.energy x.rate := by
  have u := h.tgt.healthy.sized.expBound.by_rate h.rate
  rwa [zero_add] at u

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
