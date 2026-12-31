module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Battery

/-!
# Absorption by hotter records
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI]
variable (c : LocalScene p N) (ap : Apt N)
variable {X : Type} [Finite X] [Nonempty X]
variable {m n : ℝ}

lemma hotter (hm : 0 ≤ m) (hmn : m ≤ n) :
    putHeat c ap X 0 m ≤ putHeat c ap X 0 n := by
  let x := putHeat c ap X 0 n
  have h0 : c.Held x (0,0) id := c.held_iff.mpr le_sup_left
  have h1 : c.Held x (ap.atTime 0 n) id := c.held_iff.mpr le_sup_right
  let S := c.spectrum x
  refine sup_le le_sup_left (c.held_iff.mp ((S.bits_iff h0 ap m).mpr fun y q => ?_))
  have h := (S.bits_iff h0 ap n).mp h1 y q
  rw [real_inner_plane] at h ⊢
  rcases le_total q.re 0 with e | e
  · simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm e)]
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmn e)).trans h

namespace Battery

variable (s : Rise) (w : Sweep p) (b : Battery p X)

lemma absorb (hm : 0 ≤ m) (hn : m + w.h ≤ n) :
    run c ap m s w b ≤ putHeat c ap X 0 n := by
  refine sup_le (hotter c ap hm ((le_add_of_nonneg_right w.nonneg).trans hn)) ?_
  refine iSup_le fun i => ?_
  rw [← putRead_zero c ap (b.valid i) s w.a w.b]
  refine le_trans (c.test_mono ap 0 (b.valid i) (isDepth_peak _ _ _ _ _)
    (g := peak s w.a w.b n 0) (Filter.Eventually.of_forall fun q => ?_)) le_sup_right
  rw [peak,peak,zero_mul,add_zero]
  refine le_trans ?_ (le_max_left _ _)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (tent_le_pos ..) w.nonneg)) ?_
  exact (add_mul m w.h q.re⁺).symm.le.trans
    (mul_le_mul_of_nonneg_right hn (posPart_nonneg _))

/-- Price comparison may rewrite the active symbol readings in presence of a
hot spectator: add readings on the spectator for free before comparison. -/
lemma hot_pair {Y : Type} [Finite Y] (b' : Battery p Y)
    (hm : 0 ≤ m) (hn : m + w.h ≤ n) :
    run c ap m s w (b'.pair b) ⊔ (putHeat c ap X 0 n).pull Prod.snd =
      (run c ap m s w b').pull Prod.fst ⊔ (putHeat c ap X 0 n).pull Prod.snd := by
  rw [run_pair,sup_assoc,sup_eq_right.mpr (State.pull_mono Prod.snd
    (absorb c ap s w b hm hn))]

end Battery
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
