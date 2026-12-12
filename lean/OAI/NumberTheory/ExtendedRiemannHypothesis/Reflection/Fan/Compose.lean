module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Wall
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can

/-!
# Composition of binary splits along the fan

This is the recursive step of “A partition into angular sectors” in the
paper. Each leaf can pick a bin and the current value is already held on
all of that bin's required walls. Different leaves are even free to pick
the same bin; we add their values.
-/

noncomputable section

open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

private def loss (Q : ℝ) (d : ℕ) : ℝ := (2 ^ d - 1) / Q ^ 160
private def growth (Q : ℝ) (d : ℕ) : ℝ := d * (1001 * log Q)

variable {n : ℕ} {Q : ℝ}

/-- Choose logarithmic search depth and bound total loss and width increment. -/
private lemma depth (f : Fan n) (q : 10000 ≤ Q) (hn : n ≤ Q) :
    ∃ d, f.Search ∅ d ∧ loss Q d ≤ 1 / Q ∧
      growth Q d ≤ 10000 * log Q ^ 2 ∧ Q + growth Q d ≤ Q ^ 4 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ n + 2 by omega)
    (show (1 : ℕ) < 2 by decide)
  let d := k + 1 + 1
  refine ⟨d, f.search _ hi.le, ?_⟩
  have pow_bd : (2 : ℝ) ^ d ≤ Q ^ 2 := by
    have : (2 : ℝ) ^ k ≤ n + 2 := by exact_mod_cast lo
    rw [pow_succ, pow_succ]
    nlinarith
  constructor
  · unfold loss
    rw [div_le_div_iff₀ (by positivity) q0, one_mul]
    calc
      _ ≤ Q ^ 2 * Q := by gcongr; linarith
      _ = Q ^ 3 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ q1 (by decide)
  have depth_bd : d ≤ 4 * log Q := by
    have l := log_le_log (by positivity) pow_bd
    rw [log_pow, log_pow] at l
    have : (d : ℝ) * (1 - (2 : ℝ)⁻¹) ≤ _ :=
      mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num))
        (by positivity)
    push_cast at l
    linarith
  have lp := log_nonneg q1
  have growth_bd : growth Q d ≤ 10000 * log Q ^ 2 := by
    calc
      _ ≤ 4 * log Q * (1001 * log Q) := by unfold growth; gcongr
      _ ≤ _ := by nlinarith
  refine ⟨growth_bd, ?_⟩
  calc
    _ ≤ Q + 10000 * log Q ^ 2 := by gcongr
    _ ≤ Q ^ 3 + Q * Q ^ 2 := by
      have q3 : Q ≤ Q ^ 3 := le_self_pow₀ q1 (by decide)
      have := log_le_self q0.le
      gcongr
    _ = 2 * Q ^ 3 := by ring
    _ ≤ Q ^ 4 := by rw [pow_succ' Q 3]; gcongr; linarith

/-! ## The recursive step -/

private def place (Q : ℝ) (U : Cell) (path : Finset Plane) : Cell :=
  U ⊔ path.sup (wall Q)

private lemma place_insert (Q : ℝ) (U : Cell) (path : Finset Plane) (v : Plane) :
    place Q U (insert v path) = place Q U path ⊔ wall Q v := by
  rw [place, place, Finset.sup_insert, sup_assoc, sup_comm (wall Q v)]

variable {K : Type} [Field K]

private lemma recursive (q : 10000 ≤ Q)
    (split : ∀ v : Plane, v ≠ 0 → Binary K Q (wall Q v) (wall Q (-v)))
    (U : Cell) (f : Fan n) {path : Finset Plane} {d : ℕ} (tree : f.Search path d)
    (S : State) (x : S.E → 𝓞 K) {h : ℝ} (h0 : 0 ≤ h)
    (cap : h + growth Q d ≤ Q ^ 4)
    (wx : ∀ e, WidthLE (x e) h)
    (hx : S.center.HoldsOn (place Q U path) x) :
    Can S (loss Q d) fun T g (y : T.E → Bin n → 𝓞 K) =>
      (∀ e, ∑ i, y e i = x (g e)) ∧
      (∀ i, T.center.HoldsOn (place Q U (f.sides i)) (fun e => y e i)) ∧
      ∀ e i, WidthLE (y e i) (h + growth Q d) := by
  have q0 : 0 < Q := by linarith
  have lp : 0 ≤ log Q := log_nonneg (by linarith)
  have gp (d : ℕ) : 0 ≤ growth Q d := by unfold growth; positivity
  induction tree generalizing S h with
  | @leaf path d i hi =>
    refine Can.pure (fun e j => if j = i then x e else 0) ?_ ?_
    · unfold loss
      exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
    intro T g
    dsimp only [Function.comp_def]
    refine ⟨by simp, ?_, ?_⟩
    · intro j
      by_cases eq : j = i
      · subst j
        simp only [↓reduceIte]
        exact (hx.pull g.map).subset
          (show place Q U (f.sides i) ≤ place Q U path from
            sup_le_sup le_rfl (Finset.sup_mono hi))
      · simp only [ite_eq_right eq]
        exact fun _ _ => View.holds_const ..
    · intro e j
      split
      · exact (wx _).mono (le_add_of_nonneg_right (gp _))
      · exact WidthLE.zero
  | @branch path d v hv _ _ plus minus =>
    -- Binary gate.
    have cur : h ≤ Q ^ 4 := (le_add_of_nonneg_right (gp _)).trans cap
    refine Can.bind (split v hv S _ x h0 cur wx hx) (loss Q d + loss Q d) ?_ ?_
    · exact le_of_eq (by unfold loss; rw [pow_succ]; ring)
    intro T a y hy
    have next0 : 0 ≤ h + 1000 * log Q := by positivity
    have step : h + 1000 * log Q + growth Q d + log 2 ≤ h + growth Q (d + 1) := by
      unfold growth
      push_cast
      linarith only [log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ Q by linarith)]
    have nextcap : h + 1000 * log Q + growth Q d ≤ Q ^ 4 :=
      (le_add_of_nonneg_right (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans (step.trans cap)
    -- Recurse on each child.
    obtain ⟨-, hh, hh', hw, hw'⟩ := hy T (.id T)
    have pair := (plus T (fun e => (y e).1) next0 nextcap hw (by
      rw [place_insert]; exact hh)).prod
      (minus T (fun e => (y e).2) next0 nextcap hw' (by
        rw [place_insert]; exact hh'))
    -- Add packets at no cost other than log width.
    refine pair.map (fun _ z i => z.1 i + z.2 i) ?_
    rintro N g z ⟨⟨sp, hp, wp⟩, ⟨sm, hm, wm⟩⟩
    refine ⟨?_, fun i => (hp i).map₂ (hm i) (· + ·), ?_⟩
    · intro e
      rw [Finset.sum_add_distrib, sp e, sm e]
      exact (hy N g).1 e
    · exact fun e i => ((wp e i).add_same (wm e i)).mono step

/-- Composition and final estimates reduce to availability of the binary
splits. -/
public theorem splitting_of_binary [NumberField K] (q : 10000 ≤ Q)
    (split : ∀ v : Plane, v ≠ 0 → Binary K Q (wall Q v) (wall Q (-v))) :
    Splitting K Q where
  split f hn := by
    refine ⟨fun i => (f.sides i).sup (wall Q), ?_, ?_⟩
    · intro i P h
      rw [mem_inside_iff] at h
      push Not at h
      obtain ⟨v, hv, hp⟩ := h
      exact (wall_support (by linarith : 1 ≤ Q) (f.side_ne_zero hv) hp).trans
        (Cell.support_mono (Finset.le_sup (f := wall Q) hv) P)
    · intro S U x h h0 hn' wx hx
      obtain ⟨d, tree, loss_bd, growth_bd, cap⟩ := depth f q hn
      refine ((recursive q split U f tree S x h0 (by linarith) wx (by
          simpa only [place, Finset.sup_empty, sup_bot_eq] using hx)).mono loss_bd).weaken ?_
      rintro T a y ⟨s, h, w⟩
      exact ⟨s, h, fun e i => (w e i).mono (by linarith)⟩
  gap := by
    intro S U x h h0 hn wx hx
    obtain ⟨v, hv, lo, hi⟩ := gap_tips Q
    refine (split v hv S U x h0 hn wx hx).weaken ?_
    rintro T g y ⟨s, ha, hb, w⟩
    exact ⟨s, ha.subset (sup_le_sup le_rfl lo), hb.subset (sup_le_sup le_rfl hi), w⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
