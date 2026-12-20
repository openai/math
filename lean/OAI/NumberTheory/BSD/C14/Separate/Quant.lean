module

public import OAI.NumberTheory.BSD.C14.Separate.Tests
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush
import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

/-!
# Rounding for price inputs

A deterministic choice commutes with gating. We also extend the price
movement bound with a neutral (not necessarily step) external summand.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR

variable {σ : Type*} {B : Bank σ} {V : Type*}

lemma to_d1 (B : Bank σ) (x y : B.X) : d1 x y ≤ dist x y := by
  simpa [B.rate_eq] using d1_le x y

-- Since our rounding is internal, use an unexposed `quant` definition
-- (using score grid on [-1,1]).

variable (u : Param)

private def grid : Levels :=
  (Levels.exists_fine (show (-1:ℝ) ≤ 1 by norm_num) (τ_pos u)).choose

private lemma grid_prop :
    (grid u).lo = -1 ∧ (grid u).hi = 1 ∧ (grid u).mesh ≤ τ u :=
  (Levels.exists_fine (show (-1:ℝ) ≤ 1 by norm_num) (τ_pos u)).choose_spec

def quant {X : Type*} [Flags X] (x : X) : X := (grid u).round x

lemma quant_act (g : Gate) (x : B.X) : quant u (B.act g x) = B.act g (quant u x) :=
  ((B.gate g).toPush.push_round (X := B.X) (Y := B.X) _ _).symm

private lemma step_round {x : B.X} {S} (hx : B.On S x) (hn : B.Neutral x) (g : Levels) :
    B.Step S (g.round x) :=
  ⟨hx.over.round g, hn.round g, (g.supports_round _).simple⟩

lemma step_quant {x : B.X} {S} (hx : B.On S x) (hn : B.Neutral x) :
    B.Step S (quant u x) := step_round hx hn _

lemma boxed_quant (x : B.X) : Boxed (quant u x) :=
  ((grid u).supports_round x).cap.mono (grid_prop u).1.ge (grid_prop u).2.1.le

lemma Boxed.quant_le {x : B.X} (hx : Boxed x) : quant u x ≤ x :=
  (grid u).round_le <| by rw [(grid_prop u).1]; exact hx.1

lemma Boxed.le_quant {x : B.X} (hx : Boxed x) : x ≤ shift (quant u x) (τ u) := by
  refine le_trans ?_ (shift_le_shift le_rfl (grid_prop u).2.2)
  exact (grid u).le_shift_round (by rw [(grid_prop u).2.1]; exact hx.2)

lemma Boxed.dist_quant {x : B.X} (hx : Boxed x) : dist (quant u x) x ≤ τ u := by
  apply (dist_mono_left (hx.quant_le u) (hx.le_quant u)).trans
  rw [dist_comm, dist_to_shift, abs_of_pos (τ_pos u), B.rate_eq]
  simp

lemma Boxed.quant_len {x : B.X} (hx : Boxed x) (h : len x = 0) :
    -τ u ≤ len (quant u x) ∧ len (quant u x) ≤ 0 := by
  have m := len_mono (hx.le_quant u)
  rw [h, len_shift, B.rate_eq] at m
  exact ⟨by linarith only [m], (len_mono (hx.quant_le u)).trans_eq h⟩

lemma move_cadd_le (g : Gate) (x y e f : B.X) :
    move B g (cadd x e) ≤ move B g (cadd y f) + 2 * (dist x y + dist e f) := by
  refine (move_le B g (cadd x e) (cadd y f)).trans ?_
  gcongr
  exact (to_d1 ..).trans (dist_cadd_le ..)

open Filter

lemma Market.move_external (M : Market B V)
    {I J : Finset ℕ} {p : V → B.X} (hp : Input B I p)
    (hd : Disjoint I J) {x : B.X} (hx : B.On (bits J) x) (hn : B.Neutral x)
    {g : Gate} (hg : g.On (↑(I ∪ J : Finset ℕ)))
    {m : ℝ} (h : ∀ v, move B g (cadd (p v) x) ≤ m) :
    move B g (cadd (M.price I p) x) ≤ 2 * m := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn'⟩ := ((Metric.tendsto_nhds.mp (Levels.tendsto_round_approx x))
    (ε/10) (by positivity)).exists
  let y := (Levels.approx n).round x
  change dist y x < _ at hn'
  have hy := step_round hx hn (Levels.approx n)
  have h' : move B g (cadd (M.price I p) y) ≤ 2 * (m + 2 * (ε/10)) := by
    have hi : Input B (I ∪ J) (fun v => cadd (p v) y) :=
      fun v => ((hp.mono Finset.subset_union_left) v).cadd
        (hy.mono (bits_mono Finset.subset_union_right))
    rw [← M.external hp hd hy, move, ← M.act hi hg]
    refine M.d1_bound hi (hi.act hg) fun v => ?_
    apply (move_cadd_le g (p v) (p v) y x).trans
    rw [dist_self]; linarith only [h v, hn']
  apply (move_cadd_le g (M.price I p) (M.price I p) x y).trans
  rw [dist_self, dist_comm]
  linarith only [h', hn', hε]

end OAI.NumberTheory.BSD.C14.Separate
