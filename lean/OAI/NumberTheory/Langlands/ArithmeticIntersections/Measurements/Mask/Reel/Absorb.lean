module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Net
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Win
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.StageState

/-!
Multiplication bound when already satisfying the goal. In particular, approximate idempotence of the net price.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Reel

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {rte : Wind.Route} {c : ℕ → LocalScene p N}
variable (X : Reel r t a rte c)
open Wind

def net : ∀ k, Probe (c k).D.data L := fun k => (X.x k).net

abbrev plain (L : Type) [Finite L] (c : ℕ → LocalScene p N) : Stage p N (.fixed L) :=
  ⟨mix,id,tendsto_id.mono_left tail_mix,c,fun _ => 1⟩

variable [Engine] [Nontrivial N] [ProfileAPI] [Nonempty J]

variable {D : Stage p N (.fixed L)}

lemma absorb (X : Reel r t a rte D.c) (hu : D.U = mix) {w : World D} (h : Goal r t a w) :
    let P k := total (D.c k) (D.bg k) (w.k k) .one
    Probe.WeakLE D.U (P * X.net) (P * fun k => (r.index a (D.c k) L).val) := by
  choose y hy using fun k => (X.x k).fresh_copy (w.k k)
  let Y : Reel r t a rte D.c := ⟨y⟩
  let v : World D := {
    k := fun k => (w.k k).union ((y k).station 0)
    good := w.good.mono fun k hk => hk.union ((y k).station_good 0) (hy k).compat
  }
  have hs : Y.station D 0 ≤ v := .of_forall fun k => (hy k).compat.sub_union_right
  have hw : w ≤ v := .of_forall fun _ => Kit.sub_union_left
  intro P b hb
  filter_upwards [Y.afford hu hs (h.extend X.hr hw) _ (lt_add_of_pos_right _ hb),w.good]
    with k hc hg
  change _ * (X.x k).net ≤ _
  rw [(X.x k).net_eq (y k)]
  exact (hy k).payoff hg hc

lemma net_mul : Probe.WeakLE mix (X.net * X.net) X.net := by
  have hg := X.win (D := plain L c) rfl
  have hp := (X.absorb rfl hg).shift (fun k => -(X.x k).fare)
  intro b hb
  filter_upwards [hp b hb] with k hk
  change ((total (c k) 1 (X.x k).kit .one * _).shift _) ≤
      (((total (c k) 1 (X.x k).kit .one * (r.index a (c k) L).val).shift _).shift _) at hk
  rw [total_one_bg, ← Probe.shift_mul, ← Probe.shift_mul (y := (r.index a (c k) L).val),
    ← Run.net, Run.net_index] at hk
  exact hk

variable {S : ∀ k, State (c k).D.data L}

lemma net_le (hs : ∀ k, r.index a (c k) L ≤ S k)
    (hg : Goal r t a (⊥ : World (stateStage tail_mix c S))) :
    Probe.WeakLE mix X.net (fun k => (S k).val) := by
  intro b hb
  filter_upwards [X.absorb rfl hg b hb] with k hk
  change total _ (S k).val Kit.empty .one * X.net k ≤
    (total _ (S k).val Kit.empty .one * _).shift _ at hk
  rw [total_empty_one] at hk
  refine le_trans (le_mul_of_one_le_left' (S k).one_le) (hk.trans (Probe.shift_mono ?_ le_rfl))
  exact State.val_mono (sup_le le_rfl (hs k))

end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
