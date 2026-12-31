module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedback.Recovery
import OAI.Analysis.AsymptoticField.KSet

/-!
# GL feedback

First stabilize the restored clamp with the fields eliminated.

Operators act on `v=(x,u)`, the weighted clamp and actuator, and the law reads
`info v = (Y v, z u)` (`z` is the lag). Restoring the clamp means
`F v = 0`, where

```
F = fst - X = G - embed Q z,
```

`G` is close to `fst` and `Q` is close to `snd`. Over large lags this system
can be very unstable even with zero actuation: `embed` can be expensive.

By strict delay and weak observation, `Y = Y⁺ z` and `m Y⁺` is close to `X`. Put
`N = id + inl (m Y⁺ - X)`. If `F v=0` then we can decode `z v`
exactly: `z v = N⁻¹ diag(m,id) (info v)`. Aim to keep the next-step extraction
forecast `Q v` zero, so solve for `v` using

```
(G,Q) v = (embed Q (decoded z v), 0)
```

and issue its actuator component. The target evolution
`B := (G,Q)⁻¹ inl embed Q` is square-zero! And `G(id - B z) = F`.

`factor` verifies stability directly. Differences between true and decoded
`z v` depend only on the residual `F v` and can therefore be removed by a row
operation. The remaining closed system is equivalent to `id - B z`.

All operations are on bounded histories, preserving exponential decay and
window NI. Thus we can truncate the resulting law.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.DelayedFeedback

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastGL
open Real (exp)
open CausalAutonomousOperators

variable [Scale] {S : Setup}

abbrev Setup.Info (S : Setup) := S.Y × S.U

/-- Apply the recovery map to readings and pass through own-actuator history. -/
def augment (m : S.Y →L[𝓡] S.X) : CausalAutonomousOperators S.Info S.V :=
  pair (lift m ∘ᴴ fst) snd

namespace Plant

variable (P : Plant S) (T : Sensor S) (m : S.Y →L[𝓡] S.X)

/-- Information available to the controller. -/
def info : CausalAutonomousOperators S.V S.Info := pair (P.Y T) (snd ∘ᴴ delay)

/-- Restoring the clamp. -/
def F : CausalAutonomousOperators S.V S.X := fst - P.X

/-- Reduced closed-loop residual map. -/
def reduced (L : CausalAutonomousOperators S.Info S.U) : CausalAutonomousOperators S.V S.V :=
  pair P.F (snd - L ∘ᴴ P.info T)

lemma reduced_sub (L L' : CausalAutonomousOperators S.Info S.U) :
    P.reduced T L - P.reduced T L' = pair 0 ((L' - L) ∘ᴴ P.info T) := by
  rw [reduced, reduced, pair_sub_pair, sub_self, sub_comp, sub_sub_sub_cancel_left]

/-- Instantaneous part of `F`. -/
def G : CausalAutonomousOperators S.V S.X := fst - lift (P.X.gain .now)

/-- Forecast of next-step extraction, omitting instantaneous component. -/
def Q : CausalAutonomousOperators S.V S.U := P.H.past

lemma F_split : P.F = P.G - lift P.embed ∘ᴴ P.Q ∘ᴴ delay := by
  rw [F, G, X, Q, gain_comp, gain_lift, lift_comp, sub_sub, ← comp_add, CausalAutonomousOperators.split]

def N : CausalAutonomousOperators S.V S.V := 1 + inl ∘ᴴ P.err T m

/-- Try to recover `z v`. -/
def decode : CausalAutonomousOperators S.Info S.V := (P.N T m).inv ∘ᴴ augment m

/-- Target evolution, square-zero. -/
def B : CausalAutonomousOperators S.V S.V := (pair P.G P.Q).inv ∘ᴴ inl ∘ᴴ lift P.embed ∘ᴴ P.Q

/-- Issue the actuator component of the prediction from `B`. -/
def controller : CausalAutonomousOperators S.Info S.U := snd ∘ᴴ P.B ∘ᴴ P.decode T m

/-- Coupling for the row operation in `factor`. -/
def K : CausalAutonomousOperators S.X S.U := snd ∘ᴴ P.B ∘ᴴ (P.N T m).inv ∘ᴴ inl ∘ᴴ delay

end Plant

variable {g : Params} {P : Plant S} {T : Sensor S} {m : S.Y →L[𝓡] S.X}

/-! ## Target evolution -/

namespace Open

variable (h : Open g P T)
include h

lemma now_Y : (P.Y T).gain .now = 0 :=
  norm_le_zero_iff.mp (copNorm_le_of_unit le_rfl fun x hx => norm_le_zero_iff.mpr
    (h.immediate_gain x hx.le).1)

lemma now_X : ‖P.X.gain .now‖ ≤ exp (-g.a) :=
  copNorm_le_of_unit (Real.exp_pos _).le fun x hx => (h.immediate_gain x hx.le).2

lemma cost_info : (P.info T).Cost (g.fast S.W) (2 * g.B) :=
  h.cost_Y.pair ((cost_delay.post cost_snd).mono
    ((g.fast_le _).trans (by linarith only [g.B_pos])))

lemma close_G : (P.G - fst).Cost (g.mid S.W) (-(g.a / 2)) := by
  rw [Plant.G, sub_right_comm, sub_self, zero_sub]
  exact (cost_lift h.now_X).neg.mono (by linarith only [g.a_pos])

lemma close_Q : (P.Q - snd).Cost (g.mid S.W) (-(g.a / 2)) := by
  simpa only [past_sub, past_comp_delay, Plant.Q] using
    h.clamp.some.actuated.past.rate (g.mid_fast _)

lemma cost_Q : P.Q.Cost (g.mid S.W) 0 := by
  simpa only [sub_add_cancel] using
    (h.close_Q.mono (by linarith only [g.a_pos] : -(g.a / 2) ≤ 0)).add cost_snd

lemma stable_pair {p : CausalAutonomousOperators S.V S.U} (hp : (p - snd).Cost (g.mid S.W) (-(g.a / 2))) :
    (pair P.G p).Stable (g.mid S.W) 0 := by
  refine stable_near_one ?_ (neg_lt_zero.mpr (half_pos g.a_pos))
  rw [← pair_self, pair_sub_pair]
  exact h.close_G.pair hp

lemma stable_GQ : (pair P.G P.Q).Stable (g.mid S.W) 0 := h.stable_pair h.close_Q

lemma cost_B : P.B.Cost (g.mid S.W) g.B :=
  (((cost_lift h.clamp.some.embed_bound).pre h.cost_Q).post cost_inl).post h.stable_GQ.cost

lemma regular_B : P.B.Regular := by
  obtain ⟨c⟩ := h.clamp
  have hG : P.G.Regular := regular_fst.sub (regular_lift c.regular_X.now)
  have hQ : P.Q.Regular := c.regular_H.past
  exact ((hG.pair hQ).inv h.stable_GQ).comp (regular_inl.comp ((regular_lift c.embed_ni).comp hQ))

lemma B_rows : P.G ∘ᴴ P.B = lift P.embed ∘ᴴ P.Q ∧ P.Q ∘ᴴ P.B = 0 := by
  have e : pair (P.G ∘ᴴ P.B) (P.Q ∘ᴴ P.B) = pair (lift P.embed ∘ᴴ P.Q) 0 := by
    rw [← pair_comp, Plant.B, ← assoc, h.stable_GQ.right, one_comp, inl, pair_comp,
      one_comp, zero_comp]
  exact ⟨by rw [← fst_pair (P.G ∘ᴴ P.B) (P.Q ∘ᴴ P.B), e, fst_pair],
    by rw [← snd_pair (P.G ∘ᴴ P.B) (P.Q ∘ᴴ P.B), e, snd_pair]⟩

lemma G_step : P.G ∘ᴴ (1 - P.B ∘ᴴ delay) = P.F := by
  rw [comp_sub, comp_one, ← assoc, h.B_rows.1, assoc, P.F_split]

lemma B_sq : P.B ∘ᴴ P.B = 0 := by
  conv => lhs; arg 1; rw [Plant.B]
  simp only [assoc, h.B_rows.2, comp_zero]

lemma stable_step :
    (1 - P.B ∘ᴴ delay).Stable (g.mid S.W) (2 * g.B) := by
  have hc : (P.B ∘ᴴ delay).Cost (g.mid S.W) (2 * g.B) := by
    rw [two_mul]
    exact h.cost_B.comp (cost_delay.mono ((g.mid_fast _).trans (g.fast_le _)))
  refine (stable_of_sq_zero ?_ hc).1.mono (max_le (by linarith only [g.B_pos]) le_rfl)
  rw [assoc, ← assoc delay, delay_comm P.B, assoc P.B, ← assoc P.B P.B, h.B_sq, zero_comp]

/-! ## Closing the loop -/

lemma augment_info (m : S.Y →L[𝓡] S.X) :
    augment m ∘ᴴ P.info T = (P.N T m - inl ∘ᴴ P.F) ∘ᴴ delay := by
  have e : P.N T m - inl ∘ᴴ P.F = pair (lift m ∘ᴴ (P.Y T).past) snd := by
    rw [Plant.N, add_sub_assoc, ← comp_sub, Plant.err, Plant.F,
      sub_sub_sub_cancel_right, ← pair_self, inl, pair_comp, one_comp, zero_comp,
      pair_add_pair, add_sub_cancel, add_zero]
  rw [augment, Plant.info, e, pair_comp, pair_comp, assoc, fst_pair, snd_pair, assoc,
    past_delay_of_gain_now h.now_Y]

end Open

namespace Estimate

variable (e : Estimate g P T m)
include e

lemma stable_N : (P.N T m).Stable (g.mid S.W) 0 := by
  obtain ⟨a, ha, h⟩ := e.err
  refine stable_near_one ?_ ha
  rw [Plant.N, add_sub_cancel_left]
  exact h.post cost_inl

lemma cost_decode : (P.decode T m).Cost (g.mid S.W) g.D :=
  (((cost_lift e.bound).pre cost_fst).pair (cost_snd.mono g.D_pos.le)).post e.stable_N.cost

variable (h : Open g P T)
include h

lemma regular_decode : (P.decode T m).Regular := by
  have ha : (augment m).Regular := ((regular_lift e.ni).comp regular_fst).pair regular_snd
  have he : (P.err T m).Regular :=
    ((regular_lift e.ni).comp h.regular_Y.past).sub h.clamp.some.regular_X
  exact ((regular_one.add (regular_inl.comp he)).inv e.stable_N).comp ha

lemma cost_controller : (P.controller T m).Cost (g.mid S.W) (g.B + g.D) :=
  (h.cost_B.comp e.cost_decode).post cost_snd

lemma regular_controller : (P.controller T m).Regular :=
  regular_snd.comp (h.regular_B.comp (e.regular_decode h))

lemma decode_info :
    P.decode T m ∘ᴴ P.info T =
      delay - (P.N T m).inv ∘ᴴ inl ∘ᴴ delay ∘ᴴ P.F := by
  rw [Plant.decode, assoc, h.augment_info, sub_comp, comp_sub,
    ← assoc, e.stable_N.left, one_comp, assoc, delay_comm P.F]

lemma controller_info :
    P.controller T m ∘ᴴ P.info T =
      snd ∘ᴴ P.B ∘ᴴ delay - P.K T m ∘ᴴ P.F := by
  simp only [Plant.controller, assoc, e.decode_info h, comp_sub, Plant.K]

lemma cost_K : (P.K T m).Cost (g.mid S.W) (2 * g.B) := by
  rw [two_mul]
  have hi : (inl ∘ᴴ delay : CausalAutonomousOperators S.X S.V).Cost (g.mid S.W) g.B :=
    (cost_delay.mono ((g.mid_fast _).trans (g.fast_le _))).post cost_inl
  exact (h.cost_B.comp (hi.post e.stable_N.cost)).post cost_snd

/-- Factorization of the reduced closed system with untruncated law. -/
lemma factor :
    P.reduced T (P.controller T m) =
      (1 + inr ∘ᴴ P.K T m ∘ᴴ fst) ∘ᴴ pair P.G snd ∘ᴴ (1 - P.B ∘ᴴ delay) := by
  rw [Plant.reduced, e.controller_info h, pair_comp, h.G_step, add_comp, one_comp, assoc, assoc,
    fst_pair, inr, pair_comp, zero_comp, one_comp, pair_add_pair, add_zero, comp_sub, comp_one,
    sub_sub_eq_add_sub, add_sub_right_comm]

lemma stable_reduced :
    (P.reduced T (P.controller T m)).Stable (g.mid S.W) (4 * g.B) := by
  have hk : (inr ∘ᴴ P.K T m ∘ᴴ fst : CausalAutonomousOperators S.V S.V).Cost (g.mid S.W) (2 * g.B) :=
    ((e.cost_K h).pre cost_fst).post cost_inr
  rw [e.factor h]
  refine ((stable_of_sq_zero ?_ hk).2.comp ((h.stable_pair ?_).comp h.stable_step)).mono ?_
  · rw [assoc, assoc, ← assoc fst, fst_inr, zero_comp, comp_zero, comp_zero]
  · rw [sub_self]; exact cost_zero
  · rw [max_eq_right (by linarith only [g.B_pos])]
    exact le_of_eq (by ring)

end Estimate

/-! ## Truncation -/

lemma Open.stable_cut (h : Open g P T) {L : CausalAutonomousOperators S.Info S.U}
    (hc : L.Cost (g.mid S.W) (g.B + g.D))
    (hs : (P.reduced T L).Stable (g.mid S.W) (4 * g.B)) :
    (P.reduced T (L.cut (g.depth S.W))).Stable (g.last S.W) (4 * g.B) := by
  let d := g.depth S.W
  have he : (L - L.cut d).Cost (g.last S.W) (-(100 * g.D)) :=
    (hc.tail (g.last_mid _) d).mono (by
      unfold d
      linarith only [g.depth_tail S.W, g.D_ge, g.D_pos])
  have hz : (P.reduced T (L.cut d) - P.reduced T L).Cost (g.last S.W) (-(100 * g.D) + 2 * g.B) := by
    rw [P.reduced_sub]
    exact cost_zero.pair (he.comp (h.cost_info.rate (g.last_fast _)))
  exact (hs.rate (g.last_mid _)).perturb hz (by linarith only [g.D_ge, g.D_pos])

/-- The reduced guarantee for an implemented law. -/
structure Works (g : Params) (P : Plant S) (T : Sensor S) (L : CausalAutonomousOperators S.Info S.U) : Prop where
  cost : L.Cost (g.last S.W) (g.B + g.D)
  reduced : (P.reduced T L).Stable (g.last S.W) (4 * g.B)

lemma Works.transfer {Q : Plant S} {U : Sensor S} {L : CausalAutonomousOperators S.Info S.U}
    (w : Works g P T L) (h : Open g P T) (k : Open g Q U) (s : Same P T Q U) :
    Works g Q U L := by
  refine ⟨w.cost, ?_⟩
  have e : P.reduced T L = Q.reduced U L := by
    unfold Plant.reduced Plant.F Plant.info
    rw [(s.eq h k).1, (s.eq h k).2]
  rw [← e]
  exact w.reduced

lemma Open.synthesize_reduced (h : Open g P T) (ho : Observe g P T) :
    ∃ L : Law S (g.depth S.W), Allowed g L ∧ Works g P T (ofWindow L) := by
  obtain ⟨m, e⟩ := h.estimate ho
  have hc := e.cost_controller h
  let d := g.depth S.W
  refine ⟨_, ⟨?_, (e.regular_controller h).window d⟩, (hc.cut d).rate (g.last_mid _),
    h.stable_cut hc (e.stable_reduced h)⟩
  exact (hc.norm_window d).trans (Real.exp_le_exp.mpr (by
    unfold Params.cost
    linarith only [g.D_ge, g.D_pos]))

/-! ## Restoring the field -/

abbrev Setup.Joint (S : Setup) := S.V × S.Z

namespace Plant

variable (P : Plant S) (T : Sensor S) (L : CausalAutonomousOperators S.Info S.U)

/-- Read-back of clamp and controlled actuation on arbitrary histories
(before eliminating the field). -/
def R : CausalAutonomousOperators S.Joint S.V :=
  pair (lift P.embed ∘ᴴ lift P.pull ∘ᴴ snd)
    (L ∘ᴴ pair (lift (tap T) ∘ᴴ snd) ((snd ∘ᴴ delay) ∘ᴴ fst))

/-- Open residual on joint variables. -/
def base : CausalAutonomousOperators S.Joint S.Joint :=
  pair fst (P.A ∘ᴴ snd - P.drive ∘ᴴ fst)

/-- Full closed residual on joint variables. -/
def full : CausalAutonomousOperators S.Joint S.Joint :=
  P.base - inl ∘ᴴ P.R T L

lemma reduction : 1 - P.R T L ∘ᴴ pair 1 P.rsp = P.reduced T L := by
  rw [R, pair_comp, assoc, assoc, assoc, pair_comp, assoc, assoc, snd_pair,
    fst_pair, comp_one, ← pair_self, pair_sub_pair]
  rfl

end Plant

lemma Clamp.base_image (c : Clamp g P) : P.base ∘ᴴ pair 1 P.rsp = inl := by
  rw [Plant.base, pair_comp, sub_comp, assoc, assoc, fst_pair, snd_pair, comp_one,
    c.rsp_eq, sub_self, inl]

lemma Clamp.stable_base (c : Clamp g P) : P.base.Stable (g.fast S.W) (2 * g.B + g.B) := by
  have hd : (snd + P.drive ∘ᴴ fst).Cost (g.fast S.W) g.B :=
    (cost_snd.mono g.B_pos.le).add (c.cost_drive.pre cost_fst)
  have hb : 0 ≤ 2 * g.B + g.B := by linarith only [g.B_pos]
  unfold Plant.base
  refine stable_of ?_ ?_ ((cost_fst.mono hb).pair (c.stable.cost.comp hd))
  · rw [pair_comp, assoc, add_comp, fst_pair, snd_pair, assoc, fst_pair,
      sub_add_cancel, ← assoc, c.stable.left, one_comp, pair_self]
  · rw [pair_comp, sub_comp, assoc, assoc, fst_pair, snd_pair,
      ← assoc, c.stable.right, one_comp, add_sub_cancel_right, pair_self]

lemma Clamp.base_inv (c : Clamp g P) : P.base.inv ∘ᴴ inl = pair 1 P.rsp := by
  rw [← c.base_image, ← assoc, c.stable_base.left, one_comp]

namespace Works

variable {L : CausalAutonomousOperators S.Info S.U} (w : Works g P T L) (h : Open g P T)
include w h

lemma cost_R : (P.R T L).Cost (g.last S.W) (g.B + g.D + g.B) := by
  obtain ⟨c⟩ := h.clamp
  refine Cost.pair ?_ (w.cost.comp (Cost.pair ?_ ?_))
  · exact ((cost_lift c.embed_bound).comp ((cost_lift c.pull_bound).pre cost_snd)).mono
      (by linarith only [g.D_pos])
  · exact (cost_lift h.tap_bound).pre cost_snd
  · exact ((cost_delay.post cost_snd).pre cost_fst).mono
      ((g.last_fast _).trans (g.fast_le _))

/-- A causal inverse on bounded histories, itself exponentially decaying. -/
lemma stable_full : (P.full T L).Stable (g.last S.W) g.cost := by
  obtain ⟨c⟩ := h.clamp
  have hr : (1 - P.R T L ∘ᴴ P.base.inv ∘ᴴ inl).Stable (g.last S.W) (4 * g.B) := by
    rw [c.base_inv, P.reduction]
    exact w.reduced
  refine (feedback (c.stable_base.rate (g.last_fast _)) cost_inl (w.cost_R h) hr).mono ?_
  rw [← max_add_add_left]
  unfold Params.cost
  exact max_le (by linarith only [g.D_ge, g.D_pos]) (by linarith only [g.D_ge, g.D_pos])

end Works

section

variable {d : ℕ} (P : Plant S) (T : Sensor S) (L : Law S d)

lemma Plant.base_cur (w : Hist S.Joint) :
    P.base.cur w = ((w 0).1,
      (w 0).2 - P.epoch (fun t => (w t).1) (fun t => (w t).2)) := by
  have hv (i) : fst.run w i = (w i).1 := run_lift ..
  have hz (i) : snd.run w i = (w i).2 := run_lift ..
  have e := P.supply (fst.run w) (snd.run w)
  simp_rw [hv, hz] at e
  simp only [Plant.base, Plant.A, cur_pair, cur_fst, cur_sub, sub_apply, cur_comp, cur_one,
    hz, ← e, sub_add_eq_sub_sub_swap]

lemma Plant.R_cur (w : Hist S.Joint) :
    (P.R T (ofWindow L)).cur w =
      (P.embed (P.pull (w 0).2), L fun t => (tap T (w t).2, (w (t.val + 1)).1.2)) := by
  apply Prod.ext
  · rfl
  · change L (fun t => (tap T (w (0 + t.val)).2, (w (0 + 1 + t.val)).1.2)) = _
    simp only [Nat.zero_add, Nat.add_comm 1]

/-- Identification of the joint residual map. -/
lemma Plant.full_run (w : Hist S.Joint) (i : ℕ) :
    (P.full T (ofWindow L)).run w i =
      (((w i).1.1 - P.embed (P.pull (w i).2),
        (w i).1.2 - L fun t => (tap T (w (i + t.val)).2, (w (i + t.val + 1)).1.2)),
       (w i).2 - P.epoch (fun t => (w (i + t.val)).1) (fun t => (w (i + t.val)).2)) := by
  rw [run_apply, Plant.full, inl, pair_comp, one_comp, zero_comp, cur_sub, sub_apply,
    P.base_cur, cur_pair, P.R_cur, cur_zero, zero_apply,
    Prod.mk_sub_mk, sub_zero]
  simp only [Hist.drop_apply, Nat.add_comm _ i, Nat.add_assoc]
  rfl

end

end StableCascade.DelayedFeedback

end

end OAI.MathematicalPhysics.NavierStokes
