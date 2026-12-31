module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement
import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedback.Clamped
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Instant test and perturbation for the GL criteria

To establish the immediate response criterion of `Open`, it suffices to
check it on the **iterates** from zero. Moreover the quantitative (as
opposed to exact vanishing) part can be checked for a plant extremely
close in dynamics, if the ports for clamp readback are the same. For this
type of perturbation the same auxiliary balls work.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.DelayedFeedback

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastGL
open Real (exp)

variable [Scale] {S : Setup}

/-- Instantaneous assembly: row at each slot with zero past. -/
def instantRow (v : S.V) (z : S.Z) (i : S.Age) : S.V × S.Z :=
  (if i = 0 then v else 0, ZPort.take i (fun j => if j = 0 then z else 0))

namespace instantRow
variable (v : S.V) (z : S.Z) (i : S.Age)

lemma fst : (instantRow v z i).1 = if i = 0 then v else 0 := rfl

lemma b : (instantRow v z i).2.2.2 = if i = 0 then z.2.2 else 0 := by
  change (if i = 0 then z else 0).2.2 = _
  split <;> rfl

private lemma cut (t : ℕ) {X : Type} [Zero X] (f : S.Z → X) (h : f 0 = 0) :
    (if t ≤ i.val then f (if ZPort.lag i t = 0 then z else 0) else 0) =
    if i.val = t then f z else 0 := by
  split
  · simp only [show ZPort.lag i t = 0 ↔ i.val = t by
      rw [← Fin.val_eq_val]; change i.val - t = 0 ↔ _; omega]
    split
    · rfl
    · exact h
  · rw [ite_eq_right (by omega)]

lemma k (a : S.Edge) : (instantRow v z i).2.1 a = if i.val = a.val then z.1 a else 0 :=
  cut z i a.val (fun z => z.1 a) rfl

lemma j (a : S.Edge) : (instantRow v z i).2.2.1 a = if i.val = a.val + 1 then z.2.1 a else 0 :=
  cut z i (a.val + 1) (fun z => z.2.1 a) rfl

end instantRow

namespace Plant
variable (P : Plant S) (v v' : S.V) (z z' : S.Z)

lemma instant_sub :
    P.instant (v - v') (z - z') = P.instant v z - P.instant v' z' := by
  have supply (v : S.V) (z : S.Z) :
      P.instant v z = P.drive.gain .now v + P.loop.gain .now z := by
    simp only [CausalAutonomousOperators.gain_apply, P.supply, instant, CausalAutonomousOperators.Mode.input, Hist.spike_apply,
      Fin.val_eq_zero_iff]
  rw [supply, supply, supply, map_sub, map_sub, sub_add_sub_comm]

lemma instant_k (a : S.Edge) :
    (P.instant v z).1 a = (P.dyn (instantRow v z a.succ)).1 a :=
  rfl

lemma instant_j (a : S.Edge) :
    (P.instant v z).2.1 a = (P.dyn (instantRow v z a.castSucc)).2.1 a :=
  rfl

lemma instant_b :
    (P.instant v z).2.2 = (P.dyn (instantRow v z 1)).2.2 :=
  rfl

/-- Instantaneous iteration from zero at fixed current input `v`. -/
def rounds (n : ℕ) : S.Z := (P.instant v)^[n] 0

lemma rounds_zero : P.rounds v 0 = 0 := rfl

lemma rounds_succ (n : ℕ) : P.rounds v (n + 1) = P.instant v (P.rounds v n) :=
  Function.iterate_succ_apply' ..

lemma rounds_invariant (I : S.Z → Prop) (base : I 0)
    (step : ∀ z, I z → I (P.instant v z)) (n : ℕ) : I (P.rounds v n) :=
  have h : Set.MapsTo (P.instant v) {z | I z} {z | I z} := step
  h.iterate n base

end Plant

variable {g : Params} {P Q : Plant S} {v : S.V} {z : S.Z}
variable (c : Clamp g P)

namespace Clamp

lemma instantRow_input {t : ℝ} (hv : ‖v‖ ≤ exp t) (hz : c.w.mem t z) (i : S.Age) :
    ‖(instantRow v z i).1‖ ≤ exp t ∧ c.w.mem t (instantRow v z i).2 := by
  constructor
  · rw [instantRow.fst]
    split
    · exact hv
    · rw [norm_zero]; exact (Real.exp_pos _).le
  · dsimp only [instantRow]
    apply c.mem_take
    intro j
    split
    · exact hz
    · exact c.mem_zero _

lemma instant {t : ℝ} (hv : ‖v‖ ≤ exp t) (hz : c.w.mem t z) :
    c.w.mem (t - g.a) (P.instant v z) :=
  c.mem_give fun i => c.contract (c.instantRow_input hv hz i).1 (c.instantRow_input hv hz i).2

lemma rounds_ball (hv : ‖v‖ ≤ 1) (n : ℕ) : c.ball (P.rounds v n) := by
  refine P.rounds_invariant v _ c.zero (fun z ih => ?_) n
  exact c.mono (sub_le_self 0 g.a_pos.le) (c.instant (by rwa [Real.exp_zero]) ih)

include c in
lemma of_rounds {s : Set S.Z} (hc : IsClosed s) (hr : ∀ n, P.rounds v n ∈ s)
    (hz : z = P.instant v z) : z ∈ s := by
  refine c.approximate hc (fun t => ∃ n, c.w.mem t (z - P.rounds v n))
    ⟨_, 0, c.coarse le_rfl⟩ ?_ ?_
  · rintro t ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [P.rounds_succ, hz, ← P.instant_sub]
    exact c.instant (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le) hn
  · rintro t ⟨n, hn⟩
    exact ⟨_, hr n, hn⟩

end Clamp

/-- Small perturbation of supply dynamics preserving the readback. -/
structure Perturb (g : Params) (P Q : Plant S) : Prop where
  close : ‖Q.dyn - P.dyn‖ ≤ exp (-10 * g.B)
  extract : Q.extract = P.extract
  embed : Q.embed = P.embed
  ni : NearlyInternal Q.dyn
  causal : Q.Causal

variable (p : Perturb g P Q)

lemma Perturb.pull (p : Perturb g P Q) : Q.pull = P.pull := by
  unfold Plant.pull; rw [p.extract]

namespace Clamp

include p

lemma drift_mem {t : ℝ} (hv : ‖v‖ ≤ exp t) (hz : c.w.mem t z) :
    c.w.mem (t - 8 * g.B) (Q.dyn (v, z) - P.dyn (v, z)) := by
  apply c.inner
  rw [← sub_apply]
  trop [hv, c.outer hz, p.close, lin% g.B_pos]

include c in
lemma near_actuate {t : ℝ} (hv : ‖v‖ ≤ exp t) (hz : c.w.mem t z) :
    ‖Q.pull (Q.dyn (v, z)) - v.2‖ ≤ exp (t - g.a) := by
  rw [p.pull]
  refine um_pass ?_ (c.actuate hv hz)
  rw [sub_sub_sub_cancel_right, ← map_sub]
  trop [c.outer (c.drift_mem p hv hz), c.pull_bound, lin% g.a_le, lin% g.B_pos]

include c in
lemma near_norm : ‖Q.dyn‖ ≤ exp g.B :=
  Q.dyn.opNorm_le_bound (Real.exp_pos _).le fun x => um_pass
    ((Q.dyn - P.dyn).le_of_opNorm_le (p.close.trans (by trop [lin% g.B_pos])) x)
    (P.dyn.le_of_opNorm_le c.dyn_bound x)

/-- Clamp with same weights. -/
def near : Clamp g Q := { c with
  dyn_bound := c.near_norm p
  embed_bound := p.embed.symm ▸ c.embed_bound
  extract_bound := p.extract.symm ▸ c.extract_bound
  dyn_ni := p.ni
  embed_ni := p.embed.symm ▸ c.embed_ni
  extract_ni := p.extract.symm ▸ c.extract_ni
  causal := p.causal
  contract {t v z} hv hz := by
    rw [← sub_add_cancel (Q.dyn (v, z)) (P.dyn (v, z))]
    exact c.add (c.mono (by linarith only [g.a_le, g.B_pos]) (c.drift_mem p hv hz))
      (c.contract hv hz)
  actuate := c.near_actuate p }

lemma instant_drift (hv : ‖v‖ ≤ 1) (hz : c.ball z) :
    c.w.mem (0 - 8 * g.B) (Q.instant v z - P.instant v z) :=
  c.mem_give (f := fun i => Q.dyn (instantRow v z i) - P.dyn (instantRow v z i)) fun i =>
    let h := c.instantRow_input (by rwa [Real.exp_zero]) hz i
    c.drift_mem p h.1 h.2

lemma near_rounds (hv : ‖v‖ ≤ 1) (n : ℕ) :
    c.w.mem (0 - 8 * g.B) (Q.rounds v n - P.rounds v n) := by
  induction n with
  | zero =>
    rw [Q.rounds_zero, P.rounds_zero, sub_self]
    exact c.mem_zero _
  | succ n ih =>
    rw [Q.rounds_succ, P.rounds_succ, ← sub_add_sub_cancel _ (Q.instant v (P.rounds v n))]
    refine c.add ?_ (c.instant_drift p hv (c.rounds_ball hv n))
    rw [← Q.instant_sub, sub_self]
    exact c.mono (sub_le_self _ g.a_pos.le) ((c.near p).instant
      (by rw [norm_zero]; exact (Real.exp_pos _).le) ih)

include c in
lemma near_readback (hv : ‖v‖ ≤ 1)
    (read : ∀ n, ‖P.embed (P.pull (P.rounds v n))‖ ≤ exp (-g.a)) (n : ℕ) :
    ‖Q.embed (Q.pull (Q.rounds v n))‖ ≤ exp (-g.a) := by
  rw [p.embed, p.pull]
  refine um_pass ?_ (read n)
  rw [← map_sub, ← map_sub]
  trop [c.outer (c.near_rounds p hv n), c.pull_bound, c.embed_bound, lin% g.a_le, lin% g.B_pos]

include c in
lemma near_open {T : Sensor S}
    (ni : NearlyInternal T) (bound : ‖T‖ ≤ exp g.B)
    (silent : ∀ v n, tap T (Q.rounds v n) = 0)
    (read : ∀ v, ‖v‖ ≤ 1 → ∀ n, ‖P.embed (P.pull (P.rounds v n))‖ ≤ exp (-g.a)) :
    Open g Q T where
  clamp := ⟨c.near p⟩
  sensor_ni := ni
  sensor_bound := bound
  immediate v _ hv hz :=
    ⟨(c.near p).of_rounds (isClosed_eq (tap T).continuous continuous_const) (silent v) hz,
    (c.near p).of_rounds
      (isClosed_le (Q.embed.continuous.comp Q.pull.continuous).norm continuous_const)
      (c.near_readback p hv (read v hv)) hz⟩

end Clamp

end StableCascade.DelayedFeedback

end

end OAI.MathematicalPhysics.NavierStokes
