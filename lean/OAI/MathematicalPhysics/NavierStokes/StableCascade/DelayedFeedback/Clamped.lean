module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedback.ExponentialEstimatesAndInversion
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.NormEstimates.Absorption

/-!
# Clamped stability in epoch coordinates (GL.i)

We solve on histories of the assembled epoch state: this state has some segments
from the youngest slot, some from older ones. Segment estimates can therefore
have **different weights at different ages**. The one-slot criterion already
builds in these weights.

Then we derive the stationary inverse, two-sided traces, replay and probe
interpretation.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.DelayedFeedback

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastGL
open Real (exp)
open CausalAutonomousOperators

namespace Params

variable (g : Params) (W : ℕ)

lemma rate_pos : 0 < g.rate W := by
  have := g.a_pos
  unfold rate
  positivity

/-- Clamped rate. -/
def fast : Rate := ⟨g.rate W, (g.rate_pos W).le⟩

lemma age_cost {i : ℕ} (hi : i ≤ W + 1) :
    (g.fast W).s * i ≤ g.a / 2 := by
  calc
    _ ≤ (g.fast W).s * ((W : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (g.fast W).nn
    _ = _ := by unfold fast rate; dsimp; field_simp

lemma fast_le : (g.fast W).s ≤ g.B := by
  have h : (g.fast W).s ≤ g.a / 2 := by simpa using g.age_cost W (i := 1) (by omega)
  linarith only [h, g.a_le, g.B_pos]

end Params

variable [Scale] {S : Setup}

namespace Plant

variable (P : Plant S)

/-- One-epoch field supply from fields (clamp and actuator set to zero). -/
def loop : CausalAutonomousOperators S.Z S.Z :=
  ofWindow <| ZPort.assembleL <| P.dyn.comp (ContinuousLinearMap.inr _ _ _)

def driver : (S.Age → S.V) →L[𝓡] S.Z :=
  (ZPort.giveL 𝓡).comp <| ContinuousLinearMap.pi fun i =>
    P.dyn.comp <| (ContinuousLinearMap.inl _ _ _).comp (ContinuousLinearMap.proj i)

/-- Field supply from clamp and actuator. -/
def drive : CausalAutonomousOperators S.V S.Z := ofWindow P.driver

lemma supply (v : Hist S.V) (z : Hist S.Z) :
    P.drive.cur v + P.loop.cur z =
      P.epoch (fun t => v t) (fun t => z t) := by
  let zv : S.Age → S.Z := fun t => z t
  let l : S.Age → S.Z := fun t => P.dyn (v t, 0)
  let r : S.Age → S.Z := fun t => P.dyn (0, ZPort.take t zv)
  change ZPort.giveL 𝓡 l + ZPort.giveL 𝓡 r =
    ZPort.giveL 𝓡 (fun t => P.dyn (v t, ZPort.take t zv))
  rw [← map_add]
  apply congrArg
  funext t
  simp only [Pi.add_apply, l, r, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Field residual lag. -/
def A : CausalAutonomousOperators S.Z S.Z := 1 - P.loop

/-- Assembled state response to independent clamp & actuator. -/
def rsp : CausalAutonomousOperators S.V S.Z := P.A.inv ∘ᴴ P.drive

/-- Extraction (values measured in U). -/
def H : CausalAutonomousOperators S.V S.U := lift P.pull ∘ᴴ P.rsp

/-- Weighted clamp read-back. -/
def X : CausalAutonomousOperators S.V S.X := lift P.embed ∘ᴴ P.H

/-- Sensor. -/
def Y (T : Sensor S) : CausalAutonomousOperators S.V S.Y := lift (tap T) ∘ᴴ P.rsp

end Plant

variable {P : Plant S} {g : Params}

namespace Clamp

variable (c : Clamp g P) {b : ℝ}

omit [Scale] in
private lemma descend {d : ℝ} (hd : 0 < d) {p : ℝ → Prop} (start : ∃ t, p t)
    (step : ∀ t, b ≤ t → p t → p (t - d)) : ∃ t, t < b ∧ p t := by
  by_contra! h
  have lb (t) (ht : p t) : b ≤ t := le_of_not_gt fun lt => h t lt ht
  obtain ⟨t, ht, lt⟩ := exists_near_min hd start lb
  simpa using lt _ (step t (lb t ht) ht)

lemma mem_zero (t : ℝ) : c.w.mem t 0 :=
  c.inner (by rw [norm_zero]; exact (Real.exp_pos _).le)

lemma mem_give {f : S.Age → S.Z} (h : ∀ i, c.w.mem b (f i)) : c.w.mem b (ZPort.give f) :=
  ⟨fun a => (h a.succ).1 a, fun a => (h a.castSucc).2.1 a, (h 1).2.2⟩

lemma mem_take {f : S.Age → S.Z} (h : ∀ i, c.w.mem b (f i)) (i : S.Age) :
    c.w.mem b (ZPort.take i f) := by
  refine ⟨fun a => ?_, fun a => ?_, (h i).2.2⟩
  · simp only [ZPort.take, ZPort.mk]
    split
    · exact (h _).1 a
    · exact (c.mem_zero b).1 a
  · simp only [ZPort.take, ZPort.mk]
    split
    · exact (h _).2.1 a
    · exact (c.mem_zero b).2.1 a

lemma epoch {v : S.Age → S.V} {z : S.Age → S.Z}
    (hv : ∀ i, ‖v i‖ ≤ exp b) (hz : ∀ i, c.w.mem b (z i)) :
    c.w.mem (b - g.a) (P.epoch v z) :=
  c.mem_give fun i => c.contract (hv i) (c.mem_take hz i)

lemma epoch_actuate {v : S.Age → S.V} {z : S.Age → S.Z}
    (hv : ∀ i, ‖v i‖ ≤ exp b) (hz : ∀ i, c.w.mem b (z i)) :
    ‖P.pull (P.epoch v z) - (v 1).2‖ ≤ exp (b - g.a) :=
  c.actuate (hv 1) (c.mem_take hz 1)

/-- Fast-rate weighted bound in the auxiliary balls. -/
def Env (z : Hist S.Z) (t : ℝ) : Prop :=
  ∀ i : ℕ, c.w.mem (t + (g.fast S.W).s * i) (z i)

variable {z : Hist S.Z} {v : Hist S.V}

lemma env_bound (hz : z.Bound (g.fast S.W) b) : c.Env z (b + g.B) := by
  intro i
  apply c.inner
  rw [add_right_comm b, add_sub_cancel_right]
  exact hz i

variable {c} in
lemma Env.head (h : c.Env z b) : ‖z 0‖ ≤ exp (b + g.B) := c.outer (by simpa using h 0)

variable {c} in
lemma Env.mono {a} (h : c.Env z a) (hab : a ≤ b) : c.Env z b :=
  fun i => c.mono (by gcongr) (h i)

variable {c} in
lemma Env.drop (h : c.Env z b) (i : ℕ) :
    c.Env (Hist.drop i z) (b + (g.fast S.W).s * i) := by
  intro j
  rw [Hist.drop_apply]
  refine c.mono ?_ (h _)
  rw [Nat.cast_add]
  exact le_of_eq (by ring)

lemma cur_contract (hv : v.Bound (g.fast S.W) b) (hz : c.Env z b) :
    let r := P.drive.cur v + P.loop.cur z
    c.w.mem (b - g.a / 2) r ∧ ‖P.pull r - (v 1).2‖ ≤ exp (b - g.a / 2) := by
  rw [P.supply]
  have coeff (i : S.Age) : b + (g.fast S.W).s * i.val ≤ b + g.a / 2 := by
    gcongr
    exact g.age_cost _ (Nat.le_of_lt_succ i.isLt)
  have hv' (i : S.Age) : ‖v i.val‖ ≤ exp (b + g.a / 2) :=
    (hv i).trans (Real.exp_le_exp.mpr (coeff i))
  have hz' (i : S.Age) : c.w.mem (b + g.a / 2) (z i.val) :=
    c.mono (coeff i) (hz i)
  rw [show b - g.a / 2 = b + g.a / 2 - g.a by ring]
  exact ⟨c.epoch hv' hz', c.epoch_actuate hv' hz'⟩

lemma env_contract (hv : v.Bound (g.fast S.W) b) (hz : c.Env z b) :
    c.Env (P.drive.run v + P.loop.run z) (b - g.a / 2) := by
  intro i
  rw [sub_add_eq_add_sub, Hist.add_apply, run_apply, run_apply]
  exact (c.cur_contract (hv.drop i) (hz.drop i)).1

variable {c} in
lemma Env.loop (hz : c.Env z b) : c.Env (P.loop.run z) (b - g.a / 2) := by
  have hv : (0 : Hist S.V).Bound (g.fast S.W) b :=
    Hist.bound_of_norm (by rw [norm_zero]; exact (Real.exp_pos _).le)
  simpa only [map_zero, zero_add] using c.env_contract hv hz

variable {c} in
lemma Env.iter (hz : c.Env z b) (n : ℕ) :
    c.Env ((P.loop.iter n).run z) (b + n * (-(g.a / 2))) := by
  induction n with
  | zero =>
    simpa only [CausalAutonomousOperators.iter, run_one, Nat.cast_zero, zero_mul, add_zero] using hz
  | succ n ih =>
    rw [CausalAutonomousOperators.iter, run_comp, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← sub_eq_add_neg]
    exact ih.loop

include c

lemma cost_drive : P.drive.Cost (g.fast S.W) g.B := by
  refine ⟨fun {v b} hv => ?_⟩
  have h := (c.cur_contract (z := 0) hv (fun _ => c.mem_zero _)).1
  rw [map_zero, add_zero] at h
  rw [add_comm]
  exact c.outer (c.mono (by linarith only [g.a_pos]) h)

lemma cost_loop_iter (n : ℕ) :
    (P.loop.iter n).Cost (g.fast S.W) (2 * g.B + n * (-(g.a / 2))) := by
  refine ⟨fun {z b} hz => ?_⟩
  rw [← run_head]
  refine ((c.env_bound hz).iter n).head.trans ?_
  exact Real.exp_le_exp.mpr (le_of_eq (by ring))

/-- Open field inverse. The bound exponent doesn't depend on the decay rate. -/
lemma stable : P.A.Stable (g.fast S.W) (2 * g.B) :=
  neumann_iter (by linarith only [g.a_pos]) c.cost_loop_iter

lemma rsp_eq : P.A ∘ᴴ P.rsp = P.drive := by
  rw [Plant.rsp, ← assoc, c.stable.right, one_comp]

lemma rsp_fix (v : Hist S.V) :
    P.drive.run v + P.loop.run (P.rsp.run v) = P.rsp.run v := by
  rw [← c.rsp_eq, run_comp, Plant.A, run_sub, sub_apply, run_one, sub_add_cancel]

/-- Sharper envelope for the solution. Bootstrap down in steps from a crude bound. -/
lemma env_rsp (hv : v.Bound (g.fast S.W) b) : c.Env (P.rsp.run v) b := by
  have hz : (P.rsp.run v).Bound (g.fast S.W) (2 * g.B + g.B + b) :=
    (c.stable.cost.comp c.cost_drive).bound_run hv
  obtain ⟨_, ht, h⟩ := descend (p := c.Env (P.rsp.run v)) (b := b)
    (half_pos g.a_pos) ⟨_, c.env_bound hz⟩
    (fun _ ht h => c.rsp_fix v ▸ c.env_contract (hv.mono ht) h)
  exact h.mono ht.le

lemma cost_rsp : P.rsp.Cost (g.fast S.W) g.B := by
  refine ⟨fun {z b} hz => ?_⟩
  rw [← run_head, add_comm]
  exact (c.env_rsp hz).head

/-- The extracted array is nearly a delayed copy of the actuator,
in U norm. -/
lemma actuated : (P.H - snd ∘ᴴ delay).Cost (g.fast S.W) (-(g.a / 2)) := by
  refine ⟨fun {v b} hv => ?_⟩
  rw [Plant.H, cur_sub, sub_apply, cur_comp, cur_lift, cur_comp, cur_snd, run_head (f := delay),
    cur_delay, add_comm, ← sub_eq_add_neg, ← c.rsp_fix, Hist.add_apply, run_head, run_head]
  exact (c.cur_contract hv (c.env_rsp hv)).2

lemma cost_H : P.H.Cost (g.fast S.W) g.B := by
  have h : (snd ∘ᴴ delay : CausalAutonomousOperators S.V S.U).Cost (g.fast S.W) g.B :=
    (cost_delay.post cost_snd).mono (g.fast_le _)
  simpa only [sub_add_cancel] using
    (c.actuated.mono (by linarith only [g.B_pos, g.a_pos] : -(g.a / 2) ≤ g.B)).add h

lemma cost_X : P.X.Cost (g.fast S.W) (2 * g.B) := by
  rw [two_mul]
  exact (cost_lift c.embed_bound).comp c.cost_H

lemma pull_bound : ‖P.pull‖ ≤ exp g.B :=
  op_le fun {z _} hz => image_le (f := P.extract) c.extract_bound ((ZPort.norm_k z 0).trans hz)

lemma rsp_instant (v : S.V) :
    P.rsp.gain .now v = P.instant v (P.rsp.gain .now v) := by
  have h := congrArg (fun z : Hist S.Z => z 0) (c.rsp_fix (Mode.input .now v)).symm
  rw [Hist.add_apply, run_head, run_head, run_head, P.supply, run_input] at h
  simpa only [Plant.instant, gain_apply, Mode.input, Hist.spike_apply, Fin.val_eq_zero_iff] using h

end Clamp

namespace Open

variable {T : Sensor S} (h : Open g P T)

include h

lemma tap_bound : ‖tap T‖ ≤ exp g.B := by
  refine op_le fun {z _} hz => ?_
  rw [tap_apply]
  exact image_le h.sensor_bound (max_le ((ZPort.norm_k z 0).trans hz) ((ZPort.norm_b z).trans hz))

lemma cost_Y : (P.Y T).Cost (g.fast S.W) (2 * g.B) := by
  rw [two_mul]
  exact (cost_lift h.tap_bound).comp h.clamp.some.cost_rsp

lemma immediate_gain (v : S.V) (hv : ‖v‖ ≤ 1) :
    (P.Y T).gain .now v = 0 ∧ ‖P.X.gain .now v‖ ≤ exp (-g.a) := by
  simpa only [Plant.Y, Plant.X, Plant.H, gain_comp, gain_lift,
    ContinuousLinearMap.comp_apply] using h.immediate _ _ hv (h.clamp.some.rsp_instant v)

end Open

/-! ## Stationary inverse (GL.i4) -/

/-- Assemble using full-slot inputs as long as they agree with
the window through the current epoch. -/
lemma Plant.Causal.epoch (h : P.Causal) (v : S.Age → S.V)
    (z : S.Age → S.Z) (slot : S.Age → S.Z)
    (hk : ∀ i : S.Age, ∀ a : S.Edge, a.val ≤ i.val →
      (z (ZPort.lag i a.val)).1 a = (slot i).1 a)
    (hj : ∀ i : S.Age, ∀ a : S.Edge, a.val < i.val →
      (z (ZPort.lag i (a.val + 1))).2.1 a = (slot i).2.1 a)
    (hb : ∀ i, (z i).2.2 = (slot i).2.2) :
    P.epoch v z = ZPort.give (fun i => P.dyn (v i, slot i)) := by
  have ak (i : S.Age) (a : S.Edge) (ha : a.val ≤ i.val) :
      (ZPort.take i z).1 a = (slot i).1 a := by
    simpa only [ZPort.take, ZPort.mk, ite_eq_left ha] using hk i a ha
  have aj (i : S.Age) (a : S.Edge) (ha : a.val < i.val) :
      (ZPort.take i z).2.1 a = (slot i).2.1 a := by
    simpa only [ZPort.take, ZPort.mk, ite_eq_left ha] using hj i a ha
  have agree (i) := h i (v i) _ _ (ak i) (aj i) (hb i)
  exact ZPort.ext (fun a => (agree a.succ).1 a (Nat.lt_succ_self _))
    (fun a => (agree a.castSucc).2.1 a le_rfl) ((agree 1).2.2 (by simp))

lemma Plant.Causal.dc (h : P.Causal) (v : S.V) (z : S.Z) :
    P.drive.gain .dc v + P.loop.gain .dc z = P.dyn (v, z) := by
  rw [gain_apply, gain_apply, P.supply]
  change P.epoch (fun _ => v) (fun _ => z) = _
  exact h.epoch _ _ (fun _ => z) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)

namespace Clamp

variable (c : Clamp g P)
include c

/-- Constant-in-epoch equations are DC. -/
lemma static (v : S.V) (z r : S.Z) : z - P.dyn (v, z) = r ↔
    z = P.rsp.gain .dc v + P.A.inv.gain .dc r := by
  have res : z - P.dyn (v, z) = P.A.gain .dc z - P.drive.gain .dc v := by
    rw [Plant.A, gain_sub, gain_one, sub_apply,
      ContinuousLinearMap.id_apply, ← c.causal.dc]
    abel
  rw [res, sub_eq_iff_eq_add', Plant.rsp, gain_comp, ContinuousLinearMap.comp_apply, ← map_add]
  constructor
  · intro hz
    rw [← hz, c.stable.gain_left]
  · intro hz
    rw [hz, c.stable.gain_right]

/-- DC actuation from zero clamp is a small perturbation of identity. -/
private lemma static_gain :
    ∃ M : S.U →L[𝓡] S.U, ‖M‖ ≤ 1 ∧
      ∀ u s, P.pull (P.rsp.gain .dc (0, u)) = s ↔ u = M s := by
  let p : CausalAutonomousOperators S.U S.U := (snd ∘ᴴ delay - P.H) ∘ᴴ inr
  have hp : p.Cost (g.fast S.W) (-(g.a / 2)) := c.actuated.flip.pre cost_inr
  have hs := neumann hp (by linarith only [g.a_pos])
  refine ⟨_, by simpa using hs.cost.norm_gain .dc, ?_⟩
  intro u s
  have he : (1 - p).gain .dc u = P.pull (P.rsp.gain .dc (0, u)) := by
    -- With constant histories, composing lags is definitionally
    -- just composing their DC gains.
    exact sub_sub_cancel u (P.pull (P.rsp.gain .dc (0, u)))
  rw [← he]
  constructor
  · rintro rfl
    exact (hs.gain_left _ u).symm
  · rintro rfl
    exact hs.gain_right _ _

/-- Prescribing stationary extraction (with sensitive feedback enforced).
Arbitrary field residual, unique stationary solution including actuation. -/
lemma stationary_inverse :
    ∃ M : S.U × S.Z →L[𝓡] S.U × S.Z, ‖M‖ ≤ exp (10 * g.B) ∧
      ∀ x r u z, (P.pull z = x ∧ z - P.dyn ((P.embed (P.pull z), u), z) = r) ↔
        (u, z) = M (x, r) := by
  obtain ⟨G, hG, gain⟩ := c.static_gain
  let A := P.rsp.gain .dc
  let fst₀ := ContinuousLinearMap.fst 𝓡 S.U S.Z
  let snd₀ := ContinuousLinearMap.snd 𝓡 S.U S.Z
  let A₀ := A.comp (ContinuousLinearMap.inr _ _ _)
  -- Start with zero actuation, clamp taken from the prescribed extraction.
  -- Correct the remaining extraction error by actuation, keeping that clamp.
  let Z₀ := A.comp ((P.embed.comp fst₀).prod 0) + (P.A.inv.gain .dc).comp snd₀
  let U := G.comp (fst₀ - P.pull.comp Z₀)
  let M := U.prod (A₀.comp U + Z₀)
  have z_eq w : Z₀ w = A (P.embed w.1, 0) + P.A.inv.gain .dc w.2 := rfl
  have u_eq w : U w = G (w.1 - P.pull (Z₀ w)) := rfl
  have m_eq w : M w = (U w, A (0, U w) + Z₀ w) := rfl
  refine ⟨M, ?_, ?_⟩
  · refine op_le fun {w t} hw => ?_
    have hA : ‖A‖ ≤ exp g.B := c.cost_rsp.norm_gain .dc
    rw [m_eq, u_eq, z_eq]
    trop [hw, hA, c.embed_bound, c.stable.cost.norm_gain .dc, hG, c.pull_bound, lin% g.B_pos]
  intro x r u z
  have zz : z - P.dyn ((P.embed x, u), z) = r ↔ z = A (0, u) + Z₀ (x, r) := by
    rw [c.static, show (P.embed x, u) = ((0, u) : S.V) + (P.embed x, 0) by simp,
      map_add, add_assoc, z_eq]
  have uu : P.pull (A (0, u) + Z₀ (x, r)) = x ↔ u = U (x, r) := by
    rw [map_add, ← eq_sub_iff_add_eq]
    rw [u_eq]
    exact gain _ _
  rw [m_eq, Prod.mk.injEq u z]
  constructor
  · rintro ⟨h, hz⟩
    rw [h, zz] at hz
    rw [hz, uu] at h
    exact ⟨h, by rw [← h]; exact hz⟩
  · rintro ⟨hu, hz⟩
    rw [← hu] at hz
    have h : P.pull z = x := by rwa [hz, uu]
    exact ⟨h, by rwa [h, zz]⟩

/-- Special case: corrector for field residuals with zero extraction. -/
lemma stationary :
    ∃ A : S.Z →L[𝓡] S.U × S.Z, ‖A‖ ≤ exp (10 * g.B) ∧
      ∀ r, P.pull (A r).2 = 0 ∧ (A r).2 - P.dyn ((0, (A r).1), (A r).2) = r := by
  obtain ⟨M, hM, h⟩ := c.stationary_inverse
  refine ⟨M.comp (ContinuousLinearMap.inr _ _ _), ?_, ?_⟩
  · refine op_le fun {r t} hr => ?_
    exact image_le (x := (0, r)) (f := M) hM (max_le (by simp [Real.exp_nonneg]) hr)
  intro r
  obtain ⟨h1, h2⟩ := (h 0 r (M (0, r)).1 (M (0, r)).2).mpr rfl
  rw [h1, map_zero] at h2
  exact ⟨h1, h2⟩

end Clamp

end StableCascade.DelayedFeedback

/-!
## Clamped traces

Putting epoch pieces back onto their slots.
-/

namespace StableCascade.DelayedFeedback

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastGL
open Real (exp)
open CausalAutonomousOperators

section
variable {E : Type*} [NormedAddCommGroup E] {v : ℤ → E}

lemma spike_bd (i : ℤ) (x : E) : SeqBd (spike i x) :=
  ⟨‖x‖, fun j => by unfold spike; split <;> simp⟩

def SeqBd.hist (h : SeqBd v) (i : ℤ) : Hist E :=
  Hist.mk (fun n => v (i - n)) h.choose (fun _ => h.choose_spec _)

lemma SeqBd.hist_apply (h : SeqBd v) (i : ℤ) (n : ℕ) : h.hist i n = v (i - n) := rfl

lemma SeqBd.drop [Scale] [NormedSpace 𝓡 E] (h : SeqBd v) (i : ℤ) (n : ℕ) :
    Hist.drop n (h.hist i) = h.hist (i - n) := by
  ext j
  rw [Hist.drop_apply, h.hist_apply, h.hist_apply]
  exact congrArg v (by omega)

end

variable [Scale] {S : Setup} {g : Params} {P : Plant S}

/-- From epoch solution to slot inputs. -/
def slot (z : ℤ → S.Z) (i : ℤ) : S.Z :=
  (fun a => (z (i + a.val)).1 a,
   fun a => (z (i + a.val + 1)).2.1 a,
   (z i).2.2)

lemma slot_bd {z : ℤ → S.Z} (h : SeqBd z) : SeqBd (slot z) := by
  obtain ⟨M, h⟩ := h
  refine ⟨M, fun i => (ZPort.norm_le _).mpr ?_⟩
  exact ⟨fun a => (ZPort.norm_k (z (i + a.val)) a).trans (h _),
    fun a => (ZPort.norm_j (z (i + a.val + 1)) a).trans (h _),
    (ZPort.norm_b (z i)).trans (h _)⟩

lemma Plant.Causal.toTrace (h : P.Causal) {v : ℤ → S.V} {z : ℤ → S.Z} (hz : SeqBd z)
    (eq : ∀ i, z i = P.epoch (fun t => v (i - t.val)) (fun t => z (i - t.val))) :
    P.Trace v (slot z) := by
  let f := fun i => P.dyn (v i, slot z i)
  have supply (i) : z i = ZPort.give (fun t => f (i - t.val)) := by
    refine (eq i).trans (h.epoch _ _ (fun t => slot z (i - t.val)) ?_ ?_ (fun _ => rfl))
    · intro t a ha
      dsimp only [slot, ZPort.lag]
      rw [show i - (↑(t.val - a.val) : ℤ) = i - t.val + a.val by omega]
    · intro t a ha
      dsimp only [slot, ZPort.lag]
      rw [show i - (↑(t.val - (a.val + 1)) : ℤ) = i - t.val + a.val + 1 by omega]
  exact ⟨slot_bd hz, fun i => {
    k := by
      funext a
      change (z (i + 1 + a.val)).1 a = (f i).1 a
      rw [supply (i + 1 + a.val)]
      change (f (i + 1 + a.val - (a.val + 1 : ℕ))).1 a = _
      rw [show i + 1 + a.val - (a.val + 1 : ℕ) = i by omega]
    j := by
      funext a
      change (z (i + a.val + 1)).2.1 a = (f (i + 1)).2.1 a
      rw [supply (i + a.val + 1)]
      change (f (i + a.val + 1 - a.val)).2.1 a = _
      rw [show i + a.val + 1 - a.val = i + 1 by omega]
    b := by
      change (z (i + 1)).2.2 = (f i).2.2
      rw [supply (i + 1)]
      change (f (i + 1 - 1)).2.2 = _
      rw [add_sub_cancel_right]
  }⟩

lemma Plant.Trace.fix {v : ℤ → S.V} {z : ℤ → S.Z} (h : P.Trace v z) (i : ℤ) :
    z i = P.join (v (i - 1), z (i - 1)) (v (i + 1), z (i + 1)) := by
  have l := h.adj (i - 1)
  rw [sub_add_cancel] at l
  exact Prod.ext l.k (Prod.ext (h.adj i).j l.b)

namespace Clamp

variable (c : Clamp g P) {v : ℤ → S.V} {z : ℤ → S.Z}
include c

lemma trace_slot (hv : SeqBd v) :
    P.Trace v (slot (fun i => P.rsp.cur (hv.hist i))) := by
  apply c.causal.toTrace
  · refine ⟨‖P.rsp.cur‖ * hv.choose, fun i => (P.rsp.cur.le_opNorm _).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (Hist.norm_le_iff.mpr ?_) (norm_nonneg _)
    intro n
    exact hv.choose_spec _
  · intro i
    let w := hv.hist i
    have hz (n) : P.rsp.run w n = P.rsp.cur (hv.hist (i - n)) := by
      unfold w
      rw [run_apply, hv.drop]
    have h := congrArg (fun z : Hist S.Z => z 0) (c.rsp_fix w).symm
    rw [run_head, Hist.add_apply, run_head, run_head, P.supply] at h
    simpa only [hz, w, SeqBd.hist_apply] using h

lemma trace (hv : SeqBd v) : P.Trace v (P.resp v) :=
  Classical.epsilon_spec (p := P.Trace v) ⟨_, c.trace_slot hv⟩

lemma mem_join {Q : Plant S} {l l' r r' : S.V × S.Z} {t : ℝ}
    (hl : c.w.mem t (P.dyn l - Q.dyn l')) (hr : c.w.mem t (P.dyn r - Q.dyn r')) :
    c.w.mem t (P.join l r - Q.join l' r') :=
  ⟨hl.1, hr.2.1, hl.2.2⟩

lemma dyn_sub {t : ℝ} {x y : S.Z} (h : c.w.mem t (x - y)) (a : S.V) :
    c.w.mem (t - g.a) (P.dyn (a, x) - P.dyn (a, y)) := by
  rw [← map_sub, Prod.mk_sub_mk, sub_self]
  exact c.contract (by simp [Real.exp_nonneg]) h

lemma coarse {x : S.Z} {M : ℝ} (hx : ‖x‖ ≤ M) : c.w.mem (M + g.B) x := by
  apply c.inner
  rw [add_sub_cancel_right]
  exact hx.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

/-- Picard approximation by any family of tests. -/
lemma approximate {z : S.Z} {s : Set S.Z} (hc : IsClosed s)
    (p : ℝ → Prop) (start : ∃ t, p t)
    (step : ∀ t, p t → p (t - g.a))
    (done : ∀ t, p t → ∃ u ∈ s, c.w.mem t (z - u)) : z ∈ s := by
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht, h⟩ := descend (b := Real.log ε - g.B) g.a_pos start (fun t _ => step t)
  obtain ⟨u, hu, hq⟩ := done t h
  exact ⟨u, hu, by
    rw [dist_eq_norm]
    exact (c.outer hq).trans_lt ((Real.lt_log_iff_exp_lt hε).mp (lt_sub_iff_add_lt.mp ht))⟩

/-- Slot-input invariant by Picard approximation, localized per site.
Useful when the state has additional structure not seen by the balls. -/
lemma invariant_at (h : P.Trace v z) (s : ℤ → Set S.Z)
    (hc : ∀ i, IsClosed (s i))
    (y : ℤ → S.Z) (hy : SeqBd y) (h0 : ∀ i, y i ∈ s i)
    (step : ∀ i l r, l ∈ s (i - 1) → r ∈ s (i + 1) →
      P.join (v (i - 1), l) (v (i + 1), r) ∈ s i)
    (i : ℤ) : z i ∈ s i := by
  obtain ⟨M, hM⟩ := h.bd
  obtain ⟨N, hN⟩ := hy
  refine c.approximate (hc i) (fun t => ∀ j, ∃ u ∈ s j, c.w.mem t (z j - u))
    ⟨_, fun j => ⟨_, h0 j, c.coarse ((norm_sub_le ..).trans (add_le_add (hM j) (hN j)))⟩⟩
    ?_ (fun _ ht => ht i)
  intro t ht j
  obtain ⟨l, hl, h'l⟩ := ht (j - 1)
  obtain ⟨r, hr, h'r⟩ := ht (j + 1)
  refine ⟨_, step j l r hl hr, ?_⟩
  rw [h.fix j]
  exact c.mem_join (c.dyn_sub h'l _) (c.dyn_sub h'r _)

lemma unique (hv : SeqBd v) (hz : P.Trace v z) : z = P.resp v := by
  have h := c.trace hv
  funext i
  refine c.invariant_at hz (fun j => {P.resp v j}) (fun _ => isClosed_singleton)
    _ h.bd (fun _ => rfl) ?_ i
  rintro j l r (hl : l = _) (hr : r = _)
  rw [hl, hr]
  exact (h.fix _).symm

lemma resp_eq (hv : SeqBd v) (i : ℤ) :
    P.resp v i = slot (fun j => P.rsp.cur (hv.hist j)) i :=
  congrFun (c.unique hv (c.trace_slot hv)).symm i

lemma invariant (s : Set S.Z) (hc : IsClosed s) (h0 : 0 ∈ s)
    (step : ∀ v z v' z', ‖v‖ ≤ 1 → z ∈ s → ‖v'‖ ≤ 1 → z' ∈ s →
      P.join (v, z) (v', z') ∈ s)
    (hv : ∀ i, ‖v i‖ ≤ 1) (i) : P.resp v i ∈ s :=
  c.invariant_at (c.trace ⟨1, hv⟩) (fun _ => s) (fun _ => hc) (fun _ => 0) ⟨0, by simp⟩
    (fun _ => h0) (fun _ _ _ hl hr => step _ _ _ _ (hv _) hl (hv _) hr) i

lemma resp_ball (hv : ∀ i, ‖v i‖ ≤ 1) (i) : c.ball (P.resp v i) := by
  refine c.invariant {z | c.ball z} (c.closed _) c.zero ?_ hv i
  intro u x u' x' hu hx hu' hx'
  rw [← Real.exp_zero] at hu hu'
  have l := c.contract hu hx
  have r := c.contract hu' hx'
  exact c.mono (sub_le_self _ g.a_pos.le) ⟨l.1, r.2.1, l.2.2⟩

lemma compare {Q : Plant S} (c' : Clamp g Q) {e : ℝ} (hd : ‖P.dyn - Q.dyn‖ ≤ exp e)
    (hv : ∀ i, ‖v i‖ ≤ 1) (i) :
    c.w.mem (e + 2 * g.B) (P.resp v i - Q.resp v i) := by
  let t := e + 2 * g.B
  let s := fun j => {z | c.w.mem t (z - Q.resp v j)}
  have h := c'.trace ⟨1, hv⟩
  refine c.invariant_at (c.trace ⟨1, hv⟩) s ?_ _ h.bd ?_ ?_ i
  · intro j
    exact (c.closed t).preimage (continuous_id.sub continuous_const)
  · intro j
    simp only [s, Set.mem_ofPred_eq, sub_self]
    exact c.mem_zero t
  have aux (j) (u) (hu : u ∈ s j) : c.w.mem t
      (P.dyn (v j, u) - Q.dyn (v j, Q.resp v j)) := by
    rw [← sub_add_sub_cancel _ (P.dyn (v j, Q.resp v j))]
    refine c.add (c.mono (sub_le_self _ g.a_pos.le) (c.dyn_sub hu _)) (c.inner ?_)
    rw [← sub_apply, show t - g.B = e + g.B by unfold t; ring]
    exact image_le hd (max_le ((hv j).trans (Real.one_le_exp g.B_pos.le))
      (c'.ball_bound (c'.resp_ball hv j)))
  intro j l r hl hr
  simp only [s, Set.mem_ofPred_eq]
  rw [h.fix]
  exact c.mem_join (aux _ l hl) (aux _ r hr)

lemma resp_sub {Q : Plant S} (c' : Clamp g Q) (hv : ∀ i, ‖v i‖ ≤ 1) (i) :
    ‖P.resp v i - Q.resp v i‖ ≤ exp (10 * g.B) * ‖P.dyn - Q.dyn‖ := by
  rw [← div_le_iff₀' (Real.exp_pos _)]
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  have h : ‖P.dyn - Q.dyn‖ ≤ exp (Real.log d) := by
    rw [Real.exp_log ((norm_nonneg _).trans_lt hd)]
    exact hd.le
  rw [div_le_iff₀' (Real.exp_pos _), ← Real.exp_log ((norm_nonneg _).trans_lt hd),
    ← Real.exp_add]
  exact (c.outer (c.compare c' h hv i)).trans
    (Real.exp_le_exp.mpr (by linarith only [g.B_pos]))

omit c in
lemma readout_slot (T : Sensor S) (z : ℤ → S.Z) (i : ℤ) :
    readout P T (slot z i) = readout P T (z i) := by
  simp only [readout_apply, Plant.pull_apply, tap_apply, slot, Fin.val_zero,
    Nat.cast_zero, add_zero]

lemma readout_resp (T : Sensor S) (hv : SeqBd v) (i : ℤ) :
    readout P T (P.resp v i) = (P.X.cur (hv.hist i), (P.Y T).cur (hv.hist i)) := by
  rw [c.resp_eq hv, readout_slot, readout_apply]
  simp only [Plant.X, Plant.H, Plant.Y, cur_comp, cur_lift, run_head]

end Clamp

/-! ## Replay and probes -/

lemma spike_hist {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E] (n : ℕ) (x : E) :
    (spike_bd (-(n : ℤ)) x).hist 0 = Hist.spike n x := by
  ext
  rw [SeqBd.hist_apply, Hist.spike_apply]
  simp [spike]

namespace CausalAutonomousOperators

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  {f : CausalAutonomousOperators E F} {r : Rate} {a : ℝ}

lemma cut_eq_zero (h : ∀ n x, f.cur (Hist.spike n x) = 0) (d : ℕ) : f.cut d = 0 := by
  apply CausalAutonomousOperators.ext
  intro w
  have expand : Hist.extend (Hist.window d w) =
      ∑ i ∈ Finset.range (d + 1), Hist.spike i (w i) := by
    ext i
    rw [Hist.extend_window_apply]
    change _ = Hist.eval i _
    simp only [map_sum, Hist.eval_apply, Hist.spike_apply,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  rw [cur_cut, expand, map_sum]
  simp [h]

lemma Cost.eq_zero_of_spike (h : f.Cost r a) (hr : 0 < r.s)
    (h0 : ∀ n x, f.cur (Hist.spike n x) = 0) : f = 0 := by
  by_contra hf
  have hpos : 0 < ‖f.cur‖ := norm_pos_iff.mpr hf
  obtain ⟨d, hd⟩ := exists_nat_gt ((a - Real.log ‖f.cur‖) / r.s)
  have ht := h.tail (s := 0) r.nn d
  rw [cut_eq_zero h0, sub_zero, Rate.zero_s] at ht
  have he : a + (0 - r.s) * (d + 1) < Real.log ‖f.cur‖ := by
    linarith only [(div_lt_iff₀ hr).mp hd, hr]
  exact lt_irrefl _ (ht.norm_cur.trans_lt ((Real.exp_lt_exp.mpr he).trans_eq (Real.exp_log hpos)))

lemma Cost.ext_spike [IsUltrametricDist F] {k : CausalAutonomousOperators E F}
    (h : f.Cost r a) (hk : k.Cost r a) (hr : 0 < r.s)
    (he : ∀ n x, f.cur (Hist.spike n x) = k.cur (Hist.spike n x)) : f = k := by
  rw [← sub_eq_zero]
  refine (h.sub hk).eq_zero_of_spike hr (fun n x => ?_)
  rw [cur_sub, sub_apply, he, sub_self]

end CausalAutonomousOperators

/-- Impulses determine the reduced response on bounded histories,
thanks to decay. -/
lemma Same.eq {Q : Plant S} {T U : Sensor S} (s : Same P T Q U)
    (h : Open g P T) (k : Open g Q U) :
    P.X = Q.X ∧ P.Y T = Q.Y U := by
  obtain ⟨c⟩ := h.clamp
  obtain ⟨d⟩ := k.clamp
  have eq (n : ℕ) (x : S.V) := s (-(n : ℤ)) x
  simp_rw [c.readout_resp _ (spike_bd _ _), d.readout_resp _ (spike_bd _ _), spike_hist] at eq
  constructor
  · exact c.cost_X.ext_spike d.cost_X (g.rate_pos _) fun n x => congrArg Prod.fst (eq n x)
  · exact h.cost_Y.ext_spike k.cost_Y (g.rate_pos _) fun n x => congrArg Prod.snd (eq n x)

namespace Clamp

variable {T : Sensor S} (c : Clamp g P)
include c

lemma probe {v : ℤ → S.V} (hv : SeqBd v) (hz : v 1 = 0)
    {m : ℕ} {w : Win S.V m} (hw : hv.hist 0 = Hist.extend w) :
    P.embed (P.pull (P.resp v 0)) = P.X.window m w ∧
    tap T (P.resp v 1) = (P.Y T).past.window m w := by
  have h1 : hv.hist 1 = Hist.pad (hv.hist 0) := by
    refine Hist.ext fun i => ?_
    cases i with
    | zero => simpa [SeqBd.hist_apply] using hz
    | succ i =>
      rw [Hist.pad_succ, SeqBd.hist_apply, SeqBd.hist_apply]
      exact congrArg v (by omega)
  constructor
  · rw [CausalAutonomousOperators.window_apply, ← hw]
    exact congrArg Prod.fst (c.readout_resp T hv 0)
  · rw [CausalAutonomousOperators.window_apply, cur_past, ← hw, ← h1]
    exact congrArg Prod.snd (c.readout_resp T hv 1)

/-- Finite probe means exactly a window test. Both lag windows can be
computed from finite matrices of CLMs (the block inverse API). -/
lemma observe_iff :
    Observe g P T ↔ ∀ w, ‖w‖ ≤ 1 →
      ‖(P.Y T).past.window (g.horizon S.W) w‖ ≤ exp (-g.D) →
      ‖P.X.window (g.horizon S.W) w‖ ≤ exp (-g.η) := by
  let m := g.horizon S.W
  constructor
  · intro h w hw
    let v (i : ℤ) := if i ≤ 0 then Hist.extend w (-i).toNat else 0
    have hv (i) : ‖v i‖ ≤ 1 := by
      unfold v
      split
      · exact (Hist.norm_apply_le ..).trans ((Hist.norm_extend_le w).trans hw)
      · simp
    have hs (i) (hi : i ∉ Set.Icc (-(m : ℤ)) 0) : v i = 0 := by
      unfold v
      split
      · simp only [Set.mem_Icc, m] at hi
        rw [Hist.extend_apply, dite_eq_right (by omega)]
      · rfl
    have hb : SeqBd v := ⟨1, hv⟩
    have h0 : hb.hist 0 = Hist.extend w := Hist.ext fun i => by simp [SeqBd.hist_apply, v]
    obtain ⟨h1, h2⟩ := c.probe (T := T) hb (by simp [v]) h0
    rw [← h1, ← h2]
    exact h v hv hs
  · intro h v hv hs
    have hb : SeqBd v := ⟨1, hv⟩
    let w := Hist.window (g.horizon S.W) (hb.hist 0)
    have h0 : hb.hist 0 = Hist.extend w := by
      refine (Hist.extend_window_eq _ (fun i hi => ?_)).symm
      rw [SeqBd.hist_apply]
      exact hs _ (by rw [Set.mem_Icc]; omega)
    obtain ⟨h1, h2⟩ := c.probe (T := T) hb (hs _ (by simp)) h0
    rw [h1, h2]
    exact h w ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => hv _)

end Clamp

end StableCascade.DelayedFeedback

end

end OAI.MathematicalPhysics.NavierStokes
