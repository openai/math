module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.LayerChargingDial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.EchoLaw

/-!
# Two-size charges for charging

Paper II A6.4. A source may have (artificially) very amplified oscillations
but controlled mean. By contrast, the film graph coefficients will have
*tiny* oscillations compared with their mean budget. We keep track of this
by `Token` charges; this makes the "complete linear rule" compositional
even as we build the through sources.

* `Token d x f a M`: at the plain point `x`, budget M on mean, a M on
  oscillations. Includes label weights.
* `Voice`: symbol classes we will want, including the angle-independent
  variant for the baseline quieting solve.
* `spine`: after phase substitution, arclength derivative.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] [Params] [FarApart]

structure Token (d : Dial) (x : PlainPt) (f : Echo) (a M : ℝ) : Prop where
  nonneg : 0 ≤ a
  avg : ‖d.avg f x‖ ≤ M
  osc : d.At (d.osc f) x (a * M)

/-- From skin through to Echo. -/
def sing : Skin →L[𝓒] Echo := call.comp castSkin

/-!
## Two-size algebra for charging

`Token.mul_le` keeps the mean under control as long as the product of
the oscillation factors is at most 1. Similarly the total arclength
derivative may cost on oscillations while the mean estimate stays
intact (cf. Paper II A6.4).
-/

theorem sing_def (f : Skin) : sing f = call (castSkin f) := rfl

theorem sing_apply (f : Skin) {x} (hx : x ∈ plain.dom) (α) :
    Packet.ev (x, α) (sing f) = Pack.embed (f (point x)) := by
  rw [sing_def, call_apply _ ⟨hx, trivial⟩, castSkin_apply _ hx]
  rfl

theorem sing_mul (f g : Skin) : sing (f * g) = sing f * sing g := by
  rw [sing_def, fromSkin_mul, call_mul]
  rfl

theorem sing_one : sing 1 = 1 := by rw [sing_def, fromSkin_one, call_one]

theorem sing_pow (f : Skin) (n : ℕ) : sing (f ^ n) = sing f ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using sing_one
  | succ n ih => rw [pow_succ, sing_mul, ih, pow_succ]

variable {d : Dial} {x : PlainPt} {f g : Echo} {a b M N : ℝ}

namespace Token

theorem mem (h : Token d x f a M) : x ∈ plain.dom := h.osc.mem

theorem nonneg' (h : Token d x f a M) : 0 ≤ M := (norm_nonneg _).trans h.avg

theorem weaken (h : Token d x f a M) (hab : a ≤ b) (hMN : M ≤ N) :
    Token d x f b N :=
  ⟨h.nonneg.trans hab, h.avg.trans hMN,
    h.osc.mono (mul_le_mul hab hMN h.nonneg' (h.nonneg.trans hab))⟩

theorem mono (h : Token d x f a M) (hMN : M ≤ N) : Token d x f a N :=
  h.weaken le_rfl hMN

theorem zero (hx : x ∈ plain.dom) (ha : 0 ≤ a) : Token d x 0 a 0 where
  nonneg := ha
  avg := by rw [d.avg.map_zero, TrigonometricField.zero_apply, norm_zero]
  osc := by rw [d.osc.map_zero, mul_zero]; exact .zero hx

theorem neg (h : Token d x f a M) : Token d x (-f) a M where
  nonneg := h.nonneg
  avg := by rw [d.avg.map_neg, TrigonometricField.neg_apply, norm_neg]; exact h.avg
  osc := by rw [d.osc.map_neg]; exact h.osc.neg

theorem add (h : Token d x f a M) (h' : Token d x g a M) :
    Token d x (f + g) a M where
  nonneg := h.nonneg
  avg := by
    rw [d.avg.map_add, TrigonometricField.add_apply]
    exact um_add h.avg h'.avg
  osc := by rw [d.osc.map_add]; exact h.osc.add h'.osc

theorem sub (h : Token d x f a M) (h' : Token d x g a M) :
    Token d x (f - g) a M := by rw [sub_eq_add_neg]; exact h.add h'.neg

theorem add_max (h : Token d x f a M) (h' : Token d x g a N) :
    Token d x (f + g) a (max M N) :=
  (h.mono (le_max_left ..)).add (h'.mono (le_max_right ..))

theorem smul (h : Token d x f a M) (r : 𝓡) : Token d x (r • f) a (‖r‖ * M) where
  nonneg := h.nonneg
  avg := by
    rw [d.avg.map_smul_of_tower, TrigonometricField.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left h.avg (norm_nonneg _)
  osc := by rw [d.osc.map_smul_of_tower, mul_left_comm]; exact h.osc.smul r

theorem at_le (h : Token d x f a M) (hMN : M ≤ N) (ham : a * M ≤ N) :
    d.At f x N := by
  rw [show f = d.osc f + call (d.avg f) by rw [d.osc_apply, sub_add_cancel]]
  exact (h.osc.mono ham).add (.call h.mem (h.avg.trans hMN))

theorem at_small (h : Token d x f a M) (ha : a ≤ 1) : d.At f x M :=
  h.at_le le_rfl (mul_le_of_le_one_left h.nonneg' ha)

theorem of_at (h : d.At f x N) (ha : 0 ≤ a) (hM : N ≤ M) (ham : N ≤ a * M) :
    Token d x f a M :=
  ⟨ha, h.avg.trans hM, h.osc.mono ham⟩

theorem call {p : Plain} (hx : x ∈ plain.dom) (ha : 0 ≤ a) (h : ‖p x‖ ≤ M) :
    Token d x (call p) a M where
  nonneg := ha
  avg := by rw [d.avg_call]; exact h
  osc := by
    rw [d.osc_call]
    exact (Dial.At.zero hx).mono (mul_nonneg ha ((norm_nonneg _).trans h))

theorem one (hx : x ∈ plain.dom) (ha : 0 ≤ a) : Token d x 1 a 1 := by
  rw [← call_one]
  exact .call hx ha (by rw [TrigonometricField.one_apply, norm_one])

theorem sing {p : Skin} (hx : x ∈ plain.dom) (ha : 0 ≤ a) (h : ‖p (point x)‖ ≤ M) :
    Token d x (sing p) a M := by
  rw [sing_def]
  exact .call hx ha (by rw [castSkin_apply _ hx]; exact h)

theorem call_mul {p : Plain} (h : Token d x f a M) (hp : ‖p x‖ ≤ N) :
    Token d x (LayerCharging.call p * f) a (N * M) where
  nonneg := h.nonneg
  avg := by
    rw [d.avg_call_mul, TrigonometricField.mul_apply, norm_mul]
    exact mul_le_mul hp h.avg (norm_nonneg _) ((norm_nonneg _).trans hp)
  osc := by
    rw [d.osc_call_mul, mul_left_comm]
    exact (Dial.At.call h.mem hp).mul h.osc

theorem osc_token (h : Token d x f a M) : Token d x (d.osc f) a M where
  nonneg := h.nonneg
  avg := by rw [d.avg_osc, TrigonometricField.zero_apply, norm_zero]; exact h.nonneg'
  osc := by rw [d.osc_osc]; exact h.osc

/-- The crucial estimate. Mean stays on budget provided the interaction
of oscillations is affordable. Use, e.g., to multiply trial coefficients
(tiny oscillation) by amplified momentum. -/
theorem mul_le {c : ℝ} (h : Token d x f a M) (h' : Token d x g b N)
    (hab : a * b ≤ 1) (ha : a ≤ c) (hb : b ≤ c) :
    Token d x (f * g) c (M * N) := by
  have habc : a * b ≤ c := by
    rcases le_total 1 c with hc | hc
    · exact hab.trans hc
    exact (mul_le_of_le_one_right h.nonneg (hb.trans hc)).trans ha
  have decomp : ∀ p, p = LayerCharging.call (d.avg p) + d.osc p :=
    fun p => by rw [d.osc_apply, add_sub_cancel]
  conv => arg 3; lhs; rw [decomp f]
  rw [add_mul]
  apply Token.add ((h'.call_mul h.avg).weaken hb le_rfl)
  conv => arg 3; rhs; rw [decomp g]
  rw [mul_add]
  apply Token.add
  · rw [mul_comm, mul_comm M]
    exact (h.osc_token.call_mul h'.avg).weaken ha le_rfl
  · have u := h.osc.mul h'.osc
    rw [mul_mul_mul_comm] at u
    have hm := mul_nonneg h.nonneg' h'.nonneg'
    exact .of_at u (h.nonneg.trans ha)
      (mul_le_of_le_one_left hm hab)
      (mul_le_mul_of_nonneg_right habc hm)

theorem mul (h : Token d x f a M) (h' : Token d x g a N) (ha : a ≤ 1) :
    Token d x (f * g) a (M * N) :=
  h.mul_le h' ((mul_le_of_le_one_left h.nonneg ha).trans ha) le_rfl le_rfl

theorem pow (h : Token d x f a M) (ha : a ≤ 1) (n : ℕ) :
    Token d x (f ^ n) a (M ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .one h.mem h.nonneg
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h ha

end Token

theorem Dial.isClosed_token (d : Dial) (x : PlainPt) (a M : ℝ) :
    IsClosed {f | Token d x f a M} := by
  have h : IsClosed {f | ‖d.avg f x‖ ≤ M} :=
    isClosed_le ((TrigonometricField.continuous_apply x).comp d.avg.continuous).norm continuous_const
  rw [show {f | Token d x f a M} =
      {f | 0 ≤ a} ∩ ({f | ‖d.avg f x‖ ≤ M} ∩ d.osc ⁻¹' {g | d.At g x (a * M)}) from
    Set.ext fun _ => ⟨fun h => ⟨h.nonneg, h.avg, h.osc⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩]
  exact isClosed_const.inter (h.inter ((d.isClosed_at ..).preimage d.osc.continuous))

/-! ## Voices and arclength derivative -/

variable [MovingLoop]

/-- Required qualitative properties of the lifted fields; in the
stronger time-rate class we also ask for *no* oscillatory parts. -/
structure Voice (slow : Bool) (d : Dial) (f : Echo) : Prop
    extends ClearEcho slow d f where
  simple : slow = true → d.osc f = 0

/-- When `k` gives the reference arclength derivative of phase,
arclength derivative lifted to include the phase variation. -/
def spine (d : Dial) (k : Plain) (f : Echo) :=
  strideE f + call k * d.rot f

variable [MovingLoop.Wind] [MovingLoop.Room] {slow : Bool}

namespace Voice

theorem zero : Voice slow d 0 :=
  ⟨.zero, fun _ => d.osc.map_zero⟩

section

omit [MovingLoop.Wind] [MovingLoop.Room]

theorem neg (h : Voice slow d f) : Voice slow d (-f) :=
  ⟨h.toClearEcho.neg, fun hs => by rw [d.osc.map_neg, h.simple hs, neg_zero]⟩

theorem add (h : Voice slow d f) (h' : Voice slow d g) : Voice slow d (f + g) :=
  ⟨h.toClearEcho.add h'.toClearEcho,
    fun hs => by rw [d.osc.map_add, h.simple hs, h'.simple hs, zero_add]⟩

theorem sub (h : Voice slow d f) (h' : Voice slow d g) : Voice slow d (f - g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem smul (h : Voice slow d f) (r : 𝓡) : Voice slow d (r • f) :=
  ⟨h.toClearEcho.smul r, fun hs => by rw [d.osc.map_smul_of_tower, h.simple hs, smul_zero]⟩

end

theorem call {p : Plain} (hp : Clear slow d.qRate p) : Voice slow d (call p) :=
  ⟨hp.call, fun _ => d.osc_call p⟩

theorem one : Voice slow d 1 := by
  rw [← call_one]
  exact .call (.one d.one_le_qRate)

theorem sing {p : Skin} (hp : Clean slow p) : Voice slow d (sing p) :=
  .call (hp.castSkin d.one_le_qRate)

theorem mul (h : Voice slow d f) (h' : Voice slow d g) : Voice slow d (f * g) := by
  refine ⟨h.toClearEcho.mul h'.toClearEcho, fun hs => ?_⟩
  have hf := h.simple hs
  rw [d.osc_apply, sub_eq_zero] at hf
  rw [hf, d.osc_call_mul, h'.simple hs, mul_zero]

theorem pow (h : Voice slow d f) (n : ℕ) : Voice slow d (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem strideE (h : Voice slow d f) : Voice slow d (strideE f) :=
  ⟨h.toClearEcho.strideE,
    fun hs => by rw [d.osc_strideE, h.simple hs, LayerCharging.strideE.map_zero]⟩

theorem rot (h : Voice slow d f) : Voice slow d (d.rot f) := by
  refine ⟨h.toClearEcho.rot, fun hs => ?_⟩
  rw [← d.rot_osc, h.simple hs, d.rot.map_zero, d.osc.map_zero]

theorem spine (h : Voice slow d f) {k : Plain} (hk : Clear slow d.qRate k) :
    Voice slow d (spine d k f) :=
  h.strideE.add ((call hk).mul h.rot)

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem relax (h : Voice slow d f) : Voice false d f :=
  ⟨h.toClearEcho.relax, nofun⟩

end Voice

theorem isClosed_voice : IsClosed {f | Voice slow d f} := by
  rw [show {f | Voice slow d f} = {f | ClearEcho slow d f} ∩
    {f | slow = true → d.osc f = 0} from
    Set.ext fun _ => ⟨fun h => ⟨h.toClearEcho, h.simple⟩, fun h => ⟨h.1, h.2⟩⟩]
  refine isClosed_clearEcho.inter ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq d.osc.continuous continuous_const

/-! The rotation (angle derivative) can be expensive in the fast
oscillation class. But it doesn't affect the mean. -/

namespace ClearAux

theorem rot_token (hf : ClearAux slow d f) (h : Token d x f a M)
    (hb : a ≤ b) (hb' : d.Bare ∨ a * scalePowerNorm 1.001 ≤ b) :
    Token d x (d.rot f) b M where
  nonneg := h.nonneg.trans hb
  avg := by rw [hf.avg_rot, TrigonometricField.zero_apply, norm_zero]; exact h.nonneg'
  osc := by
    rw [hf.osc_rot, ← d.rot_osc]
    rcases hb' with bare | expensive
    · exact (hf.osc.rot_at_bare bare h.osc).mono
        (mul_le_mul_of_nonneg_right hb h.nonneg')
    · refine (hf.osc.rot_at h.osc).mono ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right expensive h.nonneg'

theorem spine_token (hf : ClearAux slow d f)
    (h : ∀ z, ‖z - Frame.z x‖ < ‖MovingLoop.g (point x)‖⁻¹ → Token d (Frame.setZ x z) f a M)
    {k : Plain} (hk : ‖k‖ ≤ 1)
    (hb : a ≤ b) (hb' : d.Bare ∨ a * scalePowerNorm 1.001 ≤ b) :
    Token d x (spine d k f) b M := by
  have hw := h (Frame.z x) (by
    rw [sub_self, norm_zero]
    exact inv_pos.mpr (zero_lt_one.trans_le (MovingLoop.one_le_g _)))
  rw [Frame.setZ_same] at hw
  have stride_cost : Token d x (LayerCharging.strideE f) a M := by
    refine ⟨hw.nonneg, ?_, ?_⟩
    · rw [d.avg_strideE]
      exact hf.avg.toSilk.stride_bound hw.mem fun z hz => (h z hz).avg
    · rw [d.osc_strideE]
      exact hf.osc.strideE_at hw.mem fun z hz => (h z hz).osc
  apply (stride_cost.weaken hb le_rfl).add
  simpa only [one_mul] using
    (hf.rot_token hw hb hb').call_mul ((k.norm_apply_le x).trans hk)

theorem avg_spine (hf : ClearAux slow d f) (k : Plain) :
    d.avg (spine d k f) = stride (d.avg f) := by
  rw [spine, d.avg.map_add, d.avg_strideE, d.avg_call_mul, hf.avg_rot, mul_zero, add_zero]

end ClearAux

theorem spine_call (d : Dial) (k p : Plain) :
    spine d k (call p) = call (stride p) := by
  rw [spine, strideE_call, d.rot_call, mul_zero, add_zero]

theorem spine_sing (d : Dial) (k : Plain) (p : Skin) :
    spine d k (sing p) = sing (stride p) := by
  rw [sing_def, spine_call, stride_fromSkin]; rfl

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem spine_add (d : Dial) (k : Plain) (f g : Echo) :
    spine d k (f + g) = spine d k f + spine d k g := by
  rw [spine, strideE.map_add, d.rot.map_add, mul_add, add_add_add_comm, spine, spine]

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
