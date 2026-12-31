module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameHigh
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Ret
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Root
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Normalized periodic slots

Baseline solution and injectivity of the homogeneous pinned linearization.
With the normalized frame constructed, the voice ODE is affine with
exponentially stable linear part by hypothesis. Injectivity follows by
the frame variation formula: in action coordinates homogeneous periodic
variations can only be neutral, and pins eliminate these modes too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open StableAttractors.Extensions
open scoped EO

open Cyl ER _root_.Filter Topology

variable {c : Config} {f : Frozen} {g : TenF} {v : Rates} {L : ℝ} {m : Mark}

lemma smaller {x : X 4} (hx : x ∈ tube 0.3) : x ∈ tube 0.35 :=
  le_trans hx (by norm_num : (0.3 : ℝ) ≤ 0.35)

lemma pose_inside {p : Pose c} (hp : p.Valid) (t : ℝ) : p.event t ∈ tube 0.35 :=
  smaller (hp.event_mem t)

lemma event_shift (p : Pose c) (t L : ℝ) :
    p.event (t+L) = p.event t + X.cons L 0 := by
  funext i; cases i using Fin.cases <;> simp [Pose.event]

lemma periodic_tape {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} (hf : Periodic f L) (n : ℕ) :
    Periodic (tape n f) L :=
  fun x => funext fun _ => Function.Periodic.pds hf _ x

namespace Medium
variable {k : ℕ∞} (h : Medium k f g L)
include h

lemma lower {j} (hj : j ≤ k) : Medium j f g L :=
  { h with
    reg := fun x hx => (h.reg x hx).lower hj
    data_reg := fun x hx => (h.data_reg x hx).lower hj }

lemma use (hv : Good c v) (t : ℝ) {s : Slots c} (hs : s.Valid) : Usable k f g v t s :=
  ⟨hv, hs, h.temporal _ (pose_inside hs t),
   h.reg _ (pose_inside hs t), h.data_reg _ (pose_inside hs t)⟩

lemma temporalAt {x} (hx : x ∈ tube 0.35) : TemporalAt k (tensor g) x :=
  ⟨RootCalc.un (h.reg x hx),
    (h.reg x hx).continuousAt.eventually (temporal_eventually (h.temporal x hx))⟩

lemma domain (hk : c.arity+3 ≤ k) (hv : Good c v) : FrameDomain c (tensor g) L where
  pos := h.pos
  periodic := fun _ => congrArg unpack (h.periodic _)
  good _ hx := by
    have he : c.N ≤ c.arity := by have := hv.deep; unfold Config.arity; omega
    exact (h.lower (by enat_omega)).temporalAt (smaller hx)
  one := hv.one

lemma normal (hk : c.arity+3 ≤ k) (hm : IsMark (tensor g) L m) (hv : Good c m.v)
    (z : ℝ → Frame c) :
    Normal (tensor g) L m z ↔ z = canonical c (tensor g) L m :=
  FrameHigh.normal (h.domain hk hv) hm hv z

lemma velocity_periodic (hk : (c.arity : ℕ∞) ≤ k) (hv : Good c v) {s : Slots c} (hs : s.Valid)
    (t : ℝ) : velocity f g v (t+L) s = velocity f g v t s := by
  rw [velocity_eq ((h.lower hk).use hv _ hs), velocity_eq ((h.lower hk).use hv _ hs), event_shift,
    periodic_tape h.periodic, periodic_tape h.data_periodic]

end Medium

lemma periodic_past {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} (hl : 0 < L) (hp : Function.Periodic u L) (hc : Continuous u)
    (t : ℝ) : Ode.Past u t := by
  refine ⟨fun _ _ => (contDiff_zero.mpr hc).contDiffAt, ?_⟩
  obtain ⟨C, bd⟩ := (hp.compact_of_continuous hl.ne' hc).exists_bound_of_continuousOn
    continuousOn_id
  exact ⟨C, fun r _ => bd _ (Set.mem_range_self r)⟩

lemma VoiceStable.past {z : ℝ → Frame c} (h : VoiceStable f g v z) (t : ℝ) :
    Ode.Stable (voiceA f g v z) t := by
  obtain ⟨δ, hδ, C, hC⟩ := h.decay
  exact ⟨fun _ _ => (contDiff_zero.mpr h.cont).contDiffAt,
    δ, hδ, C, fun _ _ _ => hC _ _⟩

namespace CanonBase
variable (h : CanonBase c f g L m)
include h

local notation "z" => canonical c (tensor g) L m
local notation "A" => voiceA f g m.v z
local notation "b" => fun t => voiceVel f g m.v t (z t, 0)
local notation "S" => canonicalSlots c f g L m

lemma normal : Normal (tensor g) L m z :=
  (h.medium.normal le_rfl h.mark h.good z).mpr rfl

lemma frame_eq {s : ℝ → Slots c} (hs : NormalSlots f g L m s) :
    (fun t => (s t).1) = z :=
  (h.medium.normal le_rfl h.mark h.good _).mp hs.frame

lemma usable_z (t) (y) : Usable c.arity f g m.v t (z t, y) :=
  (h.medium.lower (by enat_omega)).use h.good _ (h.normal.valid _)

lemma affine (t) (y) : voiceVel f g m.v t (z t, y) = A t y + (b) t := by
  rw [voiceVel_eq (h.usable_z t y), add_comm]
  rfl

lemma per (t) (y) : voiceVel f g m.v (t+L) (z (t+L), y) = voiceVel f g m.v t (z t, y) := by
  rw [h.normal.periodic]
  exact congrArg Prod.snd (h.medium.velocity_periodic (by enat_omega) h.good
    (h.usable_z t y).valid t)

lemma past (t : ℝ) : Ode.Past (b) t := by
  refine periodic_past h.medium.pos (fun u => h.per u 0) (continuous_iff_continuousAt.mpr ?_) t
  intro r
  have hu := h.usable_z r 0
  have hc := velocity_reg (k := 0) (by rwa [zero_add] : Usable (0+c.arity) f g m.v r (z r, 0))
  have ht : ContinuousAt (fun t => (m.v, t, z t, (0 : Voices c))) r :=
    continuousAt_const.prodMk <| continuousAt_id.prodMk
      ((h.normal.deriv r).continuousAt.prodMk continuousAt_const)
  exact (hc.snd.continuousAt.tendsto.comp ht.tendsto)

lemma ret_per : Function.Periodic (Ode.ret A (b)) L := by
  have ma : Function.Periodic A L := by
    intro t
    ext1 y
    have := h.per t y
    rw [h.affine, h.affine t y] at this
    dsimp only at this
    rw [h.per] at this
    exact add_right_cancel this
  exact fun t => Ode.ret_shift (fun u _ => ⟨ma u, h.per u 0⟩) t (lt_add_one t)

/-- Solve over the normalized frame by retarded inversion. -/
lemma full : NormalSlots f g L m S := by
  apply Classical.epsilon_spec
  refine ⟨fun t => (z t, Ode.ret A (b) t), h.normal,
    (fun t => Prod.ext (h.normal.periodic t) (h.ret_per t)), fun t => ?_⟩
  conv => arg 2; unfold velocity; rw [h.affine]
  exact (h.normal.deriv t).prodMk ((h.stable.past t).hasDerivAt (h.past t))

lemma voice_eq {s : ℝ → Slots c} (hs : NormalSlots f g L m s) (t : ℝ) :
    (s t).2 = Ode.ret A (b) t := by
  let y r := (s r).2
  have hy (r) : HasDerivAt y (A r (y r) + (b) r) r := by
    rw [← h.affine, ← h.frame_eq hs]
    exact (hs.deriv r).snd
  exact (h.stable.past t).eq_ret (h.past t) (fun r _ => (hy r).hasDerivWithinAt)
    (periodic_past h.medium.pos (hs.periodic.comp Prod.snd)
      (continuous_iff_continuousAt.mpr fun _ => (hy _).continuousAt) t).2

lemma eq_full {s : ℝ → Slots c} (hs : NormalSlots f g L m s) : s = S :=
  funext fun t => Prod.ext
    (congrFun ((h.frame_eq hs).trans (h.frame_eq h.full).symm) t)
    ((h.voice_eq hs t).trans (h.voice_eq h.full t).symm)

lemma valid (t) : (S t).Valid := h.full.frame.valid t

lemma usable {k : ℕ∞} (hk : k ≤ c.arity+3) (t) :
    Usable k f g m.v t (S t) :=
  (h.medium.lower hk).use h.good t (h.valid t)

lemma voice_zero {y : ℝ → Voices c} (hp : Function.Periodic y L)
    (hy : ∀ t, HasDerivAt y (A t (y t)) t) (t) : y t = 0 := by
  have hz := periodic_past (u := fun _ => (0 : Voices c)) h.medium.pos (fun _ => rfl)
    continuous_const t
  rw [(h.stable.past t).eq_ret hz (fun r _ => by simpa using (hy r).hasDerivWithinAt)
    (periodic_past h.medium.pos hp (continuous_iff_continuousAt.mpr fun _ =>
      (hy _).continuousAt) t).2]
  exact ((h.stable.past t).eq_ret hz
    (fun r _ => by simpa using (hasDerivAt_const r _).hasDerivWithinAt) hz.2).symm

end CanonBase

namespace Pin

/-- A periodic solution of the homogeneous tangent equation (in action coordinates)
can have no rate variation and must be pure dilation/rotation. -/
lemma neutral (hv : Good c v) (hl : 0 < L)
    {A : ℝ → Frame c →L[ℝ] Frame c} (ha : ∀ t, ∃ P, FrameMatrix v P (A t))
    {dv : Rates} {y : ℝ → Frame c} (hp : Function.Periodic y L)
    (hy : ∀ t, HasDerivAt y (A t (y t) - target c dv) t) :
    dv = 0 ∧ ∃ w, ∀ t, y t = target c w := by
  have yp : y L = y 0 := by simpa using hp 0
  have nonneutral := hv.nonneutral ha hy fun r hr d =>
    Twist.homog.zero_real d (congrArg r.get yp) hl.ne' hr
  have eq (t) := hv.target_of_support (y t) (fun r hr => nonneutral r hr t)
  let p t := y t + t • target c dv
  have d (t) : HasDerivAt p 0 t := by
    obtain ⟨_, m⟩ := ha t
    have := (hy t).add ((hasDerivAt_id' t).smul_const (target c dv))
    rw [← eq t, m.neutral, one_smul, sub_add_cancel] at this
    exact this
  have he (t) := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) t 0
  have hz : target c dv = 0 := by
    simpa [p, yp, hl.ne'] using he L
  constructor
  · rw [← hv.select_target dv, hz,
      show (0 : Frame c) = target c 0 by rw [← targetL_apply, map_zero], hv.select_target]
  · exact ⟨hv.select (y 0), fun t => by simpa [p, hz, eq] using he t⟩

/-- If we also impose pin readings, even the neutral modes disappear. -/
lemma frame {G : GField} (dom : FrameDomain c G L) (hv : Good c m.v)
    {z : ℝ → Frame c} (hz : Normal G L m z)
    {dv : Rates} {y : ℝ → Frame c} (hp : Function.Periodic y L)
    (hy : ∀ t, HasDerivAt y (linFrameVel G 0 m.v dv t (z t) (y t)) t)
    (pin : (y 0).pin = 0) : dv = 0 ∧ ∀ t, y t = 0 := by
  let A t := (z t).coeff G m.v t
  let u t := (z t).action (y t)
  have temp (t) := dom.good _ (Pose.Valid.event_mem (hz.valid t) t)
  have ma (t) : ∃ P, FrameMatrix m.v P (A t) :=
    ⟨_, (Frame.aligned (hz.valid t) m.v (temp t)).matrix hv.large⟩
  have d (t) : HasDerivAt u (A t (u t) - target c dv) t :=
    hasDerivAt_action (hz.valid t) hv.large (temp t) (hz.deriv t) (hy t)
  have per : Function.Periodic u L := fun t => by dsimp only [u]; rw [hz.periodic, hp]
  obtain ⟨e, w, hw⟩ := neutral hv dom.pos ma per d
  have y_eq (t) : y t = (z t).unaction (target c w) := by
    rw [← hw]; exact ((hz.valid t).frameUnaction_action _).symm
  rw [y_eq, (hz.valid 0).pin_neutral hv.one,
    show (z 0).1.slope = 1 from congrFun hz.pin 0,
    show (z 0).1.axes 0 0 = 1 from congrFun hz.pin 1,
    show (z 0).1.axes 1 1 = 1 from congrFun hz.pin 2,
    one_mul, one_mul, one_mul] at pin
  have : w = 0 := by
    funext i
    have := congrFun pin i
    fin_cases i <;> exact this
  exact ⟨e, fun t => by
    rw [y_eq, this, ← targetL_apply, map_zero, ← (hz.valid t).frameIso_symm_apply, map_zero]⟩

end Pin

namespace CanonBase
variable (h : CanonBase c f g L m)
include h

local notation "S" => canonicalSlots c f g L m

lemma kernel {dv} {ds} (s : SlotResponse f g m.v L S 0 dv ds) :
    dv = 0 ∧ ds = 0 := by
  obtain ⟨rfl, he⟩ := Pin.frame (h.medium.domain le_rfl h.good) h.good
    h.full.frame (dv := dv) (s.periodic.comp Prod.fst) (fun t => by
      apply (s.deriv t).fst_val.congr_deriv
      exact (linVelocity_hasDerivAt (h.usable (by enat_omega) t)
        (dg := 0) contDiffAt_const dv (ds t)).fst_val.deriv.symm) s.pin
  have hz := h.voice_zero (s.periodic.comp Prod.snd) (fun t => by
    have d := (s.deriv t).snd_val
    rw [show ds t = (0, (ds t).2) from Prod.ext (he t) rfl,
      linVelocity_voice (h.usable (by enat_omega) t)] at d
    rw [← h.frame_eq h.full]; exact d)
  exact ⟨rfl, funext fun t => Prod.ext (he t) (hz t)⟩

lemma response_sub {dg dh : TenF}
    (hd : COn (c.arity+3) dg (tube 0.35)) (he : COn (c.arity+3) dh (tube 0.35))
    {dv dw} {ds dt} (r : SlotResponse f g m.v L S dg dv ds) (s : SlotResponse f g m.v L S dh dw dt) :
    SlotResponse f g m.v L S (dg - dh) (dv - dw) (ds - dt) := by
  refine ⟨r.periodic.sub s.periodic, fun t => ?_, ?_⟩
  · have hu := h.usable (k := c.arity+1) (by enat_omega) t
    have j : (S t).pose.event t ∈ tube 0.35 := pose_inside hu.valid t
    have d := (hd _ j).lower (l := c.arity+1) (by enat_omega)
    have e := (he _ j).lower (l := c.arity+1) (by enat_omega)
    have := (r.deriv t).sub (s.deriv t)
    rw [linVelocity_eq hu d, linVelocity_eq hu e, ← map_sub] at this
    change HasDerivAt _ (linVelocity _ _ (fun x => dg x - dh x) _ _ _ _ _) _
    rw [linVelocity_eq hu (d.sub e), tape_sub (d.lower le_self_add) (e.lower le_self_add)]
    simpa only [Prod.mk_sub_mk, sub_self] using! this
  · rw [Pi.sub_apply, Prod.fst_sub, ← Frame.pinL_apply, map_sub,
      Frame.pinL_apply, Frame.pinL_apply, r.pin, s.pin, sub_self]

lemma equal {dg : TenF} (hd : COn (c.arity+3) dg (tube 0.35))
    {dv dw} {ds dt}
    (r : SlotResponse f g m.v L S dg dv ds)
    (s : SlotResponse f g m.v L S dg dw dt) : dv = dw ∧ ds = dt := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := ds)]
  apply h.kernel
  simpa only [sub_self] using h.response_sub hd hd r s

end CanonBase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
