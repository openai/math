module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CanonVoice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Sut
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Shooting periodic slots

Augment state by a parameter along a metric variation line and the
four rates. Aim map: parameter, pin readings, and slot seam defect.
Its derivative at the normalized solution is bijective, by pinned
linearization uniqueness. We calculate the response by the inverse
derivative followed by the derivative of the trajectory map.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Shot

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped EO
open Cyl ER Filter Topology Ode

abbrev Xs (c : Config) := (ℝ × Rates) × Slots c

variable {c : Config}

structure Data where
  f : Frozen
  g : TenF
  d : TenF

namespace Data

variable (b : Data)

def metric (e : ℝ) := b.g + e • b.d

lemma center : b.metric 0 = b.g := by simp [metric]

/-- Use the tape version (so globally periodic in time, even outside the
usable region). The added state variables have zero velocity. -/
def rhs (t : ℝ) (x : Xs c) : Xs c :=
  let loc := x.2.pose.event t
  (0, velocityTape (tape _ b.f.data loc) (tape _ (b.metric x.1.1) loc) x.1.2 x.2)

def path (x : Xs c) (t : ℝ) : Xs c := flow b.rhs 0 t x

lemma path_zero (x : Xs c) : b.path x 0 = x := flow_self

def aim (L : ℝ) (x : Xs c) : Xs c :=
  ((x.1.1, Frame.pinL x.2.1), (b.path x L).2 - x.2)

def base (L : ℝ) (m : Mark) (t : ℝ) : Xs c :=
  ((0, m.v), canonicalSlots c b.f b.g L m t)

def lin (L : ℝ) (m : Mark) : Xs c →L[ℝ] Xs c :=
  fderiv ℝ (b.aim L) (b.base L m 0)

def start (L : ℝ) (m : Mark) : Xs c :=
  (b.lin L m).inverse ((1, 0), 0)

def dpath (x w : Xs c) (t : ℝ) := fderiv ℝ (flow b.rhs 0 t) x w

def variation (L : ℝ) (m : Mark) : ℝ → Xs c :=
  b.dpath (b.base L m 0) (b.start L m)

def goal (e : ℝ) : Xs c := ((e, ![1, 1, 1, 0]), 0)

lemma rhs_eq {t : ℝ} {x : Xs c}
    (hu : Usable c.arity b.f (b.metric x.1.1) x.1.2 t x.2) :
    b.rhs t x = (0, velocity b.f (b.metric x.1.1) x.1.2 t x.2) := by
  rw [velocity_eq hu]; rfl

lemma keep {x : Xs c} {t} (h : Flows b.rhs 0 t x) :
    (b.path x t).1 = x.1 := by
  let I := {u | Flows b.rhs 0 u x}
  have d (u) (hu : u ∈ I) : HasDerivAt (fun s => (b.path x s).1) 0 u :=
    (Flows.hasDerivAt hu).fst
  calc
    _ = (b.path x 0).1 :=
      isOpen_flows.is_const_of_deriv_eq_zero ordConnected_flows.isPreconnected
        (fun _ hu => (d _ hu).differentiableAt.differentiableWithinAt)
        (fun _ hu => (d _ hu).deriv) h h.start.flows
    _ = _ := by rw [path_zero]

lemma keep_lin {x : Xs c} {t} (h : Flows b.rhs 0 t x)
    (hd : DifferentiableAt ℝ (flow b.rhs 0 t) x) (w) :
    (b.dpath x w t).1 = w.1 := by
  have hf := ((Run.line x w).map hd).der.fst
  refine HasDerivAt.unique hf (HasDerivAt.congr_of_eventuallyEq (Run.line x w).der.fst ?_)
  have e := (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds
    ((tendsto_const_nhds (x := t)).prodMk_nhds (Run.line x w).tend)
  exact (e.eventually h.eventually).mono fun _ hu => b.keep hu

end Data
open Shot.Data ER.Data

structure SetUp (c : Config) (b : Data) (L : ℝ) (m : Mark) : Prop where
  base : CanonBase c b.f b.g L m
  reg : COn (c.arity+3) b.d (tube 0.35)
  periodic : Periodic b.d L

variable {b : Data} {L : ℝ} {m : Mark}

local notation "B" => Data.base (c := c) b L m
local notation "S" => canonicalSlots c b.f b.g L m

namespace SetUp
open scoped Est
variable (h : SetUp c b L m)
include h

lemma metric_per (e : ℝ) : Periodic (b.metric e) L :=
  fun x => by simp only [metric, Pi.add_apply, Pi.smul_apply, h.base.medium.periodic x, h.periodic x]

lemma rhs_per : Function.Periodic (b.rhs (c := c)) L := by
  intro t; funext x
  simp only [rhs, event_shift]
  rw [periodic_tape (h.metric_per _), periodic_tape h.base.medium.data_periodic]

lemma per : Function.Periodic B L := by
  intro t; dsimp only [Data.base]; rw [h.base.full.periodic]

lemma usable (t) : Usable (1+c.arity) b.f (b.metric (B t).1.1) (B t).1.2 t (B t).2 := by
  dsimp only [Data.base]; rw [center]; exact h.base.usable (by enat_omega) t

lemma germ (t) :
    Function.uncurry b.rhs =ᶠ[𝓝 (t, B t)]
      (fun q => (0, velocity b.f (b.metric q.2.1.1) q.2.1.2 q.1 q.2.2)) ∧
    CAt 1 (Function.uncurry b.rhs) (t, B t) := by
  have hu := h.usable t
  have hg : CAt (1+c.arity) (Function.uncurry b.metric) (0, (S t).pose.event t) := by
    have e : (S t).pose.event t ∈ tube 0.35 := pose_inside hu.valid t
    have := h.base.medium.reg _ e
    have := h.reg _ e
    unfold Function.uncurry metric
    est
  have hf := CAt.thenPost (x := ((0 : ℝ), (S t).pose.event t)) contDiffAt_snd hu.data
  have hc : CAt 1 (fun q => (q.2.1.1, q.2.1.2, q.1, q.2.2)) (t, B t) := by est
  have hv := velocity_family_reg (f := fun _ => b.f) hu hf hg
  have ev := hc.continuousAt.eventually (usable_family_ev (f := fun _ => b.f) hu (by simp) hf hg)
  have e := ev.mono fun _ hp => b.rhs_eq (hp.of_le (by enat_omega))
  exact ⟨e, (contDiffAt_const.prodMk (hc.thenPost hv)).congr_of_eventuallyEq e⟩

lemma orbit : Sut.Orbit b.rhs B where
  reg t := (h.germ t).2
  der t := by
    rw [b.rhs_eq ((h.usable t).of_le (by enat_omega))]
    dsimp only [Data.base]
    rw [center]
    exact (hasDerivAt_const ..).prodMk (h.base.full.deriv _)

lemma aim : b.aim L (B 0) = goal 0 := by
  have e : B L = B 0 := by simpa using h.per 0
  rw [Data.aim, path, h.orbit.eq, e, sub_self, Frame.pinL_apply]
  exact Prod.ext (Prod.ext rfl h.base.full.frame.pin) rfl

lemma aim_reg : CAt 1 (b.aim L) (B 0) := by
  have d : CAt 1 (fun x => b.path x L) (B 0) := h.orbit.smooth L
  unfold Data.aim; est

lemma aim_lin (w) :
    b.lin L m w =
      ((w.1.1, w.2.1.pin), (b.dpath (B 0) w L).2 - w.2) := by
  let y (r : ℝ) := B 0 + r • w
  have d := Run.line (B 0) w
  have dh : HasDerivAt (fun r => b.path (y r) L) (b.dpath (B 0) w L) 0 :=
    (d.map (h.orbit.smooth L).diff1).der
  have pin : HasDerivAt (fun r => Frame.pinL (y r).2.1) w.2.1.pin 0 := by
    rw [← Frame.pinL_apply]
    exact Frame.pinL.hasFDerivAt.comp_hasDerivAt _ d.der.snd.fst
  refine (d.map h.aim_reg.diff1).der.unique ?_
  exact (HasDerivAt.prodMk d.der.fst.fst pin).prodMk (HasDerivAt.sub dh.snd d.der.snd)

lemma rhs_lin (t) (w : Xs c) :
    (fderiv ℝ (b.rhs t) (B t) w).2 =
    linVelocity b.f b.g (w.1.1 • b.d) m.v w.1.2 t (S t) w.2 := by
  have d := Run.line (B t) w
  symm
  apply HasDerivAt.deriv
  have dc := (d.map (h.orbit.reg t).right.diff1).der
  refine HasDerivAt.congr_of_eventuallyEq dc.snd ?_
  filter_upwards [(tendsto_const_nhds.prodMk_nhds d.tend).eventually (h.germ t).1] with r e
  rw [e]; simp [metric, Data.base, smul_smul]

lemma response {a : ℝ} {w : Xs c} (hw : b.lin L m w = ((a, 0), 0)) :
    w.1.1 = a ∧ SlotResponse b.f b.g m.v L S (a • b.d) w.1.2
      (fun t => (b.dpath (B 0) w t).2) := by
  rw [h.aim_lin] at hw
  rcases Prod.mk.inj hw with ⟨he, hs⟩
  rcases Prod.mk.inj he with ⟨rfl, hp⟩
  let u t := b.dpath (B 0) w t
  have h0 : u 0 = w := Sut.tangent_zero ..
  have hk t : (u t).1 = w.1 :=
    b.keep_lin (h.orbit.flows t) (h.orbit.smooth t).diff1 w
  have hd : u L = w := Prod.ext (hk L) (sub_eq_zero.mp hs)
  have per : Function.Periodic u L :=
    h.orbit.tangent_per h.rhs_per (by simpa using h.per 0) w hd
  refine ⟨rfl, per.comp (fun x => x.2), fun t => ?_, ?_⟩
  · rw [← hk t]
    change HasDerivAt _ (linVelocity _ _ _ _ _ _ _ (u t).2) t
    rw [← h.rhs_lin]
    exact (h.orbit.tangent_der w t).snd
  · change (u 0).2.1.pin = 0
    rw [h0]; exact hp

lemma invertible : (b.lin (c := c) L m).IsInvertible := by
  have hi : Function.Injective (b.lin (c := c) L m) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨e, r⟩ := h.response (a := 0) hw
    rw [zero_smul] at r
    obtain ⟨v, s⟩ := h.base.kernel r
    have se := congrFun s 0
    dsimp only [dpath] at se
    rw [Sut.tangent_zero] at se
    exact Prod.ext (Prod.ext e v) se
  have hs := (LinearMap.injective_iff_surjective (f := (b.lin (c := c) L m).toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

lemma response_spec :
    SlotResponse b.f b.g m.v L S b.d (b.start (c := c) L m).1.2
      (fun t => (b.variation L m t).2) := by
  have := (h.response (w := b.start L m) (h.invertible.self_apply_inverse _)).2
  rwa [one_smul] at this

lemma d_slots :
    dSlots c b.f b.g L m b.d = fun t => (b.variation L m t).2 := by
  have hw : ∃ v, SlotResponse b.f b.g m.v L S b.d v (dSlots c b.f b.g L m b.d) := by
    apply Classical.epsilon_spec (p := fun y => ∃ v, SlotResponse b.f b.g m.v L S b.d v y)
    exact ⟨_, _, h.response_spec⟩
  obtain ⟨_, s⟩ := hw
  exact (h.base.equal h.reg s h.response_spec).2

end SetUp

/-- Certificate that a nearby shoot succeeds at the shifted metric. -/
structure Hit (b : Data) (L : ℝ) (x : Xs c) (e : ℝ) : Prop where
  first : x.1.1 = e
  per : Function.Periodic (b.path x) L
  valid : ∀ t, (b.path x t).2.Valid
  pin : (b.path x 0).2.1.pin = ![1, 1, 1, 0]
  good : Good c x.1.2
  med : Medium (c.arity+3) b.f (b.metric e) L
  der (t : ℝ) : HasDerivAt (fun u => (b.path x u).2)
    (velocity b.f (b.metric e) x.1.2 t (b.path x t).2) t

lemma SetUp.hit (h : SetUp c b L m)
    {x : Xs c} {e}
    (med : Medium (c.arity+3) b.f (b.metric e) L)
    (aim : b.aim L x = goal e)
    (good : Good c x.1.2)
    (flow : Flows b.rhs 0 L x)
    (valid : ∀ t ∈ Set.Icc 0 L, (b.path x t).2.Valid) :
    Hit b L x e := by
  rcases Prod.mk.inj aim with ⟨hx, ends⟩
  rcases Prod.mk.inj hx with ⟨rfl, pin⟩
  have endEq : b.path x L = x := Prod.ext (b.keep flow) (sub_eq_zero.mp ends)
  obtain ⟨flows, per⟩ := Sut.stitch h.rhs_per med.pos flow endEq
  change Function.Periodic (b.path x) L at per
  have val (t) : (b.path x t).2.Valid := by
    obtain ⟨u, hu, eq⟩ := per.exists_mem_Ico med.pos t 0
    rw [eq]; rw [zero_add] at hu; exact valid u ⟨hu.1, hu.2.le⟩
  refine ⟨rfl, per, val, (by rw [path_zero, ← Frame.pinL_apply]; exact pin), good, med, fun t => ?_⟩
  have hu : Usable c.arity b.f (b.metric (b.path x t).1.1) (b.path x t).1.2 t (b.path x t).2 := by
    rw [b.keep (flows t)]; exact (med.lower (by enat_omega)).use good t (val t)
  have d : HasDerivAt (b.path x) (b.rhs t (b.path x t)) t := (flows t).hasDerivAt
  rw [b.rhs_eq hu, b.keep (flows t)] at d
  exact d.snd

variable {x : Xs c} {e : ℝ}

lemma Hit.framed (h : Hit b L x e) :
    Framed (tensor (b.metric e)) L x.1.2 (fun t => (b.path x t).2.1) :=
  ⟨h.per.comp (fun u => u.2.1), h.valid, fun t => (h.der t).fst, h.good.ordered⟩

lemma SetUp.framed (h : SetUp c b L m) :
    Framed (tensor b.g) L m.v (fun t => (S t).1) :=
  ⟨h.base.full.frame.periodic, h.base.full.frame.valid, h.base.full.frame.deriv, h.base.good.ordered⟩

lemma SetUp.hit_base (h : SetUp c b L m) (hit : Hit b L x 0)
    (tr : Tracks m (fun t => (b.path x t).2.1)) (v : m.v = x.1.2) :
    x = B 0 := by
  have s : NormalSlots b.f b.g L m (fun t => (b.path x t).2) := by
    have fr := hit.framed
    have d := hit.der
    rw [center, ← v] at fr d
    exact ⟨⟨fr.periodic, fr.valid, fr.deriv, tr, hit.pin⟩, hit.per.comp (fun u => u.2), d⟩
  have hs := congrFun (h.base.eq_full s) 0
  rw [path_zero] at hs
  exact Prod.ext (Prod.ext hit.first v.symm) hs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Shot
