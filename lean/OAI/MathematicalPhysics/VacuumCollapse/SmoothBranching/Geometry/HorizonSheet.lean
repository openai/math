module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial

/-!
# Lifted radial sheet and rates

For local persistence of a regular null horizon and rate estimates.
Ac1.1–Ac2.1 (strict and at pin), Za4.1–Za4.3 (gentle).

Convention: blocks from `s` to `t`. When measuring rates of attraction,
`σ : ℝ` (+1 or −1) indicates the direction (large `σ*(t-s)`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false
noncomputable section

open Bichar
open scoped ContDiff

@[ext]
structure Sheet where
  /-- At (time, angle) return (radius, spatial covector of unit Euclidean length). -/
  state : ℝ × V 3 → ℝ × V 3
  deriving Inhabited

namespace Sheet

/-- State and angle to phase. -/
def toPhase (x : V 3) (z : ℝ × V 3) : Phase := (z.1 • angle x, z.2)

def toState (e : Phase) : ℝ × V 3 := (rad e.1, e.2)

variable (h : Sheet)

def r (s : ℝ) (x : V 3) : ℝ := (h.state (s, x)).1
def p (s : ℝ) (x : V 3) : V 3 := (h.state (s, x)).2

def radGraph : RadGraph := ⟨fun q => h.r q.1 q.2⟩

/-- Uses `angle` in position, to keep angular differentials projected. -/
def phase (s : ℝ) (x : V 3) : Phase := toPhase x (h.state (s, x))

def pt (s : ℝ) (x : V 3) : V 4 := tx s (h.phase s x).1

abbrev gap := h.radGraph.gap

/-- Radial crossing factor at angle x.
Bichar wav signs, not the generator covector sign in Ac. -/
def facing (s : ℝ) (x : V 3) : ℝ := h.p s x ⬝ᵥ angle x

def shift (a : ℝ) : Sheet := ⟨fun q => h.state (q.1 + a, q.2)⟩

def Canonical : Prop :=
  ∀ s x, h.state (s, angle x) = h.state (s, x)

def Reg (m : ℕ∞ω) : Prop :=
  ∀ s, ∀ ⦃x⦄, rad x = 1 → ContDiffAt ℝ m h.state (s, x)

/-- State difference at fixed angle, with *no* normalization of covector here. -/
def defect (s : ℝ) (e : Phase) : ℝ × V 3 :=
  toState e - h.state (s, angle e.1)

variable (g : Met)

def cov (s : ℝ) (x : V 3) : V 4 :=
  Bichar.cov g s (h.phase s x)

/-- Map on angles. -/
def step (s : ℝ) (x : V 3) (t : ℝ) : V 3 :=
  angle (pRay g s (h.phase s x) t).1

/-- Valid on all times. -/
structure Valid : Prop where
  canonical : h.Canonical
  pos (s x) : 0 < h.r s x
  unit (s x) : rad (h.p s x) = 1
  facing_ne (s x) : h.facing s x ≠ 0
  reg : h.Reg 2
  conormal (s x v) :
    h.cov g s x ⬝ᵥ v = h.facing s x * fderiv ℝ h.gap (h.pt s x) v
  lives (s x t) : Lives g s (h.phase s x) t
  invariant (s x t) :
    pRay g s (h.phase s x) t = h.phase t (h.step g s x t)

/-- Common positive period of both sheet and metric. -/
structure Periodic (P : ℝ) : Prop where
  pos : 0 < P
  metric : Bichar.shift P g = g
  sheet : h.shift P = h

/-- Variation in state off the sheet, differentiated at fixed initial angle,
relative to the sheet at the output angle. Represents the normal quotient derivative,
plus a redundant covector scale component (killed on input). -/
def normal (s : ℝ) (x : V 3) (t : ℝ) : ℝ × V 3 →L[ℝ] ℝ × V 3 :=
  fderiv ℝ (fun z => h.defect t (pRay g s (toPhase x z) t)) (h.state (s, x))

def jac (s : ℝ) (x : V 3) (t : ℝ) : V 3 →L[ℝ] V 3 :=
  fderiv ℝ (fun y => h.step g s y t) x

/-- Norm of forward angular Jacobian. -/
def b (s : ℝ) (x : V 3) (t : ℝ) : ℝ := ‖h.jac g s x t‖

/-- Norm of inverse angular Jacobian (x still the *initial* angle). -/
def a (s : ℝ) (x : V 3) (t : ℝ) : ℝ :=
  h.b g t (h.step g s x t) s

/-- Contact multiplier: inverse of frequency gain in spatial norm normalization. -/
def m (s : ℝ) (x : V 3) (t : ℝ) : ℝ :=
  mult g s (h.phase s x) t

abbrev Score := ℝ → V 3 → ℝ → ℝ

/-- Uniform decay upper bound. Main usage: nonnegative submultiplicative
block quantities under a periodic action. -/
def Decay (σ : ℝ) (f : Score) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ s x t, rad x = 1 → T ≤ σ * (t-s) → f s x t ≤ ε

/-- Submultiplicative block quantity (all time orders). -/
structure Factor (f : Score) : Prop where
  nonneg (s x t) : rad x = 1 → 0 ≤ f s x t
  submul (s x t) : rad x = 1 → ∀ u, f s x t ≤ f s x u * f u (h.step g s x u) t

def ShortBound (f : Score) : Prop :=
  ∀ L : ℝ, ∃ C : ℝ, ∀ s x t, rad x = 1 → |t-s| ≤ L → f s x t ≤ C

def DecayAt (σ : ℝ) (f : Score) (q : ℝ → V 3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ s t, T ≤ σ * (t-s) → f s (q s) t ≤ ε

structure Orbit (q : ℝ → V 3) : Prop where
  rad (s) : SmoothBranching.rad (q s) = 1
  step (s t) : h.step g s (q s) t = q t

/-- Pole attracting in σ direction. -/
structure Attractor (σ : ℝ) (q : ℝ → V 3) : Prop where
  orbit : h.Orbit g q
  decays : DecayAt σ (h.b g) q

def Basin (σ : ℝ) (q : ℝ → V 3) (s : ℝ) (x : V 3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ σ * (t-s) → dist (h.step g s x t) (q t) ≤ ε

/-- North–south *in direction σ*. For source conditions in shrinking
time, use the shrinking σ. In Ac use the expanding σ.

Typically used with periodicity of both marked orbits (as a separate hypothesis). -/
structure NS (σ : ℝ) (src sink : ℝ → V 3) : Prop where
  sourcePole : h.Attractor g (-σ) src
  sinkPole : h.Attractor g σ sink
  ne (s) : src s ≠ sink s
  backward ⦃s x⦄ : rad x = 1 → x ≠ sink s → h.Basin g (-σ) src s x
  forward ⦃s x⦄ : rad x = 1 → x ≠ src s → h.Basin g σ sink s x

/-- Contact form of the strict bunching bound through exponent j. -/
def Strict (σ : ℝ) (j : ℕ) : Prop :=
  ∀ i ≤ j, Decay σ (h.m g * h.a g ^ i)

/-- Ratio of distances to the marked direction. Set to zero on the marked orbit. -/
def wRatio (q : ℝ → V 3) (s : ℝ) (x : V 3) (t : ℝ) : ℝ :=
  dist x (q s) / dist (h.step g s x t) (q t)

/-- Weighted bunching at a pin. Allows neutral contact multiplier on the pin. -/
structure PinRates (σ : ℝ) (j : ℕ) (q : ℝ → V 3) : Prop where
  orbit : h.Orbit g q
  positive : ∀ i, 0 < i → i ≤ j → Decay σ (h.m g * h.a g ^ i)
  weight : Decay σ (h.m g * h.wRatio g q)
  weightInv : Decay σ (h.m g * h.a g * h.wRatio g q)

/-! ## Elementary -/

lemma phase_fst (s : ℝ) (x : V 3) :
    (h.phase s x).1 = h.r s x • angle x := rfl

lemma phase_snd (s : ℝ) (x : V 3) : (h.phase s x).2 = h.p s x := rfl

@[simp] lemma pt_zero (s : ℝ) (x : V 3) : h.pt s x 0 = s := tx_zero ..

@[simp] lemma sp_pt (s : ℝ) (x : V 3) : sp (h.pt s x) = (h.phase s x).1 := sp_tx ..

lemma pt_eq (s : ℝ) {x : V 3} (hx : rad x = 1) :
    h.pt s x = h.radGraph.pt (s, x) := by
  unfold pt
  rw [phase_fst, angle_eq hx]
  rfl

@[simp] lemma rad_step (s : ℝ) (x : V 3) (t : ℝ) :
    rad (h.step g s x t) = 1 := rad_angle _

lemma b_nonneg (s : ℝ) (x : V 3) (t : ℝ) : 0 ≤ h.b g s x t :=
  norm_nonneg _

lemma a_nonneg (s : ℝ) (x : V 3) (t : ℝ) : 0 ≤ h.a g s x t :=
  norm_nonneg _

@[simp] lemma toPhase_toState (e : Phase) :
    toPhase e.1 (toState e) = e := Prod.ext (rad_smul_angle _) rfl

lemma toState_toPhase (x : V 3) {z : ℝ × V 3} (hz : 0 ≤ z.1) :
    toState (toPhase x z) = z := by
  simp only [toPhase, toState, rad_smul, rad_angle, abs_of_nonneg hz, mul_one, Prod.mk.eta]

variable {h g}

lemma Canonical.phase (hc : h.Canonical) (s : ℝ) (x : V 3) :
    h.phase s (angle x) = h.phase s x := by
  simp only [Sheet.phase, toPhase, angle_angle, hc s x]

lemma Canonical.ext {h' : Sheet} (hc : h.Canonical) (hc' : h'.Canonical)
    (he : ∀ s x, rad x = 1 → h.state (s, x) = h'.state (s, x)) : h = h' := by
  apply Sheet.ext
  funext ⟨s, x⟩
  rw [← hc s, ← hc' s]
  exact he _ _ (rad_angle _)

variable {k : ℕ∞ω}

lemma Reg.of_le (hr : h.Reg k) {l : ℕ∞ω} (hl : l ≤ k) : h.Reg l :=
  fun s _ hx => (hr s hx).of_le hl

lemma Reg.phase (hr : h.Reg k) (s : ℝ) {x : V 3} (hx : rad x = 1) :
    ContDiffAt ℝ k (fun q : ℝ × V 3 => h.phase q.1 q.2) (s, x) := by
  have hx0 : x ≠ 0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
  have ha : ContDiffAt ℝ k (fun q : ℝ × V 3 => angle q.2) (s, x) :=
    ContDiffAt.comp (s, x) (f := Prod.snd) (g := angle) (contDiffAt_angle hx0) contDiffAt_snd
  exact ((hr s hx).fst.smul ha).prodMk (hr s hx).snd

namespace Valid

variable (hv : h.Valid g)
include hv

lemma angle_phase (s : ℝ) (x : V 3) : angle (h.phase s x).1 = angle x := by
  rw [phase_fst, angle_smul (hv.pos ..), angle_angle]

lemma state_phase (s : ℝ) (x : V 3) : toState (h.phase s x) = h.state (s, x) :=
  toState_toPhase x (hv.pos s x).le

lemma rad_phase (s : ℝ) (x : V 3) : rad (h.phase s x).1 = h.r s x :=
  congrArg Prod.fst (hv.state_phase s x)

lemma phase_ne (s : ℝ) (x : V 3) : (h.phase s x).1 ≠ 0 :=
  rad_pos_iff.mp (by rw [hv.rad_phase]; exact hv.pos ..)

lemma p_ne (s : ℝ) (x : V 3) : h.p s x ≠ 0 :=
  rad_pos_iff.mp (by rw [hv.unit]; exact zero_lt_one)

lemma defect_phase (s : ℝ) (x : V 3) : h.defect s (h.phase s x) = 0 := by
  rw [defect, hv.angle_phase, hv.state_phase, hv.canonical, sub_self]

lemma defect_eq_zero (s : ℝ) (e : Phase) :
    h.defect s e = 0 ↔ e = h.phase s (angle e.1) := by
  constructor
  · intro he
    rw [defect, sub_eq_zero] at he
    rw [phase, ← he]
    simp only [toPhase, toState, angle_angle, rad_smul_angle, Prod.mk.eta]
  · intro he
    rw [he]
    exact hv.defect_phase ..

lemma gap_pt (s : ℝ) (x : V 3) : h.gap (h.pt s x) = 0 := by
  rw [gap, pt, RadGraph.gap_tx, hv.angle_phase, hv.rad_phase]
  change (h.state _).1 - (h.state (s, angle x)).1 = 0
  rw [hv.canonical, sub_self]

lemma radGraph_reg : h.radGraph.Reg 2 Set.univ :=
  ⟨fun {s x} _ _ => hv.pos s x, fun {t _} _ hx => (hv.reg t hx).fst⟩

end Valid
end Sheet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
