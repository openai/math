module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Basic
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Basic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier

open Analysis.AsymptoticField Set
open scoped FastCol

namespace Apt

/-- Where each KH slot sits among the Darboux slots (after slots 0, 1). -/
def slot (j : Fin 15) : Fin 17 := ⟨j + 2, by omega⟩

lemma slot_low (i) : 2 ≤ slot i := Nat.le_add_left ..

lemma of_slot {j : Fin 17} (h : 2 ≤ j) : ∃ i, slot i = j :=
  ⟨⟨j.val - 2, by omega⟩, Fin.ext (Nat.sub_add_cancel h)⟩

end Apt

section
variable [Scale] [p : Params]

/-- Reference peak parameters. -/
abbrev Focus := (𝓡 × 𝓡) × (𝓡 × 𝓡)

/-- Prescribed focus time. -/
def Focus.time (f : Focus) := f.1.1

/-- Height after the positioning kick, at prescribed focus. -/
def Focus.r (f : Focus) := f.1.2

/-- Axial length at focus. -/
def Focus.D (f : Focus) := f.2.1

/-- Vorticity offset (the preceding lens strength). -/
def Focus.L (f : Focus) := f.2.2

/-- Shape and Q-clock. -/
abbrev State := PlaneKinematics.Shape × 𝓡

def State.Q (s : State) := s.1.Q
def State.η (s : State) := s.1.η
def State.D (s : State) := s.1.D
def State.r (s : State) := s.1.r
def State.T (s : State) := s.2

def height (f : Focus) (s : State) := s.r / f.r

structure Focus.OK (f : Focus) : Prop where
  D_pos : 0 < f.D
  D_bound : ‖f.D‖ ≤ ‖sp 0.001‖
  D_lo : ‖sp (-0.001)‖ ≤ ‖f.D‖
  r_pos : 0 < f.r
  r_bound : ‖f.r‖ ≤ ‖B‖ ^ 2 * cap 728
  r_lo : ‖B‖ ^ 2 / cap 728 ≤ ‖f.r‖
  L_bound : ‖f.L‖ ≤ ‖sp 1.002‖

structure LateOK (s : State) : Prop where
  pos : s.1.Pos
  D_bound : ‖s.D‖ ≤ ‖sp 0.003‖
  D_lo : (cap 728)⁻¹ ≤ ‖s.D‖
  r_bound : ‖s.r‖ ≤ ‖B‖ ^ 2 * cap 728
  r_lo : ‖B‖ ^ 2 / cap 728 ≤ ‖s.r‖
  eta_bound : ‖s.η‖ ≤ ‖B‖ ^ 2 * cap 728
  T_bound : ‖s.T‖ ≤ ‖B‖ ^ 2 * cap 728

/-- Late profile near the focus (`x = u f.time t`).
`k'` derivative of `height`. -/
structure Near (f : Focus) (s : State) (x k' η' : 𝓡) : Prop where
  height_shape : ‖(1 + x^2) * height f s - 1‖ ≤ ‖sp (-0.07)‖
  D_shape : ‖s.D / f.D - 1‖ ≤ ‖sp (-0.07)‖
  height_sign : sp (-0.5) ≤ |x| → x * k' ≤ 0
  rate : |η' / s.r - s.D * f.L| ≤ 100 * S / (1 + x^2) + sp 0.05

structure Far (f : Focus) (s : State) (k' η' : 𝓡) : Prop where
  height_small : ‖height f s‖ ≤ ‖sp (-1.74)‖
  height_rate : ‖k'‖ ≤ ‖sp (-1.5)‖
  eta_rate : ‖η' / s.r - s.D * f.L‖ ≤ ‖sp 0.2‖

/-- Late shape. Reciprocal-quadratic height fit with control of
clock, ramp vorticity mismatch and tail costs. -/
structure Profile (f : Focus) (s : 𝓡 → State) (I : Set 𝓡) : Prop where
  focus : f.OK
  ni : NearlyInternalOn s I
  late (t) : t ∈ I → LateOK (s t)
  clock (t) : t ∈ I → HasDerivWithinAt (fun t => (s t).T) (s t).Q I t
  rates (t) : t ∈ I → ∃ k' η',
    HasDerivWithinAt (fun t => height f (s t)) k' I t ∧
    HasDerivWithinAt (fun t => (s t).η) η' I t ∧
    (|u f.time t| ≤ sp 0.9 → Near f (s t) (u f.time t) k' η') ∧
    (sp 0.9 ≤ |u f.time t| → Far f (s t) k' η')

/-- Allow a tiny perturbation of state, even if derivatives uncontrolled.
Thus most of the geometry proof need only concern the ideal script. -/
structure Focused (f : Focus) (s : 𝓡 → State) (I : Set 𝓡) : Prop where
  ni : NearlyInternalOn s I
  close : ∃ s₀ : 𝓡 → State, Profile f s₀ I ∧
    ∀ t ∈ I, ‖s t - s₀ t‖ ≤ (cap 800.1)⁻¹

end

/-! ## Readout

This is where the two-edge amplifier supplies stress readings
(cf. Paper III §§RH–RL). Input is the final-flag shape (including clock),
*before* the last slot. The tangent can be arbitrary (blind duality tests).
Each side reads one open half; the hearing time integration need
only run from the late gate here (in playback the sensor will also read
the early chamber). This late version is used by the short-path aperture
synthesis, which tests on silent-early tangents.

Proved in `Signal/` by integration against the charged cell model.
-/

/-- Time-dependent shape tangent. -/
abbrev Test [Scale] := 𝓡 → PlaneKinematics.Shape

variable [Scale] [Params]

/-- Half: false reads the sensor (against forward tangents),
true reads the actor (against advanced tangents). -/
def listens (sensorTime : 𝓡) (h : Bool) (t : 𝓡) : Prop :=
  if h then sensorTime < t else t < sensorTime

/-- Terminal energy reading data (kernel energies, not multiplied by drive amplitudes). -/
class Terminal where
  hear : Focus → 𝓡 → 𝓡 → (𝓡 → State) → Bool → Test → 𝓡

namespace Terminal

abbrev window := sp (-1.002)

structure Late (f : Focus) (a b : 𝓡) (s : 𝓡 → State) : Prop where
  pre : a ≤ f.time - 4 * window
  post : f.time + 4 * window ≤ b
  short : b - a ≤ 10000
  peak : Focused f s (Icc a b)

def during (f : Focus) (a b : 𝓡) (h : Bool) :=
  {t ∈ Icc a b | listens f.time h t}

def level (s : State) (v : PlaneKinematics.Shape) := v.Q / s.Q

/-- Pulse test around the focus. -/
structure Pulse (f : Focus) (a b : 𝓡) (s : 𝓡 → State) (h : Bool) (v : Test) : Prop where
  ni : NearlyInternalOn v (Icc a b)
  localize : ∀ t ∈ during f a b h, 3 * window < |t - f.time| → v t = 0
  axis : ∀ t ∈ during f a b h, (v t).D = 0
  bounded : ∀ t ∈ during f a b h, ‖level (s t) (v t)‖ ≤ 1 ∧ ‖(v t).η / (s t).r‖ ≤ 1
  plateau : ∀ t ∈ during f a b h, |t - f.time| ∈ Icc (0.5 * window) (0.75 * window) →
    ‖level (s t) (v t)‖ = 1
  sign : ∃ e : 𝓡, (e = 1 ∨ e = -1) ∧ ∀ t ∈ during f a b h, 0 ≤ e * (v t).Q

abbrev units := Icc (-1 : 𝓡) 1

/-- Small-motion plots; center parameters can move except focus time. -/
structure Plot (a b : 𝓡) (f : 𝓡 → Focus) (s : 𝓡 → 𝓡 → State) : Prop where
  late : ∀ z ∈ units, Late (f z) a b (s z)
  ni : NearlyInternalOn f units
  disc : Disc f
  states : NearlyInternalOn (Function.uncurry s) (units ×ˢ Icc a b)
  arc : ∀ t ∈ Icc a b, Disc (fun z => s z t)
  time : ∀ z ∈ units, (f z).time = (f 0).time
  axis : ∀ z ∈ units, ‖(f z).D - (f 0).D‖ ≤ (cap 751)⁻¹
  lens : ∀ z ∈ units, ‖(f z).L - (f 0).L‖ ≤ (cap 751)⁻¹
  height : ∀ z ∈ units, ‖(f z).r - (f 0).r‖ ≤ ‖B‖ ^ 2 / cap 751
  depth : ∀ z ∈ units, ∀ t ∈ Icc a b,
    ‖(s z t).D - (s 0 t).D‖ ≤ (cap 751)⁻¹
  close : ∀ z ∈ units, ∀ t ∈ Icc a b, ‖s z t - s 0 t‖ ≤ ‖B‖ ^ 2 / cap 751

variable [Terminal]

/-- Decisive property: both halves, on every localized pulse test through
every allowed profile with small errors, give a response of prescribed size,
**uniform to within small powers**. -/
class Law : Prop where
  ni {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X}
      {a b} {f : X → Focus} {s : X → 𝓡 → State} {v : X → Test} (h : Bool) :
    (∀ x ∈ U, Late (f x) a b (s x)) →
    NearlyInternalOn f U → NearlyInternalOn (Function.uncurry s) (U ×ˢ Icc a b) →
    NearlyInternalOn (Function.uncurry v) (U ×ˢ Icc a b) →
      NearlyInternalOn (fun x => hear (f x) a b (s x) h (v x)) U
  linear (c : 𝓡) {f a b s h v w} : Late f a b s →
    NearlyInternalOn v (Icc a b) → NearlyInternalOn w (Icc a b) →
    hear f a b s h (c • v + w) = c * hear f a b s h v + hear f a b s h w
  congr {f a b s s' h v w} : Late f a b s →
    EqOn s s' (Icc a b) → EqOn v w (during f a b h) →
      hear f a b s h v = hear f a b s' h w
  disc {a b f s} (h : Bool) (v : 𝓡 → Test) : Plot a b f s →
    NearlyInternalOn (Function.uncurry v) (units ×ˢ Icc a b) →
    (∀ t ∈ Icc a b, Disc (fun z => v z t)) →
      Disc (fun z => hear (f z) a b (s z) h (v z))
  signal : ∃ H : ℝ, H ∈ Icc (cap 800.1)⁻¹ (cap 800.1) ∧
    ∀ {f a b s h v}, Late f a b s → Pulse f a b s h v →
      ‖hear f a b s h v‖ ∈ Icc (H / ‖sp 0.02‖) (H * ‖sp 0.02‖)

end Terminal
end PressureFeedback.ShearAmplifier

end

end OAI.MathematicalPhysics.NavierStokes
