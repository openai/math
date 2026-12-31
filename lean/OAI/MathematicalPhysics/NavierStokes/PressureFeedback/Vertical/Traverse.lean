module

public import OAI.Analysis.AsymptoticField.ComplexVector
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Packet

/-!
# Sleeve geometry for vertical testing

The geometric and one-dimensional stability parts of the certificate,
at a *single point* in the lane set. Paper III RR.h, with exact submotion and Tilt
criteria; no bit windows. The geometry used here is that of the
leading cells through the whole issued sleeve, even where dormant
(figuratively, we must test transverse waves against a grating,
including where the grating doesn't operate).

A `Panel` carries the through-lane leading deformations and pulled
vorticities, in **label** units. `Checked` is fiberwise (cylinder
through current-slot angles), with time in the virtual span.
It doesn't carry the accompanying update identities, angle rates,
or actual-vs-leading comparisons; see `Sail`.

`Tuned` is only for the KH exception: final shear at a vertical
packet shift of encounter size, against a *nonzero* probe mode. It
requests a 1d bound there. In particular no joint selection or
continuity property is asked.

All prices here are multiplicative values (not logs).
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Vertical

open Relay PressureFeedback Analysis.AsymptoticField Set FinalInsertion.Master
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

/-- Radian shift against the final shear, in units of its wavelength. -/
def twist (e : AsymptoticVector2) (m ρ : 𝓡) : AsymptoticVector3 := mk3 ((m * ShearAmplifier.mu) • e) ρ

/-- Normal, final shear (cycles). -/
def wave (e : AsymptoticVector2) : AsymptoticVector3 := mk3 ((-ShearAmplifier.α₂) • e) 1

abbrev C3 := Fin 3 → 𝓒

/-- Stability of the 1d system with cycles normal `k`, radian shift
`ξ`, pulled metric and vorticity `G`, `B`; primitive with discount
kernel δ; weight `w`. -/
def Tine (r : Watch) (k ξ : AsymptoticVector3) (G B : 𝓡 → 𝓡 → AsymptoticMatrix3)
    (w : 𝓡 → ℝ) (δ : 𝓡 → 𝓡 → 𝓡) : Prop :=
  Principal.Ribbon.Stable r.span r.start δ w (ShearAmplifier.cap 811.82)
    (cVec k) (cVec ξ) (fun t y => cMat (G t y)) (fun t y => cMat (B t y))

/-- Final shear stability requirement (positive probe modes suffice by
conjugation at the packet testing stage). -/
structure Tuned (r : Watch) (e : AsymptoticVector2)
    (focus : 𝓡) (G B : 𝓡 → 𝓡 → AsymptoticMatrix3) : Prop where
  std (t : 𝓡) (ht : t ∈ r.span) (m : ℕ) : 1 ≤ m → ∀ ρ, ‖ρ‖ ≤ ShearAmplifier.cap 796.75 →
    Tine ⟨r.start, t⟩ (wave e) (twist e m ρ) G B
      (fun t => ‖ShearAmplifier.rise focus t‖) (fun _ _ => 1)
  high (t : 𝓡) (ht : t ∈ r.span) (m) : m ∈ cInt → 2 ≤ m → m ≤
    ShearAmplifier.sp 1.28 → ∀ ρ, ‖ρ‖ ≤ ShearAmplifier.cap 796.75 →
    Tine ⟨r.start, t⟩ (wave e) (twist e m ρ) G B (fun _ => 1) (discount m focus)

lemma Tine.congr {r k ξ G B w δ} {G' B' : 𝓡 → 𝓡 → AsymptoticMatrix3}
    (h : Tine r k ξ G B w δ)
    (g : ∀ t ∈ r.span, ∀ y, G t y = G' t y)
    (b : ∀ t ∈ r.span, ∀ y, B t y = B' t y) :
    Tine r k ξ G' B' w δ := by
  intro a q rhs φ ha hq hr hp he hd ht
  apply h a q rhs φ ha hq hr hp he hd
  intro t hm y
  dsimp only
  rw [g t hm y, b t hm y]
  exact ht t hm y

lemma Tuned.congr {r e focus G B} {G' B' : 𝓡 → 𝓡 → AsymptoticMatrix3}
    (h : Tuned r e focus G B)
    (g : ∀ t ∈ r.span, ∀ y, G t y = G' t y)
    (b : ∀ t ∈ r.span, ∀ y, B t y = B' t y) :
    Tuned r e focus G' B' where
  std t ht m hm ρ hρ := (h.std t ht m hm ρ hρ).congr
    (fun u hu => g u ⟨hu.1, hu.2.trans ht.2⟩)
    (fun u hu => b u ⟨hu.1, hu.2.trans ht.2⟩)
  high t ht m ha hb hc ρ hρ := (h.high t ht m ha hb hc ρ hρ).congr
    (fun u hu => g u ⟨hu.1, hu.2.trans ht.2⟩)
    (fun u hu => b u ⟨hu.1, hu.2.trans ht.2⟩)

/-- Through nodes, at one lane point. -/
structure Panel where
  F : Fin 18 → Relay.Ang → 𝓡 → AsymptoticMatrix3
  B : Fin 18 → Relay.Ang → 𝓡 → AsymptoticMatrix3

namespace Panel

variable (p : Panel)

/-- Cofactor frame. -/
def K (n) (θ) (t) := (p.F n θ t).adjugateᵀ

/-- Metric. -/
def G (n) (θ) (t) := (p.F n θ t)ᵀ * p.F n θ t

/-- Current-slot angular family (through final shear and probe angles if final). -/
def fiber (s : Fin 17) (θ : Relay.Ang) : Set Relay.Ang := {η | ∀ i, slot i ≠ s → η i = θ i}

/-- Axial alignment: pulled vorticity kills the common transverse direction,
perpendicular to both dz and the horizontal lane covector `e`. -/
def Axial (e : AsymptoticVector2) (A : AsymptoticMatrix3) : Prop :=
  Aᵀ = -A ∧ A *ᵥ mk3 ![-e 1, e 0] 0 = 0

/-- Late part of the watch. -/
def hot (r : Watch) (b : 𝓡) := r.span ∩ Ioi b

/-- Weak increment; includes the blank case. In physical child frame units,
even with different endpoints, the skew difference is small (< 1
is enough for contraction). -/
def Light (s : Fin 17) (L : Set 𝓡) (θ : Relay.Ang) : Prop :=
  ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ fiber s θ, ∀ t ∈ L, ∀ u ∈ L, u ≤ t →
    ‖p.K s.succ η t * (p.B s.succ η t - p.B s.castSucc η t) * (p.K s.succ η u)ᵀ‖ ≤ δ

/-- Nonfinal strong slots: vertical component of
wavelength-normalized covector has norm ‖α⁻¹‖.
The column conditions are used at both nodes of the slot. -/
structure Clocked (s : Fin 17) (L : Set 𝓡) (θ : Relay.Ang)
    (slope : Index → 𝓡) : Prop where
  single : s ≠ 1 ∧ s ≠ 16
  pitch (i) (hi : slot i = s) : ‖slope i‖ = ‖ShearAmplifier.α⁻¹‖
  columns : ∀ n ∈ ({s.castSucc, s.succ} : Set _), ∀ η ∈ fiber s θ, ∀ t ∈ L,
    (∀ i : Fin 3, i ≠ 2 → ‖p.F n η t *ᵥ asymptoticUnitVec i‖ ≤ ShearAmplifier.cap 724) ∧
    (ShearAmplifier.cap 724)⁻¹ ≤ ‖p.K n η t *ᵥ asymptoticUnitVec 2‖ ∧
    ‖p.F n η t *ᵥ asymptoticUnitVec 2‖ ≤ Real.exp (Expo.κ * 0.9)

/-- Angle family, final shear. -/
def track (θ : Relay.Ang) (y : 𝓡) := θ + Pi.single (17 : Index) (y - θ 17)

/-- Final shear. A row bound (used for tilt); plus the 1d ticket,
at current values of all angles except this last shear angle. -/
structure Focused (r : Watch) (e : AsymptoticVector2)
    (focus : 𝓡) (L : Set 𝓡) (θ : Relay.Ang) : Prop where
  rows : ∀ n ∈ ({16, 17} : Set _), ∀ η ∈ fiber 16 θ, ∀ t ∈ L,
    ‖ShearAmplifier.probe‖ * ‖p.K n η t *ᵥ mk3 e 0‖ ≤ ShearAmplifier.cap 795 * ‖p.K n η t *ᵥ wave e‖
  tuned : Tuned r e focus (fun t y => p.G 17 (track θ y) t) (fun t y => p.B 17 (track θ y) t)

/-- RR geometry. On a watch ending before the turn `b`, the late
requirements are vacuous (every slot counts as `Light`). -/
structure Checked (r : Watch) (b : 𝓡) (e : AsymptoticVector2) (slope : Index → 𝓡)
    (focus : 𝓡) : Prop where
  det (n θ) : ∀ t ∈ r.span, (p.F n θ t).det = 1
  cost (n θ) : ∀ t ∈ r.span, ‖p.F n θ t‖ ≤
    ShearAmplifier.cap 811.8 ∧ ‖p.B n θ t‖ ≤ ShearAmplifier.cap 811.8
  axial (n θ) : ∀ t ∈ r.span, Axial e (p.B n θ t)
  /-- Common weight (here at one lane point) making vorticity small
  early, with a mixed-endpoint test as for `Light`. -/
  early : ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ w : 𝓡 → ℝ,
    ∀ t ∈ r.span ∩ Iic b, w t ∈ Icc 1 (ShearAmplifier.cap 811.8) ∧
      ∀ n θ, ∀ u ∈ Icc r.start t,
        ‖p.K n θ t * p.B n θ t * (p.K n θ u)ᵀ‖ ≤ δ * (w t / w u)
  /-- Late submotion bound. -/
  travels (n θ) : ∀ t ∈ hot r b, ∀ u ∈ hot r b,
    ‖p.F n θ t * (p.F n θ u)⁻¹‖ ≤ ShearAmplifier.cap 724
  /-- Late physical vorticity bound. -/
  curl (n θ) : ∀ t ∈ hot r b,
    ‖p.K n θ t * p.B n θ t * (p.K n θ t)ᵀ‖ ≤ ShearAmplifier.cap 724
  /-- Fiberwise trichotomy. Along a given succession of fibers,
  arbitrary combinations of these alternatives are allowed. -/
  slots (s θ) : p.Light s (hot r b) θ ∨
    p.Clocked s (hot r b) θ slope ∨
    (s = 16 ∧ p.Focused r e focus (hot r b) θ)

end Panel

end PressureFeedback.Vertical

end

end OAI.MathematicalPhysics.NavierStokes
