module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.AdjDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortControlNode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Device
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs

/-!
# A packet and its reading kernel

PRS III.D. A `Single` is an outgoing wave emitted from the packet of rays of one
node, stated as an exact weak identity; `Sends` gives a smooth reading kernel
that works on **any** such waveform locally integrable and regular along the
reading arc. On a self edge we integrate the kernel only up to the receiver
label time. The kernel may incorporate a smooth time cutoff.

Also `Volley`, a smooth forced-wave bound used in macro feedback.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Stab.Port Stab.Port.Control WJ Set Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

abbrev Forecast := V 4 → LC (Fin 10) ℝ

/-- A single ray's source. We also use sources restricted to finite time windows. -/
structure Source where
  start : ℝ
  path : ℝ → V 4
  amt : ℝ → Ten ℝ

def Source.pair (s : Source) (f : V 4 → Ten ℝ) : ℝ :=
  ∫ t in Ici s.start, s.amt t ⬝ᵥ f (s.path t)

def sky (g : Met) (a : Node) (l : Desk) (t : ℝ) : Sky :=
  Sky.atTime g (a.spot g l) t

/-- A single ray's source — emission with unit strength. -/
def Source.beam (g : Met) (a : Node) (l : Desk) : Source where
  start := a.stamp g l.1
  path t := (sky g a l t).1
  amt t := send g (a.stamp g l.1) (sky g a l t)

def pick (g : Met) (b : Node) (u : V 4 → Ten ℝ) (l : Desk) (t : ℝ) : ℝ :=
  receive g (sky g b l t) ⬝ᵥ u (sky g b l t).1

structure Single (g : Met) (P : Forecast) (a : Node) (Z : Desk → ℝ)
    (u : V 4 → Ten ℝ) : Prop where
  cd : ContDiff ℝ ∞ Z
  compact : HasCompactSupport Z
  integrable : LocallyIntegrable u
  supp (x : V 4) : u x ≠ 0 → rad (sp x) ≤ 0.12
  past : ∃ t, ∀ x, x 0 ≤ t → u x = 0
  eqn (f : V 4 → Ten ℝ) : ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ x, u x ⬝ᵥ Shard.act (Shard.adj P) f x) =
      ∫ l, Z l * (Source.beam g a l).pair f

/-- Aperture `r` for labels and `χ` a time cutoff along the receiver arc. The arc need only
be read starting at some `kick` out in `(0.136, 0.138)`. -/
structure Sends (g : Met) (P : Forecast) (a b : Node) (reflex : Bool)
    (χ : ℝ → ℝ) (r : ℝ) (K : Desk × Desk → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ K
  supp : tsupport K ⊆ Metric.closedBall 0 1
  law {Z u} : Single g P a Z u → tsupport Z ⊆ Metric.ball 0 r →
    ∀ (l : Desk), l ∈ Metric.ball 0 r → ∀ (kick : ℝ), kick < b.stamp g l.1 →
      (rad (sp (sky g b l kick).1) ∈ Ioo 0.136 0.138) →
      (∀ t ∈ Ico kick (b.stamp g l.1), rad (sp (sky g b l t).1) < 0.138) →
      (∀ t ∈ Ico kick (b.stamp g l.1), ∀ᶠ x in 𝓝 (sky g b l t).1, ContinuousAt u x) →
      IntervalIntegrable (pick g b u l) volume kick (b.stamp g l.1) →
      (∫ t in kick..b.stamp g l.1, χ t * pick g b u l t) =
        ∫ s in (if reflex then Iio l.1 else univ), ∫ p, K (l, s, p) * Z (s, p)

theorem Sends.mono {g P a b reflex χ r r' K} (h : Sends g P a b reflex χ r K) (le : r' ≤ r) :
    Sends g P a b reflex χ r' K :=
  ⟨h.smooth, h.supp, fun hs hz l hl ↦
    h.law hs (hz.trans (Metric.ball_subset_ball le)) l (Metric.ball_subset_ball le hl)⟩

/-! ## Retarded volley -/

structure Watch (t : ℝ) (u : V 4 → Ten ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  past : ∀ x, x 0 ≤ t → u x = 0
  supp : ∀ x, u x ≠ 0 → rad (sp x) ≤ 0.12

def volley (P : Forecast) (t : ℝ) (f : V 4 → Ten ℝ) : V 4 → Ten ℝ :=
  Classical.epsilon (fun u ↦ Watch t u ∧ Shard.act P u = f)

/-- Long retarded waves, with a finite derivative loss independent of time. -/
structure Volley (j : ℕ) (speed : ℝ) (P : Forecast) : Prop where
  zero (t : ℝ) : volley P t 0 = 0
  works {t f} : Watch t f → Watch t (volley P t f)
  eqn {t f} : Watch t f → Shard.act P (volley P t f) = f
  bound {i : ℕ} {t f x R} : i ≤ j → Watch t f → t ≤ x 0 →
    (∀ y : V 4, y 0 ∈ Icc t (x 0) → jnorm (i + 60000) f y ≤ R) →
    jnorm i (volley P t f) x ≤ Real.exp (speed * (1 + x 0 - t)) * R

structure Windy (P : Forecast) : Prop where
  good : ∀ x, (P x).good
  smooth : ContDiff ℝ ∞ P
  per : ∀ t, Micro.TPer (fun x ↦ P (tx t x))

structure Sharp (m : ℕ) (M : ℝ) (P : Forecast) : Prop where
  one_le : 1 ≤ M
  jets : ∀ x, jnorm m P x ≤ M
  det : ∀ x, M⁻¹ ≤ |(P x).a.det|

structure Reads (g : Met) (P : Forecast) : Prop where
  symbol : ∀ x : V 4, rad (sp x) ≤ 0.138 → (P x).a = Reduced.psym (Reduced.encode (g x))
  inward : ∀ x : V 4, rad (sp x) = 0.12 → ∀ v : V 4, bil ((P x).a)⁻¹ v v ≤ 0 →
    0 < v 0 → sp x ⬝ᵥ sp v < 0

/-- Conditions on the coefficients, together with volley bounds. -/
structure Air (j m : ℕ) (M speed : ℝ) (g : Met) (P : Forecast) : Prop
    extends Windy P, Sharp m M P, Reads g P, Volley j speed P

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
