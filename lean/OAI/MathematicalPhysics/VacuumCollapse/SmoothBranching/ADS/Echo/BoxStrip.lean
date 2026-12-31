module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoCanopy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Strip widths and rephasings

Prices and paths for the echo argument. See ADS qecho (widths) and
qpackwall (moving argument).

A strip records

1. the width function `L` of one null coordinate; and
2. a harmless auxiliary rephasing `r` used in gauge choices. This means
   when many marks are changing at different speeds, we can work with
   a *comoving* gauge prescription.

A varying strip has two notions of regularity: `Joint` for liftability
and `Slide` for analytic arcs along which the arguments undergo a
rephasing motion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Wave

namespace Box

section
variable [Zoom]

/-- Rephase both null coordinates by `f`. -/
def turn (f : K → K) (x : KESU) : KESU :=
  let u := f (x.1 - KESU.chi x)
  let v := f (x.1 + KESU.chi x)
  ((u + v) / 2, KS3.polar ((v - u) / 2) (KSph.toSph (KS3.xyz x.2)))

/-- Rephase both null coordinates on the disk tube. -/
def turnT (f : K → K) (x : Fin 4 → K) : Fin 4 → K :=
  KESU.stereo (turn f (KESU.unstereo x))

/-- Rephase on the wall. -/
def turnW (f : K → K) (x : KCyl) : KCyl :=
  (f (x.1 - K.pi / 2) + K.pi / 2, x.2)

end

end Box

variable [Request] [Design] [Block]

namespace Box

/-- Global width ceiling. Much smaller than gaps, much larger than cells. -/
def cap : K := mon (3 * Jj)

/-- Admissible rephasing.

Up to translation, very close to the identity at the derivative level.
The smallness relative to `sin` in particular implies exact π-shift
equivariance (also for all integer multiples in K). Besides this we
ask analytic regularity at the global width ceiling. -/
structure Step (f : K → K) : Prop where
  lifts : Lifts f
  loose (t : K) : Price 0 (f t - t)
  close (t u : K) : ∃ c, Price 20 c ∧ f t - f u = t - u + K.sin (t - u) * c
  arc (t : K) : Arc (fun z => f (t + cap * z))

/-- Rephasing motion, analytic at fixed argument (not necessarily its
inverse motion!). -/
structure StepArc (f : K → K → K) : Prop where
  ok {t} : t ∈ delta → Step (f t)
  init : f 0 = id
  arc (x : K) : Arc (fun t => f t x)

end Box

namespace Strip

open Box

@[ext (iff := false)] theorem ext {s t : Strip} (hL : s.L = t.L) (hr : s.r = t.r) :
    s = t := by cases s; cases t; cases hL; cases hr; rfl

/-- Admissible strip (with price floor). -/
structure OK (s : Strip) (k : ℝ) : Prop where
  pos (t : K) : 0 < s.L t
  bound (t : K) : s.L t ≤ cap
  lip (t u : K) : |s.L t - s.L u| ≤ 2 * |K.sin (t - u)|
  floor (t : K) : Price (-k) (s.L t)⁻¹
  liftL : Lifts s.L
  regL (t : K) : Arc (fun z => s.L (t + s.L t * z))
  step : Step s.r

theorem OK.mono {s : Strip} {k k' : ℝ} (h : s.OK k) (hk : k ≤ k') :
    s.OK k' :=
  { h with floor := fun t => (h.floor t).mono (neg_le_neg hk) }

/-- Joint lifting of a family of strips. -/
structure Joint {X R : Type} [Reps X R] (s : X → Strip) (U : Set X) : Prop where
  L : LiftsOn (fun p : X × K => (s p.1).L p.2) {p | p.1 ∈ U}
  r : LiftsOn (fun p : X × K => (s p.1).r p.2) {p | p.1 ∈ U}

/-- Analytic motion in which the widths after rephasing are nearly
unchanged and the gauge rephasing compensates the motion to high accuracy.
Used together with pointwise `OK`. -/
structure Slide (s : K → Strip) (k : ℝ) (f : K → K → K) : Prop where
  step : StepArc f
  arcL (x : K) : Arc (fun t => (s t).L (f t x))
  width (x : K) {t : K} : t ∈ delta →
    Price 20 ((s t).L (f t x) / (s 0).L x - 1)
  arcR (x : K) : Arc (fun t => (s t).r (f t x))
  gauge (x : K) {t : K} : t ∈ delta →
    Price (10 * k) ((s t).r (f t x) - (s 0).r x)

/-- Compatibility of a grid and a strip.

* At ordinary cells, the width scales like cell size plus periodic distance
  (in price), up to the cap.
* At the primary cell, we allow refinement to a much smaller center width.
  Now the width scales like this center width plus distance, except that
  during especially deep refinement we may waive this rule very near the
  mark. (This allows a widened interval of small weights.)
-/
structure Fit [Loom] (s : Strip) (g : Grid) : Prop where
  center {i : Site} : g.u i ≠ 0 → Price 0 (s.L (g.q i) / g.u i)
  ordinary {i : Site} : g.u i ≠ 0 → i ≠ 0 →
    ∀ t, High (3 * Jj) (K.sin (t - g.q i)) →
    ExactPrice 0 (s.L t / (g.u i + |K.sin (t - g.q i)|))
  primary : g.u 0 ≠ 0 →
    ∀ t, High (3 * Jj) (K.sin (t - g.q 0)) →
    (¬ Price 5 (s.L (g.q 0) / g.u 0) ∨ ¬ Price 5 (K.sin (t - g.q 0) / g.u 0)) →
    ExactPrice 0 (s.L t / (s.L (g.q 0) + |K.sin (t - g.q 0)|))

end Strip

/-! ### Stationary strips -/

open Box

theorem Box.Step.identity : Step id where
  lifts := LiftsOn.id
  loose t := by rw [id_eq, sub_self]; exact .zero
  close _ _ := ⟨0, .zero, by rw [mul_zero, add_zero]; rfl⟩
  arc t := (Arc.const t).add ((Arc.const cap).smul Arc.id)

theorem Box.StepArc.identity : StepArc (fun _ => id) :=
  ⟨fun _ => .identity, rfl, .const⟩

namespace Strip

variable {s : Strip} {k : ℝ}

theorem OK.slide (h : s.OK k) : Slide (fun _ => s) k (fun _ => id) where
  step := .identity
  arcL _ := .const _
  width x _ _ := by rw [id_eq, div_self (h.pos x).ne', sub_self]; exact .zero
  arcR _ := .const _
  gauge _ _ _ := by rw [id_eq, sub_self]; exact .zero

theorem OK.joint (h : s.OK k) {X R : Type} [Reps X R] (U : Set X) : Joint (fun _ => s) U where
  L := h.liftL.comp (LiftsOn.id.snd) fun _ _ => Set.mem_univ _
  r := h.step.lifts.comp (LiftsOn.id.snd) fun _ _ => Set.mem_univ _

end Strip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
