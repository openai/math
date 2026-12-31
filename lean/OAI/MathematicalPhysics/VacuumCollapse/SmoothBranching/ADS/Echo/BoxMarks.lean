module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Grid.GapArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Strips for the echo argument

Canonical strips `Strip.base g` and `Strip.narrow g e w`. They use
the periodic distance to the marks given by the grid, smoothed,
with a cap and a mark-specific floor. The second version customizes
the primary mark.

Also the setup for recentering the gauge and the conditions for
homotoping and moving strips.

See ADS qecho, qpackwall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Wave Box

namespace Box

section
variable [Zoom]

/-- Smooth cap function: identity up to 1/2, one from 3/2. -/
def softOne (a : K) : K :=
  ∫ᶻ s, K.smoothTransition (3 / 2 - s) ∂boxZ 0 a

/-- Smooth version of `min a b`, for positive `a`, `b`.
Agrees with the minimum outside `b/2 < a < 3b/2`. -/
def softMin (a b : K) : K := b * softOne (a / b)

/-- Size `e` plus smoothed distance to the interval of half-width `w`.
Used on sines to give π-periodic dips. -/
def dip (e w x : K) : K :=
  e + (K.sqrt (e ^ 2 + (x - w) ^ 2) + K.sqrt (e ^ 2 + (x + w) ^ 2)) / 2 - w

end

end Box

section

variable [Request] [Design] [Block]

namespace Strip

/-- Narrower width (in price). -/
def Refines (s t : Strip) : Prop := ∀ x, Price 0 (s.L x / t.L x)

/-- Width of `s` is pointwise between the widths of `a` and `b` (in price). -/
def Between (s a b : Strip) : Prop :=
  ∀ x, (Price 0 (a.L x / s.L x) ∧ Price 0 (s.L x / b.L x)) ∨
       (Price 0 (b.L x / s.L x) ∧ Price 0 (s.L x / a.L x))

/-- Strip for comoving estimates: same width but put its gauge in
the coordinates determined by `f`. -/
def recenter (s : Strip) (f : K → K) : Strip :=
  { s with r := Function.invFun f }

theorem OK.recenter {s : Strip} {k : ℝ} {f : K → K} (h : s.OK k)
    (hf : Step (Function.invFun f)) : (s.recenter f).OK k :=
  { h with step := hf }

/-- A homotopy from strip `a` to strip `b`. On short arcs it is
compatible with the echo path formalism (without crosswise motion). -/
structure Path [Loom] (s : K → Strip) (a b : Strip) (k : ℝ) : Prop where
  left : s 0 = a
  right : s 1 = b
  joint : Joint s Set.univ
  ok (t : K) : (s t).OK k
  between (t : K) : (s t).Between a b
  slide (t : K) : Slide (fun z => s (t + mon (20 * k) * z)) k (fun _ => id)
  fit {g : Grid} : g.Reg k → a.Fit g → b.Fit g → ∀ t, (s t).Fit g

variable [Loom]

open Classical

/-- Dip floor parameter for site `i`. -/
def level (g : Grid) (e : K) (i : Site) : K :=
  if i = 0 then e else g.u i

/-- Dip interval half-width for site `i`. -/
def window (w : K) (i : Site) : K :=
  if i = 0 then w else 0

def dipAt (g : Grid) (e w : K) (i : Site) (t : K) : K :=
  softMin (dip (level g e i) (window w i) (K.sin (t - g.q i))) cap

def narrowWidth (g : Grid) (e w t : K) : K :=
  if h : ∃ i, g.u i ≠ 0 ∧ |K.sin (t - g.q i)| ≤ 2 * cap then
    dipAt g e w h.choose t
  else cap

/-- The canonical strip, allowing a deeper primary dip (floor `e`,
window `w`), with the gauge choice `id`. -/
def narrow (g : Grid) (e w : K) : Strip :=
  ⟨narrowWidth g e w, id⟩

/-- Canonical unrefined strip. -/
def base (g : Grid) : Strip :=
  narrow g (g.u 0) 0

/-- Conditions on primary parameters, void if no primary mark. -/
structure DipOK (g : Grid) (e w : K) (k : ℝ) : Prop where
  pos : g.u 0 ≠ 0 → 0 < e
  lower : g.u 0 ≠ 0 → Price (-k) e⁻¹
  upper : g.u 0 ≠ 0 → Price 0 (e / g.u 0)
  window : g.u 0 ≠ 0 → 0 ≤ w
  small : g.u 0 ≠ 0 → Price 5 (w / g.u 0)

/-- Analytic motion of the primary dip. -/
structure DipArc (g : K → Grid) (e w : K → K) : Prop where
  level : (g 0).u 0 ≠ 0 → Arc e
  window : (g 0).u 0 ≠ 0 → Arc w
  rel_e : (g 0).u 0 ≠ 0 → ∀ t ∈ delta, Price 20 ((e t - e 0) / e 0)
  rel_w : (g 0).u 0 ≠ 0 → ∀ t ∈ delta, Price 20 ((w t - w 0) / e 0)

theorem DipOK.base {g : Grid} {k : ℝ} (hg : g.Reg k) : DipOK g (g.u 0) 0 k where
  pos h := (hg.nonneg 0).lt_of_ne' h
  lower _ := hg.lower 0
  upper h := by rw [div_self h]; exact .one
  window _ := le_rfl
  small _ := by rw [zero_div]; exact .zero

theorem DipArc.base {g : K → Grid} (hg : Grid.GapArc g) :
    DipArc g (fun t => (g t).u 0) (fun _ => 0) where
  level _ := (Grid.arc_iff.mp hg.arc).2.apply 0
  window _ := .const 0
  rel_e _ _ ht := hg.rel_u ht 0
  rel_w _ _ _ := by rw [sub_self, zero_div]; exact .zero

end Strip

namespace Box

/-- A rephasing motion translating near the marks. -/
structure Follow [Loom] (g : K → Grid) (f : K → K → K) : Prop where
  step : StepArc f
  shift {t : K} {i : Site} : t ∈ delta → (g 0).u i ≠ 0 →
    ∀ x, |K.sin (x - (g 0).q i)| ≤ 4 * cap →
    f t x = x + ((g t).q i - (g 0).q i)

end Box

end

namespace Box

open Strip

local macro "∀setup, " e:term : term => `(∀ [Request] [Design] [Block] [Loom], $e)

/-- Availability of motions, homotopies and canonical strips. -/
class MotionTheory : Prop where
  -- Narrowed strip
  narrow_ok : ∀setup, ∀ {k : ℝ} {g : Grid} {e w : K}, 3 * Jj ≤ k → g.Reg k → DipOK g e w k →
    (narrow g e w).OK k
  narrow_fit : ∀setup, ∀ {k : ℝ} {g : Grid} {e w : K}, g.Reg k → DipOK g e w k →
    (narrow g e w).Fit g
  narrow_joint : ∀setup, ∀ {X R : Type} [Reps X R] {g : X → Grid} {e w : X → K} {U : Set X}
      {k : ℝ}, Grid.Joint g U → LiftsOn e U → LiftsOn w U → (∀ x ∈ U, (g x).Reg k) →
      (∀ x ∈ U, DipOK (g x) (e x) (w x) k) →
    Joint (fun x => narrow (g x) (e x) (w x)) U
  -- The width profile
  narrow_refines : ∀setup, ∀ {k : ℝ} {g : Grid} {e w : K}, g.Reg k → DipOK g e w k →
    (narrow g e w).Refines (base g)
  narrow_dip : ∀setup, ∀ {k : ℝ} {g : Grid} {e w : K}, g.Reg k → DipOK g e w k → g.u 0 ≠ 0 →
      ∀ t, High (3 * Jj) (K.sin (t - g.q 0)) →
    ExactPrice 0 ((narrow g e w).L t / (e + max (|K.sin (t - g.q 0)| - w) 0))
  narrow_center : ∀setup, ∀ {k : ℝ} {g : Grid} {e w : K}, g.Reg k → DipOK g e w k → g.u 0 ≠ 0 →
    ExactPrice 0 ((narrow g e w).L (g.q 0) / e)
  base_dip : ∀setup, ∀ {k : ℝ} {g : Grid}, g.Reg k → ∀ {i}, g.u i ≠ 0 →
      ∀ t, High (3 * Jj) (K.sin (t - g.q i)) →
    ExactPrice 0 ((base g).L t / (g.u i + |K.sin (t - g.q i)|))
  -- Moving argument (gauge recentered)
  exists_follow : ∀setup, ∀ {k : ℝ} {g : K → Grid}, (∀ t ∈ delta, (g t).Reg k) →
      Grid.GapArc g →
    ∃ f, Follow g f
  narrow_slide : ∀setup, ∀ {k : ℝ} {g : K → Grid} {e w : K → K} {f : K → K → K},
      (∀ t ∈ delta, (g t).Reg k) → (∀ t ∈ delta, DipOK (g t) (e t) (w t) k) →
      Grid.GapArc g → DipArc g e w → Follow g f →
    Slide (fun t => (narrow (g t) (e t) (w t)).recenter (f t)) k f
  -- If marks barely move, one can also stay in a fixed gauge
  narrow_slide_id : ∀setup, ∀ {k : ℝ} {g : K → Grid} {e w : K → K},
      (∀ t ∈ delta, (g t).Reg k) → (∀ t ∈ delta, DipOK (g t) (e t) (w t) k) →
      Grid.GapArc g → DipArc g e w →
      (∀ t ∈ delta, ∀ i, (g 0).u i ≠ 0 →
        Price 20 (((g t).q i - (g 0).q i) / level (g 0) (e 0) i)) →
    Slide (fun t => narrow (g t) (e t) (w t)) k (fun _ => id)
  -- Homotopy
  exists_path : ∀setup, ∀ {k : ℝ} {a b : Strip}, 3 * Jj ≤ k → a.OK k → b.OK k →
    ∃ s, Path s a b k
  -- Stability of fit
  of_tiny : ∀setup, ∀ {k : ℝ} {a : Strip} {g h : Grid},
      a.Fit g → 3 * Jj ≤ k → a.OK k → g.Reg k → h.Reg k →
      (∀ i, h.u i = 0 ↔ g.u i = 0) →
      (∀ i, g.u i ≠ 0 → Price (2 * k) (h.q i - g.q i)) →
      (∀ i, g.u i ≠ 0 → ExactPrice 0 (h.u i / g.u i)) →
    a.Fit h

export Box.MotionTheory (exists_follow)

end Box

namespace Strip

export Box.MotionTheory (narrow_ok narrow_fit narrow_joint narrow_refines narrow_dip narrow_center
  base_dip narrow_slide narrow_slide_id exists_path)

namespace Fit

export Box.MotionTheory (of_tiny)

end Fit

variable [MotionTheory]
variable [Request] [Design] [Block] [Loom] {k : ℝ}

theorem base_ok {g : Grid} (hk : 3 * Jj ≤ k) (hg : g.Reg k) : (base g).OK k :=
  narrow_ok hk hg (.base hg)

theorem base_fit {g : Grid} (hg : g.Reg k) : (base g).Fit g :=
  narrow_fit hg (.base hg)

theorem base_joint {X R : Type} [Reps X R] {g : X → Grid} {U : Set X}
    (h : Grid.Joint g U) (hg : ∀ x ∈ U, (g x).Reg k) :
    Joint (fun x => base (g x)) U :=
  narrow_joint h (h.u.comp (LiftsOn.id.pair (.const 0)) fun _ => id)
    (.const 0) hg fun x hx => .base (hg x hx)

theorem base_slide {g : K → Grid} {f : K → K → K}
    (h : ∀ t ∈ delta, (g t).Reg k) (hg : Grid.GapArc g) (hf : Follow g f) :
    Slide (fun t => (base (g t)).recenter (f t)) k f :=
  narrow_slide h (fun t ht => .base (h t ht)) hg (.base hg) hf

theorem base_slide_id {g : K → Grid}
    (h : ∀ t ∈ delta, (g t).Reg k) (hg : Grid.GapArc g)
    (hq : ∀ t ∈ delta, ∀ i, (g 0).u i ≠ 0 →
      Price 20 (((g t).q i - (g 0).q i) / (g 0).u i)) :
    Slide (fun t => base (g t)) k (fun _ => id) := by
  refine narrow_slide_id h (fun t ht => .base (h t ht)) hg (.base hg) ?_
  intro t ht i hi
  rw [show level (g 0) ((g 0).u 0) i = (g 0).u i by unfold level; split; subst i; rfl; rfl]
  exact hq t ht i hi

end Strip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
