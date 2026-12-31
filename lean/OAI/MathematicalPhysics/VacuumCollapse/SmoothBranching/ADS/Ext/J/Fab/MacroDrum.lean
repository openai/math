module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Chimes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable

/-!
# Layouts: dense sampling within a stencil

API shared between long payload and Tanner layouts. ADS, "Sampling
on a level cube." To run a campaign we need a grid covering the whole
monad near a pattern; then we need a second grid enumerating chirps.
We index the grids by "digit" tablets. The number of axes needed
doesn't scale with any of the (potentially large) word lengths; we
move just the principal five legs. This file gives the macroscopic
grids and indexing, agnostic of the later steps of constructing the
actual waves and choosing chirps.

The main API is `DrumTheory`. Also included is a preparation lemma
for a gapped reserve family (`distinct`); it's one use of the same
charge-genericity mechanism that also gives the macroscopic prototypes
in the Tanner case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Det
open scoped Topology

namespace Macro

/-- No bounded integer relation of charges beyond balance itself. -/
def Distinct {N : ℕ} (M : ℕ) (w : Shape ℝ N) : Prop :=
  ∀ a : Quire N → ℤ, (∀ i, (a i).natAbs ≤ M) →
    ∑ i, (a i : ℝ) * (w i).q = 0 → ∃ k, ∀ i, a i = k

variable [Zoom] {N : ℕ}

/-- Cast a leg to `K`. -/
def promote (a : Leg ℝ) : Leg K :=
  ((K.real a.q, K.real a.y, K.real a.spin), K.real a.I)

variable [Request] [Design] [Forecast] [Stencil]

/-- Macroscopic digit grid with prescribed extras, and each digit
always giving a square of experiments. -/
structure Display (D : Tablet) (w : Shape ℝ N) (U : Set (Shape ℝ N)) where
  rot : D → Line → Shape K N
  lifts : Lifts rot
  balanced (d l) : (rot d l).Balanced
  shadow (d l) : ∃ v ∈ U, Shadows (rot d l) v
  extra (d l i) : rot d l (.inr i) = promote (w (.inr i))
  stack (d l l' i) : (rot d l i).1 = (rot d l' i).1
  cell (d l l' i) :
    l.cell i = l'.cell i → rot d l (.inl i) = rot d l' (.inl i)

/-- Coverage predicate, for the swings of a grid to hit an angular
target. All balanced monad movements of the principal legs and all
action matrices are attainable to pitch precision. -/
def Coverage (s : Stage) {D : Type} (f : D → Line → Shape K N) (t : ℝ) : Prop :=
  ∃ (w : Shape ℝ N) (e : Event ℝ N) (w₀ : Shape K N),
    Target s.model w e ∧ e.s = t ∧ w₀.Balanced ∧ Shadows w₀ w ∧
    ∀ (v : Shape K N) (I : Cell → K),
      v.Balanced → Shadows v w →
      (∀ i, v (.inr i) = w₀ (.inr i)) →
      (∀ c : Cell, Shadows (I c) (w (.inl c.1)).I) →
      ∃ d, ∀ l, Price (s.ny 0.2) (f d l - v.setI (I ∘ l.cell))

/-- Two digit alphabets, for monad movements and for chirps, with
services for every template. No liftability between templates is
needed; one uses only finitely many. -/
structure Drum (s : Stage) where
  Digit : Tablet
  size : Price (s.ny (-100)) (tabCard Digit)
  nonempty : Nonempty Digit
  show_rot {n : ℕ} {w : Shape ℝ n} {e : Event ℝ n} {U : Set (Shape ℝ n)} :
    Target s.model w e → U ∈ 𝓝 w →
    ∃ a : Display Digit w U, ∀ᶠ t in 𝓝 e.s,
      ∀ u : ℝ, Model.SameAngle u t → Coverage s a.rot u
  Chirp : Tablet
  size_chirp : Price (s.ny (-100)) (tabCard Chirp)
  step : Chirp → Cell → K
  step_lifts : Lifts step
  step_ok (i c) : Step s (step i c)
  step_covers (f : Cell → K) : (∀ c, Step s (f c)) → ∃ i, step i = f

end Macro
open Macro

variable [Request] [Design] [Forecast] [Stencil]

class DrumTheory : Prop where
  distinct (m : Model) (t : ℝ) (M : ℕ) :
    m.JCond → ∃ (w : Shape ℝ 0) (e : Event ℝ 0),
      Target m w e ∧ e.s = t ∧ ∀ᶠ v in 𝓝 w, Ahead v ∧ Distinct M v
  roll [Zoom] (s : Stage) : s.Valid → Nonempty (Drum s)
  finite_cover {X : Type} (P : X → ℝ → Prop) :
    (∀ t : ℝ, ∃ x, ∀ᶠ t' in 𝓝 t, ∀ u, Model.SameAngle u t' → P x u) →
    ∃ (n : ℕ) (f : Fin n → X), ∀ t, ∃ i, P (f i) t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab
