module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Blip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Hue

/-!
# Signal: the finite test underlying Gear

No slots or Zoom in the equation. `Signal.beam` is the pro-lattice
test Q used inside `Harness`: it's just Echo's positive primitive Blip
plus an error constrained to low. Works at any floor m and tolerance
t (radius for that error); in application these depend on frequency p.
Recall that `D.tower a` is at pulse rectangle a and the projection from
`.Full` is simply the reading of an integral tuple at floor m.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open scoped Echo.High

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
structure Signal where
  x : ℕ
  y : ℕ
  p : ℕ
  e : Seam K
  a : ℕ →₀ Pole K
  b : ℕ →₀ Pole K
  g : ℕ →₀ Pole K
  w : ℕ →₀ Pole K
  v : ℕ →₀ Pole K

namespace Signal

variable {J : Type} [Fintype J] {D : Cadre K}
  (s : Signal K) (r : Echo.Radar K J) (dye : D.Pigment)

def hum (m : ℕ) [NeZero m] (i : J)
    (z : J → (D.tower s.a).Full) (w : J → (D.tower s.b).Full)
    (ε : D.X (.pair m) s.v) : Prop :=
  Echo.Blip r D (.pair m) s.x s.y s.p s.e s.g s.w s.v i
    ((D.tower s.a).proj m (z i)).val (fun j => ((D.tower s.b).proj m (w j)).val) ε.val

def beam (m : ℕ) [NeZero m] (t : ℝ)
    (z : J → (D.tower s.a).Full) (w : J → (D.tower s.b).Full) : Prop :=
  ∀ i, ∃ ε ∈ dye.onBox m s.v t, s.hum r m i z w ε

end Signal

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
