module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Tripod

/-!
# Bounded-score criterion

We set up an intermediate criterion in spectator splitting. There are
two bounds in play: the full solution balls, and the bare balls (ball
inequalities without requiring compatibility, active support, or
equations). The criterion is:

* For complementary steps, say two smaller scores with bare bounds
  (and the first score supported on the active axes), upon pushing
  and adding, land in a full solution ball. Then the first score was
  already in a full solution ball (same radius as its bare bound).
* For an arbitrary step, push a score in a full solution ball. Then
  any bare bound on the pushed score is already a full solution
  bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Width
open Gait Studio
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (S : Finset (Place ℚ)) {J : Type} [Fintype J] (r : Echo.Radar K J)

/-- The bare gauge. -/
abbrev bare (d : Desk K) :=
  ACloud.pi (d.concerto B T r).line

/-- Full solution ball. -/
abbrev full (d : Desk K) (A : Finset ℕ) :=
  (d.concerto B T r).Ball A (tests 0.06)

structure Duet : Prop where
  raise {A z d e} (s : Step D S A z d e) {y a b}
    (solves : y ∈ full B T r d A a)
    (bounds : push B T r d e y ∈ (bare B T r e).ball b) :
    push B T r d e y ∈ full B T r e A b
  split {A z d d' e} (s : Tripod D S A z d d' e) {y y' a a' b}
    (bounds : y ∈ (bare B T r d).ball a)
    (bounds' : y' ∈ (bare B T r d').ball a')
    (off : ∀ x ∉ A, y x = 0)
    (solves : push B T r d e y + push B T r d' e y' ∈ full B T r e A b) :
    y ∈ full B T r d A a

variable {B T S r} {d e : Desk K} {A : Finset ℕ} {a : ℝ≥0}
  {y : (d.concerto B T r).Score}

theorem bare_of_full (h : y ∈ full B T r d A a) :
    y ∈ (bare B T r d).ball a :=
  fun x => (h.1 x).1

theorem push_off {x : ℕ} (h : y x = 0) : push B T r d e y x = 0 := by
  funext k j
  rw [push_apply, h]
  exact map_zero _

end OAI.NumberTheory.Langlands.BlochKato.TP.Width
