module

public import OAI.Geometry.PlaneColoring.Voices.Gate
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Rat

/-!
Abstract signed degree data for the Voice Theorem.

This is the interface between port combinatorics and the linear transport
argument. A single global port set is used, with `ok g` selecting the actual
ports of each gate. Turns are globally defined equivalences, with **no**
requirement that they preserve `ok` (this matters only at centers with
faults). Because they preserve the degree *for the triangle in question*,
they will preserve all relevant signal data.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Voices

noncomputable section

open Function Side

structure Board (P : Type*) where
  ok : Gate → P → Prop
  B : P → P → ℚ
  rot : Gate → Equiv.Perm P
  /-- Ports that should have matching amplitudes (e.g., on a common face). -/
  test : Gate → P → P → Prop
  center : P → Prop
  /-- Some incident face has the indicated palette. -/
  mark : P → Finset (Fin 6) → Prop
  /-- Signed edge weights from the faces of one triangle. -/
  w : Gate → Side → P → P → ℚ
  /-- Degree for a choice of triangle. -/
  m : Gate → Side → P → ℚ

  B_ok {g p q} : B p q ≠ 0 → ok g q → ok g p
  B_finite (q) : (support (B · q)).Finite
  B_rot (g p q) : B (rot g p) (rot g q) = B p q
  rot_normal {g p} : ¬ center p → rot g p = p
  mark_rot (g p T) : mark (rot g p) T ↔ mark p T
  mark_base {g p T} : ok g p → mark p T → g.base ∈ T
  mark_test {g p T} : ok g p → mark p T → g.link 0 ∈ T →
    ∃ q, test g p q ∧ mark q T

  w_ok {g s p q} : w g s p q ≠ 0 → ok g p
  w_A (g s p q) : w g.A s.flip q p = w g s p q
  w_finite (g s p) : (support (w g s p)).Finite
  w_test {g s p q} : w g s p q ≠ 0 → test g p q
  compare {g s p q r u} : test g p q → w g s r u ≠ 0 → B p r = B q u
  /-- Complete a contributing edge with a third port from the same face. -/
  corner {g p q} : w g plus p q ≠ 0 →
    ∃ r, test g.R (rot g p) r ∧
      test g.A.L ((rot g.A.L).symm q) (rot g.R.A r)

  m_eq (g s p) : m g s p = ∑ᶠ q, w g s p q
  m_rot (g p) : m g.R minus (rot g p) = m g plus p
  /-- Degree is side-independent unless a bad triple contains both colors. -/
  m_coh {g p} : ok g p → (∀ T, g.Bad T → mark p T → g.link 0 ∉ T) →
    m g plus p = m g minus p

  shield {g : Gate} {s p q r} : center p → (∀ T, g.Bad T → ¬mark p T) →
    w g s p q ≠ 0 → B r q ≠ 0 → (∀ T, g.Bad T → ¬mark r T)

@[ext]
structure Signal (P : Type*) where
  g : Gate
  f : P → ℚ

namespace Board

variable {P : Type*} (b : Board P)

/-- A signal satisfies the eigen-equation for a choice of side. -/
structure Weak (t : ℚ) (s : Side) (x : Signal P) : Prop where
  nz : t ≠ 0
  finite : (support x.f).Finite
  law (p) : t * x.f p = ∑ᶠ q, b.B p q * (b.m x.g s q * x.f q)

def R (x : Signal P) : Signal P := ⟨x.g.R, x.f ∘ (b.rot x.g).symm⟩

def L (x : Signal P) : Signal P := ⟨x.g.L, x.f ∘ b.rot x.g.L⟩

def send (t : ℚ) (s : Side) (x : Signal P) : Signal P :=
  ⟨x.g.A, fun q => (∑ᶠ u, b.B q u * ∑ᶠ p, b.w x.g s p u * x.f p) / t⟩

def A (t : ℚ) : Signal P → Signal P := b.send t plus

def Fault (x : Signal P) (T : Finset (Fin 6)) : Prop :=
  x.g.Bad T ∧ ∃ p, x.f p ≠ 0 ∧ b.mark p T

def Clean (x : Signal P) : Prop := ∀ T, ¬ b.Fault x T

structure Voice (t : ℚ) (x : Signal P) : Prop extends b.Weak t plus x where
  clean : b.Clean x

structure Clear (t : ℚ) (x : Signal P) : Prop extends b.Voice t x where
  ca : b.Clean (b.A t x)
  cr : b.Clean (b.A t (b.R x))
  cl : b.Clean (b.A t (b.L x))

/-- Mixed moment used for signed conservation in the orbit argument. -/
def moment (H : ℚ → ℚ → ℚ → ℚ) (x y z : Signal P) : ℚ :=
  ∑ᶠ p, b.m x.g plus p * H (x.f p) (y.f p) (z.f p)

end Board

end
end OAI.Geometry.PlaneColoring.Voices
