module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plays
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Meter

/-!
# Spectator splitting

This is the API in TP RAMPA for splitting across a spectator.

At any ensemble of at least two active axes, increasing an offset pole
at a spectator axis takes solutions into solutions at the larger offset,
by unary rise coordinate by coordinate. Two such maps into a common
larger offset give an actual direct sum decomposition under a Chinese
remainder condition (disjoint increments that use up the width).

Here by solutions we mean tame scores in the solution gauge, so the
interpretation assumes readiness (`Concerto.Ready`); as elsewhere the
notation makes sense even without this.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Width
open Gait Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Increasing the pole at a spectator. -/
structure Step (D : Cadre K) (S : Finset (Place ℚ)) (A : Finset ℕ) (z : ℕ)
    (d e : Desk K) : Prop where
  src : d.Plays D S
  dst : e.Plays D S
  many : 2 ≤ A.card
  idle : z ∉ A
  off : ∀ x ≠ z, d.v x = e.v x
  le : d.v z ≤ e.v z

variable {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (S : Finset (Place ℚ))
  {J : Type} [Fintype J] (r : Echo.Radar K J)

/-- Solution module, abbreviated. -/
abbrev sol (d : Desk K) (A : Finset ℕ) : Submodule T.target.R (d.concerto B T r).Score :=
  ((d.orchestra B T r).auditorium A).tame

/-- Ambient map by pointwise rise. -/
def push (d e : Desk K) :
    (d.concerto B T r).Score →ₗ[T.target.R] (e.concerto B T r).Score :=
  LinearMap.piMap fun x => LinearMap.piMap fun k => LinearMap.piMap fun _ : J =>
    B.rise T (d.page x k) (e.page x k)

theorem push_apply (d e : Desk K) (y) (x k : ℕ) (j : J) :
    push B T r d e y x k j =
      B.rise T (d.page x k) (e.page x k) (y x k j) := rfl

/-- Spectator rise and splitting law. -/
structure Law : Prop where
  raise {A z d e} : Step D S A z d e →
    Set.MapsTo (push B T r d e) (sol B T r d A) (sol B T r e A)
  tame {A z d e} : Step D S A z d e → ∀ {x}, x ∈ A → ∀ k,
    Set.MapsTo (B.rise T (d.page x k) (e.page x k))
      (B.cloud T (d.page x k)).tame (B.cloud T (e.page x k)).tame
  split {A z d d' e} : Step D S A z d e → Step D S A z d' e →
    REC.Split (D.b z) (d.v z) (d'.v z) (e.v z) →
    Set.BijOn ((push B T r d e).coprod (push B T r d' e))
      ((sol B T r d A) ×ˢ (sol B T r d' A)) (sol B T r e A)

namespace Law

variable {B T S r} (L : Law B T S r) {A : Finset ℕ} {z : ℕ} {d d' e : Desk K}

/-- Rise on solutions. -/
def rise (h : Step D S A z d e) : sol B T r d A →ₗ[T.target.R] sol B T r e A :=
  (push B T r d e).restrict (L.raise h)

theorem rise_apply (h : Step D S A z d e) (y) (x k : ℕ) (j : J) :
    (L.rise h y).val x k j =
      B.rise T (d.page x k) (e.page x k) (y.val x k j) := rfl

private theorem coprod_restrict {R X X' Y : Type} [Semiring R]
    [AddCommMonoid X] [AddCommMonoid X'] [AddCommMonoid Y]
    [Module R X] [Module R X'] [Module R Y]
    {f : X →ₗ[R] Y} {f' : X' →ₗ[R] Y}
    {P : Submodule R X} {P' : Submodule R X'} {Q : Submodule R Y}
    (hf : Set.MapsTo f P Q) (hf' : Set.MapsTo f' P' Q)
    (hs : Set.BijOn (f.coprod f') (P ×ˢ P') Q) :
    Function.Bijective ((f.restrict hf).coprod (f'.restrict hf')) := by
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩ ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩ e0
    have e1 := congrArg Subtype.val e0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj <|
      hs.injOn (x₁ := (y, y')) (x₂ := (w, w')) ⟨hy, hy'⟩ ⟨hw, hw'⟩ e1
    rfl
  · rintro ⟨w, hw⟩
    obtain ⟨⟨y, y'⟩, ⟨hy, hy'⟩, e0⟩ := hs.surjOn hw
    exact ⟨(⟨y, hy⟩, ⟨y', hy'⟩), Subtype.ext e0⟩

theorem bijective (h : Step D S A z d e) (h' : Step D S A z d' e)
    (s : REC.Split (D.b z) (d.v z) (d'.v z) (e.v z)) :
    Function.Bijective ((L.rise h).coprod (L.rise h')) :=
  coprod_restrict (L.raise h) (L.raise h') (L.split h h' s)

end Law

end OAI.NumberTheory.Langlands.BlochKato.TP.Width
