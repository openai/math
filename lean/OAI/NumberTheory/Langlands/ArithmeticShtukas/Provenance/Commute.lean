module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Rank

/-!
# Entries at rank

Extend by names and clock colors, jointly approved, positive
polarization relation, with prices that don't hear the kernel.
Thus larger palette can redeem source prices in its own open cone.

In `Commuting`, the names of two successive parlors needn't be
nested unless a single entry is being used. No requirement on reuse
of names not on the intermediate parlor.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}] (G : GGov g L) (D : Depot L)

/-- Criterion for expanding the face `X` in full palette `y`.
At the limiting colors:
1. price Euler polynomials at this very station are invariant
   in polarization-kernel directions;
2. sum of polarization columns belongs to the linear span of
   those from `X`.

See also P5 face projection. Dummy clock rows included. -/
def Expands (X : Face) (y : Parlor g) (j : G.Pad mainU) :=
  ∃ col : Col → g.clock.Color,
    (∀ a ∈ y.shape, Tendsto (y.col a) mainU.f (𝓝 (col a))) ∧
    (salon G D y j).P.Nominal (g.clock.polar (fun a : y.shape => col a.1)) ∧
    ∃ w : X → ℝ,
      g.clock.polar (fun a : X => col a.1) w =
      g.clock.polar (fun a : y.shape => col a.1) 1

/-- One name-extending entry.
Within the larger parlor, via common desks without changing
visible face; then widen visible face at final desk. -/
structure Enters (x y : Parlor g) (i j : G.Pad mainU)
    (f : (salon G D x i).C ⟶ (salon G D y j).C) : Prop where
  src : OpenPad G x i
  dst : OpenPad G y j
  edge : x ≤ y
  expands : Expands G D x.shape y j
  passage :
    ∃ a, Via D (G.years _) (rankRoll G y) x.shape i j a ∧
      f = a ≫ D.enter _ _ x.shape y.shape j.data

variable (n : ℕ)

/-- A parlor full of stars (rich enough in clock directions). -/
abbrev Starry (x : Parlor g) :=
  (g.district (loose g) _).Pal n x

/-- Route by entries and inverse entries, staying starry. -/
inductive Commuting :
    (x y : Parlor g) → (i j : G.Pad mainU) →
      ((salon G D x i).C ⟶ (salon G D y j).C) → Prop
  | entry {x y i j f} :
      Starry n x → Starry n y → Enters G D x y i j f →
      Commuting x y i j f
  | trans {x y z i j k f h} :
      Commuting x y i j f → Commuting y z j k h →
      Commuting x z i k (f ≫ h)
  | symm {x y i j} {f} [IsIso f] :
      Commuting x y i j f →
      Commuting y x j i (inv f)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
