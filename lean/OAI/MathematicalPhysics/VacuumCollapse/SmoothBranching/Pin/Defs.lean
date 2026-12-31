module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# The pin: basic statuses

See Xa1.3, Xd2, Ac1.1.

We study two-way trapped rays using the projective bicharacteristic return map in a
periodic geometry. The dynamics of interest occur in a region (`K`) in *physical space*
throughout time. In the crease case this is a whole shell; for a closed-pin horizon,
one must localize to e.g. a suitable angular cap, since the rest of the horizon has
other trapped rays.

These status definitions are chosen for repeated use of the pin persistence argument
through calibration:

* `Up` detects "upper" periodic rays, including the saddle-node ray at tangency.
* `Split` and `Clear` are only about upper periodic rays at a given period. They are
  open conditions. The near-tangency analysis can give stronger conclusions e.g.
  about the set of *all* trapped rays, but these are not generally needed along paths
  through split (or clear) geometries.
* `Tangency` is the main condition, including uniqueness among *all* trapped rays.
  This is the reference condition in the crossing mechanism.
* None of these conditions includes the regularity, periodicity etc assumptions on
  the geometry. One should also have at least `Setup`.

Time is **expansion** time. In this direction a split upper ray has multiplier LESS
than 1; at tangency the second order coefficient is NEGATIVE. Furthermore our
bicharacteristic convention uses covectors pairing nonnegatively with future causal
vectors (opposite the sign of p in the manuscript's pin analysis). Thus the center
direction is oriented by NEGATIVE pairing `taut`. It is the `pre` direction in the
closed-pin-horizon case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

open Bichar

variable (g : Met) (P : ℝ) (K : Set (V 3)) (e : Phase)

def cage : Set (V 4) := sp ⁻¹' K

structure Setup (g : Met) (P : ℝ) (K : Set (V 3)) : Prop where
  pos : 0 < P
  period : shift P g = g
  compact : IsCompact K
  regular : ∀ x ∈ cage K, Regular g x

/-- A two-way trapped ray, normalized on slice zero. -/
structure Trapped (g : Met) (K : Set (V 3)) (e : Phase) : Prop where
  unit : rad e.2 = 1
  stays : ∀ t, Through g (cage K) 0 e t

structure Root (g : Met) (P : ℝ) (K : Set (V 3)) (e : Phase) : Prop extends Trapped g K e where
  fixed : pRay g 0 e P = e

/-- A periodic ray candidate for an upper root (including tangency). -/
structure Up (g : Met) (P : ℝ) (K : Set (V 3)) (e : Phase) : Prop extends Root g P K e where
  le : mult g 0 e P ≤ 1

def Clear : Prop := ¬ ∃ e, Up g P K e

/-- Splitting detected by a unique, non-neutral upper root.
We ask that it be nondegenerate, for ease of continuation. -/
structure Split (g : Met) (P : ℝ) (K : Set (V 3)) (e : Phase) : Prop extends Up g P K e where
  enclosed : Trapped g (interior K) e
  lt : mult g 0 e P < 1
  simple : ∀ v, phaseD (pRay g) 0 e P v = v → v = 0
  uniq : ∀ e', Up g P K e' → e' = e

/-- No nonzero bounded entire orbit on the contact kernel for the linearized
projective return. (Its ambient derivative kills the radial-in-p direction.) -/
def HyperSide : Prop :=
  ∀ u : ℤ → Phase, (∀ i, u (i + 1) = phaseD (pRay g) 0 e P (u i)) →
    (∀ i, taut e (u i) = 0) → (∃ C, ∀ i, ‖u i‖ ≤ C) → u = 0

/-- The oriented center vector for the linearized return, with saddle-node sign.
By the contact multiplier formula, the derivative in `sign` gives the second
derivative along a center curve in the pre orientation, when available.
We use the 2-jet information directly. -/
structure Center (g : Met) (P : ℝ) (e v : Phase) : Prop where
  pair : taut e v = -1
  fixed : phaseD (pRay g) 0 e P v = v
  sign : fderiv ℝ (fun z => mult g 0 z P) e v < 0

/-- Pin tangency. -/
structure Tangency (g : Met) (P : ℝ) (K : Set (V 3)) (e : Phase) : Prop extends Up g P K e where
  enclosed : Trapped g (interior K) e
  neutral : mult g 0 e P = 1
  side : HyperSide g P e
  center : ∃ v, Center g P e v
  uniq : ∀ e', Trapped g K e' → e' = e

/-- The crossing regime: one of the three mutually exclusive outcomes. -/
def Crossing : Prop :=
  Clear g P K ∨ (∃ e, Split g P K e) ∨ ∃ e, Tangency g P K e

variable {g P K e} {e' : Phase}

lemma Up.not_clear (h : Up g P K e) : ¬ Clear g P K := fun hc => hc ⟨_, h⟩

lemma Split.not_tangency (h : Split g P K e) : ¬ Tangency g P K e' := by
  intro ht
  cases h.uniq _ ht.toUp
  exact h.lt.ne ht.neutral

lemma Tangency.not_split (h : Tangency g P K e) : ¬ Split g P K e' :=
  fun hs => hs.not_tangency h

lemma Crossing.cases_up (h : Crossing g P K) (he : Up g P K e) :
    Split g P K e ∨ Tangency g P K e := by
  rcases h with hc|⟨e', hs⟩|⟨e', ht⟩
  · exact absurd hc he.not_clear
  · cases hs.uniq _ he; exact .inl hs
  · cases ht.uniq _ he.toTrapped; exact .inr ht

lemma Crossing.unique_up (h : Crossing g P K) (he : Up g P K e) (he' : Up g P K e') :
    e = e' :=
  (h.cases_up he').elim (fun hs => hs.uniq _ he) (fun ht => ht.uniq _ he.toTrapped)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin
