module

public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Bare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Altitude
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Gift
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spire

/-!
# Visibility and leading fees on contact operations

Fix station slots `X` and `Y`. A `Parcel` specifies gifts
(i.e. families of T, S operations) depending on task at such slots.

`XSpire` (`YSpire`): a reading on X (reading on Y and averaged
reading on X) has the polynomial law on normalized T (S) targets,
over a domain of tasks and along a line of fixed slope. This is
aperture vs total width of the static satellite.

`Flare` at a task: weak visibility on X for all its T operations,
measured by the full cash-arrow.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open DG CategoryTheory LatticeModifications Cache Sweep Detect.Signal

variable {M : Type}

/-- Bow corresponding to one token. Defeq to `Glow.castBow (b.cash w)`. -/
@[instance_reducible]
def cashBow {X : DGCat.{0}} [Stable X] (w : M) (b : Nick M X X) : Bow X.triCat where
  A := b.src.h
  T := b.tgt.h
  β := (underlying X X).map (b.cash w)
  exactA := b.src.exact
  exactT := b.tgt.exact

namespace Parcel

variable {X Y : Dial} (u : Parcel M X Y)

/-- Weak visibility for one task, charged raw. -/
def Flare (G : Detect.Signal.Grid) (τ : Task M) (w : X.C.Obj → ℝ) : Prop :=
  ∀ y b, b ∈ (u τ).T y →
    BareBeacon (heights X) G (cashBow τ.mask b) w (u τ).rate

/-- Graph collecting observations of a reading across some nominated
operations and tasks. -/
def plot {X Y : DGCat.{0}} (D : Set (Task M)) (rate : Task M → ℝ)
    (active : Task M → Set (Nick M X Y)) (w : Y.Obj → ℝ)
    (v : X.Obj) (a : ℚ) (val : ℝ) : Prop :=
  ∃ τ ∈ D, τ.a = a ∧ ∃ b ∈ active τ, val = rate τ * w (b.tgt.ob v)

/-- Static X aperture polynomial law with leading value the reading
on the input object. -/
def XSpire (D : Set (Task M)) (d : ℕ) (s : ℚ) (w : X.C.Obj → ℝ) : Prop :=
  ∀ v, Spire d (w v)
    (plot D (fun τ => (u τ).rate)
      (fun τ => (u τ).T (τ.label+s*τ.a)) w v)

/-- Y version; leading value an averaged reading. -/
def YSpire (D : Set (Task M)) (d : ℕ) (s : ℚ)
    (w : Y.C.Obj → ℝ) (av : X.C.Obj → ℝ) : Prop :=
  ∀ v, Spire d (av v)
    (plot D (fun τ => (u τ).rate)
      (fun τ => (u τ).S (τ.label+s*τ.a)) w v)

end Parcel

namespace Parcel

variable {X Y : Dial} {u : Parcel M X Y} {τ : Task M}
  {G : Detect.Signal.Grid} {E : Type*} [AddCommMonoid E] [Module ℝ E]

lemma Flare.span {D : Set E} (f : E →ₗ[ℝ] (X.C.Obj → ℝ))
    (h : ∀ w ∈ D, u.Flare G τ (f w))
    (w : E) (mem : w ∈ Submodule.span ℝ D) : u.Flare G τ (f w) := by
  intro y b hb
  induction mem using Submodule.span_induction with
  | mem w hw => exact h w hw y b hb
  | zero => rw [map_zero]; exact BareBeacon.zero
  | add w v _ _ p q => rw [map_add]; exact p.add q
  | smul r w _ p => rw [map_smul]; exact p.smul r

end Parcel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
