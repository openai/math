module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Word

/-!
# Sectors and pressure
## Definitions

Graded arrays are placed tensors with two blocks of infinite *degree* legs, each
indexed by `ℕ`, carrying additive degree scores. Their ordinary legs use a centered
label system, matching the application to Bose systems.

*Sectors* are finite tensors with fixed degree totals across any number of copies.
Pressure is the supremum of sector rates over **all** finite powers and sectors;
we use unmarked arrays only. (In the tag argument a scalar can be used in place
of a formal marker.)

Follows ERH §8.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor Graded

/-- A graded array. Parameters:
* `K` the coefficient type.
* `L` indexes the classical labels in a centered label tensor. `label` gives the
  view; full knowledge at 0 is implicit, i.e. added automatically in `sectorView`.
* `X` and `I` index the degree legs (row legs and tap legs respectively).
* Labels and leg types `L, X, I` should be finite.

`coeff l d` is the entry at label `l` and degree tuple `d`. In interpreting as a
placed tensor, ordinary leg combinations incompatible with any label have entries
equal to zero. -/
@[ext]
structure Graded (K L X I : Type) where
  label : View Plane L
  row : X → Plane
  tap : I → Plane
  score : Deg X I →+ ℝ
  coeff : L → Deg X I → K

namespace Graded

variable {K L X I : Type} (a : Graded K L X I)

/-- Sector entries at `n` labels and a degree word. -/
def sector [CommMonoid K] (n : ℕ) (d : Deg X I)
    (x : (Fin n → L) × Word n d) : K :=
  ∏ i, a.coeff (x.1 i) (x.2 i)

variable [Finite X] [Finite I]

/-- Placement of the degree legs only. -/
def degreeView : View Plane (Deg X I) :=
  let place (J : Type) [Finite J] (loc : J → Plane) : View Plane (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (loc j) ℕ)).comap (fun f => f)
  (place X a.row).prod (place I a.tap)

@[simp] theorem degreeView_rel (s : Plane) (d e : Deg X I) :
    a.degreeView.rel s d e ↔
      (∀ x, s = a.row x → d.1 x = e.1 x) ∧
      (∀ i, s = a.tap i → d.2 i = e.2 i) := Iff.rfl

/-- Sector placement, with label leg at zero. -/
def sectorView (n : ℕ) (d : Deg X I) : View Plane ((Fin n → L) × Word n d) :=
  (a.label.center.pow n).prod ((a.degreeView.pow n).comap Word.val)

variable [Finite L] [Field K] {v : AbsoluteValue K ℝ}

/-- Unscored price of a sector. -/
def cost (p : PlanePrice v) (n : ℕ) (d : Deg X I) : WithBot ℝ :=
  p.cost (a.sectorView n d) (a.sector n d)

/-- Sector rate, only used when `n > 0` and sector nonzero. -/
def rate (p : PlanePrice v) (n : ℕ) (d : Deg X I) : ℝ :=
  ((a.cost p n d).unbotD 0 + a.score d) / n

/-- Supremum of rates on nonzero sectors. May be infinite. -/
def pressure (p : PlanePrice v) : EReal :=
  ⨆ (n : ℕ) (_ : 0 < n) (d : Deg X I) (_ : a.sector n d ≠ 0), (a.rate p n d : EReal)

end Graded

end OAI.NumberTheory.ExtendedRiemannHypothesis
