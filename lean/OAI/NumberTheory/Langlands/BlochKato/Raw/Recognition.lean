module

public import OAI.NumberTheory.Langlands.BlochKato.Raw.Tablet
public import OAI.NumberTheory.Langlands.BlochKato.Section.RRAPI

/-!
# Recognition principle for raw regular grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Raw

open MeasureTheory
open scoped ENNReal

open Section
open scoped NNReal

variable {D : DivSys} {F : Fam D}

def axis (M : F.Model) (i : Bool) : Tablet F.Generic :=
  ⟨F.Good, fun x => (M.charge i x).toReal⟩

def polar (M : F.Model) (a b : ℝ≥0) : Tablet F.Generic :=
  ⟨F.Good, fun x => (a:ℝ) * (axis M false).bill x + (b:ℝ) * (axis M true).bill x⟩

structure Badge {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (T : Tablet L) (D : Degree L) {x y : L} (h : x ≤ y) : Prop extends Tablet.FaithfulCell T D h where
  finite : T.energy x y < ∞
  total : (D.slice' h).total = T.bill y - T.bill x
  pair : (D.slice' h).hn.pair (D.slice' h).hn = (T.energy x y).toReal

/-- Recognition of regular filtrations in the fractional-family formulation.
Actual good cuts are the raw test domain, completed charges are those used
in the variational calculus. Energy convention: integral of calls on the
two tails (raw; `Tablet.energy`), or equivalently (on cells) squared HN
norm. `Fam.Regular` refers to Regular of both free axis *completed* charges. -/
structure Recognition (M : F.Model) : Prop where
  good (x) : F.Good x ↔ F.Actual x ∧ ∀ i, M.charge i x ≠ ⊥
  finite {x} : F.Good x → ∀ i, M.charge i x = (axis M i).bill x
  fits_axis (i) : (axis M i).Fits (M.axis i)
  fits_polar {a b} (ha : 0 < a) (hb : 0 < b) : (polar M a b).Fits (M.mix a b)
  grid {n} (A : FlagChain F.Generic n) {a b} (ha : 0 < a) (hb : 0 < b) :
    (polar M a b).Grid A ↔ ∀ k, F.Regular (A.cut k)
  cell_axis {x y} (h : F.Cell x y) (i) :
    Badge (axis M i) (M.axis i) h.le
  cell_polar {x y} (h : F.Cell x y) {a b} (ha : 0 < a) (hb : 0 < b) :
    Badge (polar M a b) (M.mix a b) h.le

end OAI.NumberTheory.Langlands.BlochKato.Raw
