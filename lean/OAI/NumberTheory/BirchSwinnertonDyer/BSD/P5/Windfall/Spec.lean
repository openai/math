module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Toll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Backdrop

/-!
# Recovery specification

One denominator for all lengths. The map back to the wire is
integral after weighting; reading out to the longer sheets it
admits the sharp price (even though we don't yet have sharp prices
on this wire). Use at widths subquadratic in cutoff units.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α : Type} {b : Budget α}

/-- Unary twist uniform over each rational place. -/
def Uniform {u : α → ℝ} (d : Twist Unit (Ctrl u Pole) (Ctrl u Seam)) : Prop :=
  ∀ i, ∃ (m : P3.Odd.Backdrop) (s : ℝ), d.pole () i = m.atDepth s

/-- Good denominator: it and its inverse can be used
in sharp estimates. -/
structure Fare (R : Realization) [R.World] (n : Toll b.loose) : Prop where
  pos : ∀ i, 0 < n.val i
  tame : (fund R true).Tame b (fun i =>
    algebraMap ℚ (Metal R) ((n.val i : ℚ)⁻¹))
  psm {I : Type} {B : α → AxBlock ℝ I} {cash : Bool} {X}
    (x : Ward (booth R b B cash) X) : x.PSM x (n.center.onObj.app X)
  pse {I : Type} {B : α → AxBlock ℝ I} {cash : Bool} {X}
    (x : Ward (booth R b B cash) X) : x.PSE x (n.center.onObj.app X)

namespace Draft

variable {C : Context} {P : Primary}
  {B : α → AxBlock ℝ Unit} {c : α → ℝ} (u : Draft C P b B () c)
  (d : OTb b.loose Unit) (s : Cut (Ctrl b.loose.u ℝ))

abbrev ratio (_u : Draft C P b B () c) (d : OTb b.loose Unit) (i : α) : ℝ :=
  d.width () i / Real.exp (c i)

structure Ready : Prop where
  room : ∀ i, Roomy C (B i) 1
  uniform : Uniform d
  conc : Concentrated u.X d
  nonneg : 0 ≤ d.width ()
  length : d.width () + u.charge ≤ s.val

/-- Cleared-denominator recovery preserving the initial width. -/
structure Recovery where
  n : Toll b.loose
  get : u.Sheet d s ⟶ u.Wire d
  ret : u.post d s ≫ get = n.center.onObj.app _
  pre (t) (h : t ≤ s) (hw : t.val ≤ d.width ()) :
    get ≫ u.post d t = n.center.onObj.app _ ≫ u.tear d h

structure Receipt extends u.Recovery d s where
  fare : Fare C.R n
  paid (t) (h : s ≤ t) :
    (u.sheet d s).Paid (u.sheet d t) (get ≫ u.post d t)

variable {u d s}

theorem Ready.width_le (r : u.Ready d s) : d.width () ≤ s.val :=
  (le_add_of_nonneg_right u.charge_nonneg).trans r.length

end Draft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
