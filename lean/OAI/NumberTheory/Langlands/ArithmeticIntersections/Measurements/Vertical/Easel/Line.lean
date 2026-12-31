module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Supply
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Palette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.CaptureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.VCut

/-!
Component evidence after installation at time t.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly Oscillator Filter Literal Mask Capture

variable {p : ℕ} [Fact p.Prime] {I J W N L M : Type}

/-- Strip wire with symmetric span, scores at least `floor`, center stock grade -1. -/
structure Peg (c : LocalScene p N) (K : Kit c.s p N L)
    (t span floor : ℝ) (o : Var) : Prop where
  mem : o ∈ K.osc.dom
  delta : K.osc.delta o = 0
  lo : (K.osc.port o).lo = t - span
  hi : (K.osc.port o).hi = t + span
  row : floor ≤ (K.osc.port o).bRow
  power : floor ≤ (K.osc.port o).bPower
  center : full c.frame (0,t) (VCut.X o) (-1) ⊆ K.stock

def bolt (t : ℝ) (k : ℕ) (f : Assembly.Price) : Assembly.Price :=
  vert t (-2) + (k : ℝ) • f

def Shot (c : LocalScene p N) (K : Kit c.s p N L) (a : Apt N)
    (t : ℝ) (k m : ℕ) (f : Assembly.Price) (x : Signal p L) : Prop :=
  Offer.step c.frame (a.site (bolt t k f).1) x (bolt t k f).2 (fine m) ∈ K.stock

namespace Design

variable {cut : I → Cell Plane} (g : Design cut)

def sweep (t span : ℝ) (u : Bool) : VCut :=
  ⟨t,span,-1,if u then g.far else -g.far⟩

structure Line where
  edge : Bool → Var
  peg : Bool → g.J → Var

namespace Line

variable {g} (l : Line g)
def patch (u : Bool) (j : g.J) : Signal p L := VCut.X (l.peg u j)

def middle (y : Signal p L) : Signal p L :=
  VCut.X (l.edge true) + y + VCut.X (l.edge false)

def back (y : Signal p L) : Signal p L :=
  l.middle y - ∑ u, ∑ j, l.patch u j

lemma split (t r) (y : Signal p L) :
    l.middle y = (g.sweep t r true).right (l.edge true) y -
      (g.sweep t r false).right (l.edge false) y := by
  simp [middle,sweep,VCut.right,g.positive,g.positive.not_gt]

structure Hung (c : LocalScene p N) (K : Kit c.s p N L) (a : Apt N)
    (t : ℝ) (k m n : ℕ) (i : I) (y : Signal p L) : Prop where
  cuts (u) : (g.sweep t n u).Installed K (l.edge u) y
  wing (u j) : Peg c K t n (-1 - n * g.far) (l.peg u j)
  whisk : Shot c K a t k m g.whisk (l.back y)
  side (u j) : ∀ f ∈ (g.facets i u j).s, Shot c K a t k m f (l.patch u j)

end Line

end Design

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
