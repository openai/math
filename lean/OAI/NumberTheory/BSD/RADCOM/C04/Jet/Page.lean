module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Rack
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Event
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Rows
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Fields
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Gal
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Base

/-!
# Jet events costed and measured on first tapes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Tape OAI.NumberTheory.HeckeWeil.AR First

/-- A rack (varying section coordinates) on an elliptic curve in a given component. -/
structure Page (T : First) (E : Curve) (ι : Type) [Fintype ι] [DecidableEq ι]
    extends rack : Rack T.M ι

/-- Vertical labels (allowed to vary with color). -/
abbrev Labels (T : First) (E : Curve) (ι : Type) :=
  T.Color → ι → E.Point KB

/-- Labels over the coefficient field. -/
def Named (T : First) {E : Curve} {ι : Type} (P : Labels T E ι) : Prop :=
  ∀ g i, P g i ∈ E.rational T.K

/-- Horizontal convention. -/
def horiz (T : First) {E : Curve} {ι : Type} (P : ι → E.Point KB) : Labels T E ι :=
  fun g i => E.gal ((NF.liftGal g)⁻¹) (P i)

/-- Colors extending a given color. -/
def colorsOver (T : First) {F : NF} [Normal ℚ F] (g : Gal(F/ℚ)) : Set T.Color :=
  {σ | (NF.liftGal σ).restrictNormal F = g}

namespace Page

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]

instance : Inhabited (Page T E ι) := ⟨⟨default⟩⟩

variable (p : Page T E ι)

/-- Arithmetic tape. -/
abbrev A (w : ℝ) := T.arith p.dim w

/-- Rank lattice. -/
abbrev L (w : ℝ) := T.L p.dim w

/-- Flags. -/
abbrev X (w : ℝ) := (p.A w).X

/-- Total rank multiplier (per width). -/
abbrev rho := T.factor p.dim

/-- Rank multiplier for a set of colors. -/
def scale (C : Set T.Color) : ℝ := p.dim.ratio * Nat.card C

structure Valid : Prop extends Shape.Valid p.shape

/-- Portrait rows (for vertical labels). -/
def rows (P : ι → E.Point KB) (U : Event ι) (u : ℝ) : Row p.dim :=
  fun k => (p.slot k).row (fun i => E.adapt _ (P i)) {y | (u, y) ∈ U}

variable (w : ℝ) (B : Box) (C : Set T.Color) (P : Labels T E ι)

/-- Packet for a set of colors. -/
def packet : p.L w :=
  ⨆ g ∈ C, T.slot p.dim w B g

/-- Cut for an event. -/
def event (U : Event ι) : p.L w :=
  ⨆ g ∈ C, T.paint w B g (p.rows (P g) U)

/-- Through the axis costs exclusively. -/
def pureCut (b : ι → ℝ) (t : ℝ) : p.L w :=
  p.event w B C P (pureTest b t)

/-- Through age plus axis costs. -/
def level (b : ι → ℝ) (t : ℝ) : p.L w :=
  p.event w B C P (levelTest b t)

/-- Unary prefix on one axis, with unary labels. -/
def front (i : ι) (Q : T.Color → E.Point KB) (d : ℝ) : p.L w :=
  p.event w B C (fun g _ => Q g) (axisTest i d)

/-- Simplex score: positive part of box thickness minus age and axis costs. -/
def simplex (b : ι → ℝ) : p.X w :=
  let raw := assemble (p.X w) fun t =>
    if t ≤ 0 then ⊤ else p.level w B C P b (B.h - t)
  anchor 0 ⊔ (raw ⊓ anchor B.h)

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
