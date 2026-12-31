module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ruler
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture

/-!
# Cups of apertures at an era

Cup syntax is deliberately layout-independent. Validation, not syntax,
can depend on a layout; this lets us assert that the exact same cup
validates at each of several layouts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications Emission PIT Supply Probe _root_.CategoryTheory

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {T : Theme I}
  (p : Port x T) (m : T.Records) (F : Face) (L : Layout S)

@[instance_reducible]
def Port.dock (c : Seal.Mode) : Dock (p.bow m) F L :=
  ⟨⟨((p.years L).scene U F m).house, ((p.years L).scene U F m).eval⟩, c⟩

abbrev Port.cupStamp : Stamp (p.bow m).M :=
  (p.years ⟨⊥,⊥,⊥,⊥⟩).scenery.stamp m F

variable {σ : Type}

/-- For a fixed stencil and degree. -/
structure Cup (s : Lab.Stencil σ F) (d : σ → ℕ) where
  ruler : Ruler (p.bow m).M Idle (Line ℚ d)

namespace Cup

variable {p m F} {s : Lab.Stencil σ F} {d : σ → ℕ} (a : Cup p m F s d)

@[instance_reducible]
def aperture : Aperture (p.bow m) F d :=
  ⟨s, (p.cupStamp m F).batch, a.ruler.reel⟩

variable [Fintype σ]

/-- Correct aperture relative to layout; not asserting stencil coverage. -/
structure Good (a : Cup p m F s d) (L : Layout S) : Prop where
  calibrated : a.ruler.Calibrated ((p.bow m).edict F L) s
  passive : a.aperture.Passive
  -- width at every line widget (not only standard bundles)
  width (t : Line ℚ d) : (a.ruler.tag t).width = a.aperture.label t

variable {a L}

abbrev Good.tick (h : a.Good L) (t : Line ℚ d) :=
  h.calibrated.pencil.f.obj t
