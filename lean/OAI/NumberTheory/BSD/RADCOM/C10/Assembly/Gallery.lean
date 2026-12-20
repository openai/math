module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.RunOK
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Lane
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Grown

/-!
# Gallery

Ambient realization data fixed at one site.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

structure Gallery {s : Kit} {G : Sheet} (Φ : s.N.Map G)
    [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP] where
  d : Site s
  S : Slots Φ
  E : SlotEval d.r Φ
  laws : d.Laws
  slots : S.Law
  natural : E.Natural S
  run : E.RunOK S
  split : S.SplitSlope

namespace Gallery

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)

variable {C D : Type} [Fintype C] [Fintype D]

abbrev Tpl (C : Type) [Fintype C] (y : Φ.Link) := g.d.r.Tpl C y.src
abbrev stage (a : D ↪ C) (y : Φ.Link) := g.d.r.stage a y.src
abbrev host (C : Type) [Fintype C] (y : Φ.Link) := g.S.host C y

/-- Evaluate a root template. -/
def eval (y : Φ.Link) : g.Tpl C y → G.Cut := g.E.eval C y

/-- The sublattice of evaluable cuts. -/
def Shows (C : Type) [Fintype C] (y : Φ.Link) (A : G.Cut) : Prop :=
  A ∈ Set.range (g.eval (C := C) y)

/-- Evaluate endpoints. -/
def ends (y : Φ.Link) (e : Ends (g.Tpl C y)) : Ends G.Cut := e.map (g.eval y)

/-- Single pair interval (on Bool slots). -/
def pair : Ends G.Cut := g.ends 1 g.d.pair.ends

/-- Joint interval. -/
def joint (R : Type) [Fintype R] [Nonempty R] : Ends G.Cut :=
  g.ends 1 (g.d.joint R).ends

variable {Λ R : Type} [Fintype Λ] [Fintype R] [Nonempty R]

/-- Interval painted from a blend, ready for analysis.
The weights are the lane masses and need not be normalized. -/
def Paint (a : D ↪ C) (y : Φ.Link)
    (p : Λ → R × Bool ≃ D) (w : Λ → ℝ) (e : Ends G.Cut) : Prop :=
  ∃ v : Λ → Ends (g.Tpl C y), g.d.Blend a p w v ∧ g.ends y (.mix v) = e

def slope (a : D ↪ C) (y : Φ.Link) (e : Ends G.Cut) (x : QCol D) : SLaw :=
  e.slope ((g.S.read a y).h x)

def pairSlope (x : QCol Bool) : SLaw :=
  g.slope (.refl _) 1 g.pair x

def jointSlope (x : QCol (R × Bool)) : SLaw :=
  g.slope (.refl _) 1 (g.joint R) x

end Gallery

open OAI.NumberTheory.HeckeWeil.AR in
def Ends.mass {G : Sheet} [G.Length] (e : Ends G.Cut) : ℝ :=
  len e.hi - len e.lo

end OAI.NumberTheory.BSD.RADCOM.C10
