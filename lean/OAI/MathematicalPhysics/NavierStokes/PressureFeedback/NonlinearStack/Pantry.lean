module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Stock
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition

/-!
# World ledgers and Apron stock
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set SymbolAlgebra DifferentialLayer

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

open MovingDomain

section
/-- One stock construction for both long solves with all rates (including
sharp temporal arcs and possible spatial-width jump) and depth-local solves.
Log weights `r` and `q=r+q0` can vary retardedly. They can also both be zero. -/
structure Pantry (w : World I) where
  ledger : MovingDomain.Ledger (AsymptoticVector3 × (I → 𝓡))
  stop : 𝓡
  stars : Set (Sky (AsymptoticVector3 × (I → 𝓡)))
  tame : w.Sym → Prop
  r : 𝓡 → ℝ
  q0 : ℝ

variable {w : World I}

namespace Pantry

variable (l : Pantry w)

def q (t : 𝓡) := l.r t + l.q0

def weight (a b : ℤ) (t : 𝓡) : ℝ := a * l.r t + b * l.q t

def price (a b : ℤ) (p : ℝ) (t : 𝓡) : ℝ := Real.exp (p - l.weight a b t)

/-- Admissible syntax. -/
structure Ready (f : w.Sym) : Prop where
  tame : l.tame f
  lit : ∀ s ∈ l.stars, Lit s (fun p => f (w.here p))
  filed : MovingDomain.HasLineExtensionBound l.ledger (fun p => f (w.here p))

/-- Stock ball specification (independent of cell). -/
structure Ball (a b : ℤ) (f : w.Sym) (p : ℝ) : Prop extends l.Ready f where
  day : ∀ t ∈ w.U, MovingDomain.LineExtensionBound (l.ledger.day t)
    (fun x => f (w.here x)) (l.price a b p t)

/-- Optional extra constraint e.g. some distinguished probe angle
has only tame modes. Nothing here needs to distinguish that angle. -/
structure TameLaw (tame : w.Sym → Prop) : Prop where
  closed : IsClosed {f | tame f}
  const (c) : tame (A.const c)
  add {f g} : tame f → tame g → tame (f + g)
  mul {f g} : tame f → tame g → tame (f * g)
  shift (a) {f} : tame f → tame (w.shift a f)
  avg (k) {f} : tame f → tame (A.avg k f)
  anti (k) {f} : tame f → tame (w.anti k f)
  prim {f} : tame f → tame (A.prim f)
  dx (j) {f} : tame f → tame (w.dxLabel j f)
  da (k) {f} : tame f → tame (w.daAngle k f)

structure OK : Prop where
  world : w.OK
  epoch : Epoch l.ledger w.start l.stop l.stars
  dom : l.ledger.dom = w.S
  span : ∀ t ∈ w.U, Real.exp (-w.bt) ≤ l.ledger.clock.span t
  cap : ∀ t ∈ w.U, ∀ z, ‖w.cap z‖ ≤ 1 → ‖l.ledger.cap t z‖ ≤ 1
  tame : TameLaw l.tame
  q0 : 0 ≤ l.q0
  nonneg : ∀ t ∈ w.U, 0 ≤ l.r t
  retarded : ∀ t ∈ w.U, ∀ s ∈ uIcc w.start t, l.r t ≤ l.r s

/-- Canonical gauges. Arbitrary if the hypotheses fail. -/
@[irreducible] def stock : LayerSplice.Stock w.Sym where
  test a b :=
    have : Nonempty (Gauge w.Sym) := ⟨Gauge.norm _⟩
    Classical.epsilon (fun g => g.B = l.Ball a b)

/-- Basic connection from Ledger-based pricing to Apron solver prerequisites.
More helpers downstream. -/
structure Kit : Prop where
  stockOK : (Stock.OK l.stock)
  test {a b f p} : (l.stock.test a b).B f p ↔ l.Ball a b f p
  cell {J} {s : Score w J} {i p gap} :
    s.OK → s.Cost i p gap → (∀ k j, l.Ready (s.phase.grad k j)) →
      CellLaw l.stock (s.cell i) p gap
  shift (a b c) : (l.stock.test a b).Cost (l.stock.test a b) (w.shift c) 0
  avg (a b k) : (l.stock.test a b).Cost (l.stock.test a b) (A.avg k) 0
  anti (a b k) : (l.stock.test a b).Cost (l.stock.test a b) (w.anti k) 0
  dx (a b i) {p} : ‖w.dx i‖ ≤ Real.exp p →
    (l.stock.test a b).Cost (l.stock.test a b) (w.dxLabel i) p
  da (a b k) {p} : ‖w.da k‖ ≤ Real.exp p →
    (l.stock.test a b).Cost (l.stock.test a b) (w.daAngle k) p
  prim (a b) : 0 ≤ a + b → (l.stock.test a b).Cost (l.stock.test a b) A.prim 0
  static {f p} : l.Ready f → A.start f = f → ‖f‖ ≤ Real.exp p →
    (l.stock.test 0 0).B f p
  nice {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] [IsUltrametricDist E]
    {f : Pt I → E} : MovingDomain.HasLineExtensionBound l.ledger f → w.Loops f → w.Nice f
  finite {f} (a b) : l.Ready f ↔ ∃ p, (l.stock.test a b).B f p

end Pantry

end

/-! ## Playing a banner with stock -/

variable {J : ℕ} {w : World I}

namespace Banner

variable (b : Banner I J)

/-- Banner works for the pantry ledger (including widest cap). -/
structure Heading (l : Pantry w) : Prop extends fits : b.Fits w where
  pantry : l.OK
  cap : ∀ t ∈ w.U, ∀ z, ‖l.ledger.cap t z‖ ≤ 1 → ‖b.cap z‖ ≤ 1

/-- Reverse slice condition. Typically at stop, for extracting static data
with launch resolution from a solved path. -/
def Wide (l : Pantry w) (t : 𝓡) : Prop :=
  ∀ z, ‖b.cap z‖ ≤ 1 → ‖l.ledger.cap t z‖ ≤ 1

end Banner

/-- Solver kit and interface with static launch data. -/
class PantryAPI : Prop where
  kit [Scale] {I : Type} [Fintype I] [DecidableEq I]
    {w : World I} {l : Pantry w} : l.OK → l.Kit
  ready [Scale] {I : Type} [Fintype I] [DecidableEq I] {J}
      {w : World I} {l : Pantry w} {b : Banner I J} (h : b.Heading l)
      {f} (hf : b.Nice f) :
    l.tame (w.printZ f) → l.Ready (w.printZ f)
  slice [Scale] {I : Type} [Fintype I] [DecidableEq I] {J}
      {w : World I} {l : Pantry w} {b : Banner I J} (h : b.Heading l)
      {t} (ht : t ∈ w.U) (hwide : b.Wide l t)
      {g : w.Sym} (hg : MovingDomain.HasLineExtensionBound l.ledger (fun p => g (w.here p))) :
    b.Nice (fun z => g (w.here (t, z)))

alias Pantry.OK.kit := PantryAPI.kit
alias Banner.Heading.ready := PantryAPI.ready
alias Banner.Heading.slice := PantryAPI.slice

variable {l : Pantry w}

/-- Weighted stock pricing on the static subring follows by comparing each
day with a different unweighted ball. -/
theorem Pantry.Kit.test_static (h : l.Kit) {g} {a c P}
    (hg : l.Ready g) (st : A.Static g) (hp : ∀ t ∈ w.U, ‖g‖ ≤ l.price a c P t) :
    (l.stock.test a c).B g P := by
  refine h.test.mpr ⟨hg, fun t ht => ?_⟩
  simpa [price, weight] using
    (h.test.mp (h.static hg st (hp t ht))).day t ht

namespace Banner.Heading

variable [PantryAPI] {b : Banner I J} (h : b.Heading l)
include h

theorem grad_ready (d k j) (ht : l.tame ((b.score w d).phase.grad k j)) :
    l.Ready ((b.score w d).phase.grad k j) :=
  h.ready (h.ok.grad_nice k j) ht

theorem test {f} (hf : b.Nice f) (ht : l.tame (w.printZ f)) {a c P}
    (hp : ∀ t ∈ w.U, ∀ z ∈ b.S, ‖f z‖ ≤ l.price a c P t) :
    (l.stock.test a c).B (w.printZ f) P :=
  h.pantry.kit.test_static (h.ready hf ht) (h.fits.static hf)
    (fun t ht => (h.fits.norm_printZ hf).mpr (hp t ht))

end Banner.Heading

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
