module

public import Mathlib.Analysis.Real.Sqrt
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Test
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Link

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

/-- Site pair data in the final ambient category. -/
structure Backdrop (G : Sheet) where
  M : G.Ob
  K : G.Cut
  T : G.Cut

namespace Backdrop
variable {G : Sheet} (B : Backdrop G) [G.Tensor]

/-- Record test. -/
def test (J : Type) : MRP.Test G J where
  V := .of fun _ => B.M
  K := fun _ _ => B.K
  T := fun _ _ => B.T

/-- Site tensor. -/
def slots (J : Type) [Fintype J] : G.Ob := (B.test J).Z

theorem slots_def (J : Type) [Fintype J] :
    B.slots J = Finset.univ.ten (fun _ : J × Bool => B.M) := rfl

theorem pack (J : Type) :
    (B.test J).pack = ⟨fun _ => B.M, fun _ => B.M⟩ := by
  simp [test, MRP.Test.pack, Weave.pack]

variable [G.Rectangle] [G.Length]
open OAI.NumberTheory.HeckeWeil.AR

structure Good : Prop where
  rk : B.M.rk = 1
  lt : len B.K < len B.T
  valid (J : Type) : (B.test J).Valid
  approx (ε : ℝ) : 0 < ε → ∃ m, ∀ J : Type, (B.test J).Approx m ε

end Backdrop

variable {G N : Sheet} {Φ : N.Map G} {J R Λ : Type}

/-- A candidate arena. J slot indices; R active indices giving
probe axes R×Bool. Λ lanes (sectors). Slot permutation π for
each lane induces active permutation τ when that lane is kept.
Stack E external coefficient, y its transport, s slice. -/
structure Arena (Φ : N.Map G) (J R Λ : Type) [Finite Λ] where
  π : Λ → Equiv.Perm J
  record : MRP.Record J
  L : R ↪ J
  R' : R ↪ J
  τ : Λ → Equiv.Perm R
  E : N.Stack Λ
  y : Φ.Link
  s : G.Slice
  lane : G.Stack Λ

variable [G.Tensor] [G.Rectangle] [Φ.PP]

/-- Local cuts in the ambient. A payoff certificate will be provided
for all of these. Includes wing cylinders from **any** record. -/
inductive Backdrop.Local (B : Backdrop G) (J : Type) [Fintype J]
    (y : Φ.Link) : G.Cut → Prop
  | bot : Local B J y ⊥
  | full : Local B J y (B.slots J * y.tgt).full
  | hi (π r) : Local B J y ((B.test J).siteHi π r * y.tgt.full)
  | lo (π r) : Local B J y ((B.test J).siteLo π r * y.tgt.full)
  | external (U) : Local B J y ((B.slots J).full * y.cut U)
  | inf {U V} : Local B J y U → Local B J y V → Local B J y (U ⊓ V)
  | sup {U V} : Local B J y U → Local B J y V → Local B J y (U ⊔ V)

namespace Arena

variable [Fintype Λ] [Fintype J] (A : Arena Φ J R Λ) (B : Backdrop G)

/-- Local cuts in the arena. -/
def Local (U : G.Cut) : Prop :=
  U ≤ A.lane.total.full ∧ B.Local J A.y (A.s.pull U)

/-- A sub-sector from an external coefficient cut. -/
def sub (l : Λ) (U : N.Cut) : G.Cut :=
  A.s.push ((B.slots J).full * A.y.cut ((A.E.inc l).map U))

structure Valid [G.Length] : Prop where
  active (l) (h : A.record.Fits (A.π l)) (i : R) :
    A.π l (A.L i) = A.R' (A.τ l i)
  success (l) (h : A.record.Fits (A.π l)) (i : R) : A.record.l (A.L i) = 1
  src : A.y.src = A.E.total
  slice : A.s.Valid
  host : A.s.host = B.slots J * A.y.tgt
  obj : A.s.obj = A.lane.total
  rk : A.lane.total.rk = 1
  hi : A.s.hi = Finset.univ.sup fun l =>
    (B.test J).siteHi (A.π l) A.record * A.y.cut (A.E.inc l).im
  lo : A.s.lo = Finset.univ.sup fun l =>
    (B.test J).siteLo (A.π l) A.record * A.y.cut (A.E.inc l).im
  lane (l) : A.s.Over A.s
    ((B.slots J).id * A.y.arr A.y (A.E.inc l ⊚ A.E.pr l))
    (A.lane.inc l ⊚ A.lane.pr l)

variable [G.Length] [Fintype R]
open OAI.NumberTheory.HeckeWeil.AR

/-- Payoff valuation with square-root modulus. -/
structure Payoff (C : ℝ) (f : G.Cut → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f A.lane.total.full = 0
  valuation {U V} : A.Local B U → A.Local B V →
    f (U ⊓ V) + f (U ⊔ V) = f U + f V
  sub (l : Λ) (U) : U ≤ (A.E.part l).full → f (A.sub B l U) = 0
  bound {U V} : A.Local B U → A.Local B V → U ≤ V →
    |f V - f U| ≤ C * Real.sqrt (Fintype.card R) * Real.sqrt (len V - len U)

end Arena
end OAI.NumberTheory.BSD.RADCOM.C10
