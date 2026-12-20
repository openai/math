module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Play
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Const
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Cuts
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open SF Cones

/-- Send y index to z index. -/
def mate (i : ℕ) : ℕ :=
  (Function.invFun Pos.b i).a

/-- Pair all positions. -/
def pairing {Λ : Type*} (p : Finset Pos) : Pairing Λ :=
  .same (yAxes p) mate

variable {T : Tower} {h : Color} {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P]

/-- The position and marker hypotheses for a series of tests. -/
structure Session (v : VMark T h W P) (p : Finset Pos) (K : ℝ) : Prop where
  strong : v.Strong (yAxes p) 1 K
  nonneg : 0 ≤ K
  color {x} : x ∈ p → x.src = h
  good : ∀ c : Color, ∀ q ∈ P, (c.curve T.E).Good q

namespace Chamber
variable (k : Chamber)

/-- Constraint on a single position, indexed by its y index. -/
def test (i : ℕ) : Cones.Test :=
  .const {i} k.e k.B.nuHi

/-- Event of requiring all indicated constraints. -/
def event (q : Finset Pos) : Event :=
  (yAxes q).toList.foldr (fun i => PosExpr.inf (Event.cone (k.test i))) .top

/-- Expansion matrix. -/
def frame (p : Finset Pos) : QMat ℕ ℕ :=
  (band p k.ry k.rz).mat

/-- Change from normalized to physical widths. -/
def expand (p : Finset Pos) (A : HMat ℕ) : HMat ℕ :=
  A.pull (k.frame p)

/-- Normalizing unit of rank in the joint slot pen. -/
def unit (p : Finset Pos) : ℝ :=
  k.B.mass * (k.s : ℝ) ^ p.card * (k.c : ℝ) ^ p.card

variable [T.CoreBridge] (v : VMark T h W P) (p : Finset Pos)

/-- Reading for event on q ⊆ p. -/
def measure (q : Finset Pos) (A : HMat ℕ) : ℝ :=
  ((v.eventQ (zAxes p) k.B 1 (pairing p) (k.event q)).obj (k.expand p A)).rk / k.unit p

/-- Full and active readings for the play. -/
def readings : Readings p where
  whole := k.measure v p p
  pair σ := k.measure v p σ.pair

end Chamber
end OAI.NumberTheory.BSD.RADCOM.Paired
