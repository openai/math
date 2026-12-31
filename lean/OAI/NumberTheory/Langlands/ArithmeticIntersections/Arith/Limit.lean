module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.EquivDefs
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Arithmetic ultralimit data

Paper 1, amb:limits.

* `ALim U R s`, where `s : Map T L`, exhibits an unrestricted limit L,
  and T as possibly trimmed limit. For just unrestricted, use `s = Map.id L`.
  For trimmed, require additionally that T be trimmed.
* `Passage U R S` is a (possibly trimmed) limit followed by strong extension to S.

This file only defines the structures, not assuming their existence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

/-- Low-import formulation of coherence (metric hypotheses). -/
structure Reg (R : Arith) : Prop where
  complete : (len R.G).Complete
  bound (A : R.Bundle) : ∃ c : ℝ, ∀ X, A.d X ≤ c
  usc (A : R.Bundle) (X : A.Cut) (c : ℝ) : A.d X < c →
    ∃ δ > 0, ∀ Y, (len R.G).sbDist X Y < δ → A.d Y < c

variable {I : Type} {U : UFrame I} {R : I → Arith} {T L : Arith} {s : Map T L}

/-- Underlying functors of `ALim`. -/
structure ALimData (U : UFrame I) (R : I → Arith) (s : Map T L) where
  closed : UIClosed U R
  g : TFun (GSeq U R) L.G
  b : TFun (UISeq closed) T.B
  fiber : TI ((b.seq T.genT).seq s.gT) (closed.genT.seq g)

namespace ALimData

variable (l : ALimData U R s)

/-- Generic ultralimit (on cuts). -/
def gCut (P : GSeq U R) (X : ∀ i, Sb (P.1 i)) : Sb (l.g P) :=
  l.g.toAF.sub (U.seqCut P X)

variable {A : ∀ i, (R i).Bundle}

/-- Limit bundle (on a raw family). -/
@[instance_reducible]
def bundle (u : UI U A) : T.Bundle :=
  l.b (UISeq.of _ u)

/-- Fiber comparison (on a raw family). -/
def iso (u : UI U A) : IsoA (s.g (l.bundle u).gen) (l.g u.gen) :=
  l.fiber.app (UISeq.of _ u)

/-- Limit cut over unrestricted image. -/
def wideCut (u : UI U A) (X : ∀ i, (A i).Cut) :
    (s.bundle (l.bundle u)).Cut :=
  (l.iso u).hom.pull (l.gCut u.gen X)

/-- Degree relaxation inequality on a family of cuts. -/
def Upper (u : UI U A) (X : ∀ i, (A i).Cut) : Prop :=
  ∀ r : EReal, Tendsto (fun i => (A i).d (X i)) U.f (𝓝 r) →
    r ≤ (s.bundle (l.bundle u)).d (l.wideCut u X)

/-- Degree recovery on an unrestricted limit cut. -/
def Lower (u : UI U A) (Y : (s.bundle (l.bundle u)).Cut) : Prop :=
  ∃ X, l.wideCut u X = Y ∧ Tendsto (fun i => (A i).d (X i)) U.f
    (𝓝 ((s.bundle (l.bundle u)).d Y))

end ALimData

/-- An arithmetic ultralimit, with potentially trimmed companion.

The first axioms characterize the unrestricted **generic** ultralimit:
the exact functor becomes an equivalence after the Serre quotient by
families of vanishing rank (fullness via lifting of graphs).
We also require `s` to induce an equivalence on the coherent category.

The final axioms describe degree (limit for totals, relaxation for cuts)
and require that every bundle arises. -/
structure ALim (U : UFrame I) (R : I → Arith) (s : Map T L) extends ALimData U R s where
  reg_src : ∀ i, (R i).Reg
  reg : T.Reg
  reg_wide : L.Reg
  exact : g.toAF.Exact
  rank (P : GSeq U R) :
    Tendsto (fun i => (R i).rank (P.1 i)) U.f (𝓝 (L.rank (g P)))
  eso : g.toAF.EssSurj
  cuts (P : GSeq U R) : Function.Surjective (toALimData.gCut P)
  strong : s.Strong
  same : s.c.IsEquiv
  deg {A : ∀ i, (R i).Bundle} (u : UI U A) :
    Tendsto (fun i => (A i).deg) U.f (𝓝 (toALimData.bundle u).deg)
  upper {A : ∀ i, (R i).Bundle} (u : UI U A) (X) : toALimData.Upper u X
  lower {A : ∀ i, (R i).Bundle} (u : UI U A) (Y) : toALimData.Lower u Y
  cover : b.toAF.EssSurj

/-- Limit plus strong extension. For forward transport. -/
structure Passage (U : UFrame I) (R : I → Arith) (S : Arith) where
  T : Arith
  L : Arith
  s : Map T L
  core : ALim U R s
  outMap : Map T S
  strong : outMap.Strong
  reg : S.Reg

variable {S : Arith}

/-- Compose a limit with a strong extension. -/
@[instance_reducible]
def ALim.passAlong (l : ALim U R s) (m : Map T S) (str : m.Strong)
    (reg : S.Reg) : Passage U R S :=
  ⟨_, _, _, l, m, str, reg⟩

/-- A limit as a passage. -/
@[instance_reducible]
def ALim.pass (l : ALim U R s) : Passage U R T :=
  l.passAlong (Map.id T) (Map.id_strong _) l.reg

namespace Passage

variable (p : Passage U R S)

include p

theorem reg_src (i : I) : (R i).Reg := p.core.reg_src i

theorem closed : UIClosed U R := p.core.closed

@[instance_reducible]
def bundleT : TFun (UISeq p.closed) S.B :=
  p.core.b.seq p.outMap.bundleT

@[instance_reducible]
def lim {A : ∀ i, (R i).Bundle} (u : UI U A) : S.Bundle :=
  p.outMap.bundle (p.core.bundle u)

end Passage

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
