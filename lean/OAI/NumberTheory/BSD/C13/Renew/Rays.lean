module

public import OAI.NumberTheory.BSD.C15.Mixed.Core
public import OAI.NumberTheory.BSD.C12.Test.Degree
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
public import OAI.NumberTheory.BSD.C12.Gram.Defs
public import OAI.NumberTheory.BSD.C13.Layout.Lamp
public import OAI.NumberTheory.BSD.C07.Profile.Law

/-!
# Bank assembly API

The unit rays are the horizontal elliptic families indexed by the standard quaternionic
directions, reproduced on all necessary axes. `Supports` collects the bank, orientations on
layout references, and the Gram moment computation for vertical families coupled to these
rays (assuming the prescribed unary and mixed *pair* scores).
-/

public section

open scoped Quaternion RealInnerProductSpace
open MeasureTheory

namespace OAI.NumberTheory.BSD.C13
open BSD.Mixed

variable {X : Case} {S : ArithSys}

structure Rays (P : Probes X.E S.A.N) (F : Seed X S) : Prop where
  line (i : Axis) (ce : i.color = .E) (de : i.div = true) :
    (F.atom i).IsLine S.k
  norm (i : Axis) (ce : i.color = .E) (de : i.div = true) :
    (F.atom i).pair i.row i.row = 1
  pair (i j : Axis) (ci : i.color = .E) (di : i.div = true)
      (cj : j.color = .E) (dj : j.div = true) (ne : i ≠ j) :
    P.pair (F.atom i) (F.atom j) = if (label X i).1 = (label X j).1
      then qb (label X i).2 * star (qb (label X j).2)
      else 0

structure Supports (P : Probes X.E S.A.N) (F : Seed X S) : Prop where
  bank : ∃ B : Bank X S, B.toSeed = F
  refs (d) (L : Layout X d) (i : Fin d) (q : Fin 4) :
    (P.dH (F.aux L.refs) 0).entry (L.extra q) (L.mu i) = qb q
  diag (d) (L : Layout X d) (i) (hi : i ∈ L.refs) :
    (P.dH (F.aux L.refs) 0).entry i i = 1
  moment {G : PhaseGroup} {d} (L : Layout X d) (D : Profile G)
      {V : BLex (widthChart X.E {lam X}) S.A}
      (lin : V.IsLinear S.k) (ex : V.Exact) (pos : 0 < V.base.rank)
      {r c : ℝ} (hm : r = c * D.mass)
      (hl : r * V.pair (lam X).row (lam X).row = c * D.comass)
      (hx : ∀ i ∈ L.refs, r * (V.box ({lam X} ∪ {i}) (F.atom i)).pair (lam X).row i.row =
        c * ∫ z, ⟪z.mark, qb (tag X i)⟫ ∂((LayerLaw.haar G).project D))
      {W : Width} (hw : W.In L.free) :
    r * (V.box L.free (F.aux L.refs)).score W =
      c * ∫ z, L.lamp.g z.mark W ∂((LayerLaw.haar G).project D)

class RaysAPI : Prop where
  supports {X : Case} {S : ArithSys} {P : Probes X.E S.A.N} {F : Seed X S}
    (hp : P.Good S.k.N) (h : Rays P F) : Supports P F

end OAI.NumberTheory.BSD.C13
