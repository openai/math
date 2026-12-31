module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Arrow
public import OAI.NumberTheory.Langlands.BlochKato.Section.External
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor
public import OAI.NumberTheory.Langlands.BlochKato.Surface.AxisMaps
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Observing concrete square families

Paper 9 S1–3. Boundary with the descent arguments that reason on literal
packet cuts. There is no fixed palette of external wires in the interface:
eval at any pair of packet wires *apart from* the family. Symmetry moves
both wires and external parameters simultaneously.

Uses **slot** convention on cuts (vanishing clauses); larger raw family
thus means smaller evaluation. Only observes the integral part.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space}
variable {ι : Type} {B : Surface G}

/-- Square viewer. -/
structure Viewer (A : Slots G ι S) (F : Fam B.D) [Scene F] where
  ext : External F (S.pred Mat.one)ᵒᵈ
  /-- At packet wires apart from x, evaluation of its integral part. -/
  eval : Post G ι → F → Cut S
  has (P : Post G ι) (x) : (P.box A).Has (eval P x)
  eval_smul (g : Sym) (P x) : eval (g • P) (g • x) = g • eval P x
  eval_inf {P x y} (hx : Apart P x) (hy : Apart P y) :
    eval P (x ⊓ y) = eval P x ⊔ eval P y
  eval_sup {P x y} (hx : Apart P x) (hy : Apart P y)
      (ix : x ≤ F.scalar 0) (iy : y ≤ F.scalar 0) :
    eval P (x ⊔ y) = eval P x ⊓ eval P y
  eval_bot (P) : eval P ⊥ = (P.box A).hi
  eval_free (P) : eval P (F.scalar 0) = (P.box A).lo
  ell {P : Post G ι} {x y} (hx : Apart P x) (hy : Apart P y)
      (ix : x ≤ F.scalar 0) (iy : y ≤ F.scalar 0) :
    F.ell P.w x y = ENNReal.ofReal ((eval P y).gap (eval P x))
  eval_iInf {P} {J : Type} {x : J → F} (hx : Apart P x) :
    eval P (⨅ j, x j) = (P.box A).lo ⊔ Cut.span fun j => eval P (x j)
  eval_ext {P} {u : S.pred Mat.one} (hu : Apart P u) :
    eval P (ext.inc (OrderDual.toDual u)) =
      (P.box A).hi.tensor (Cut.place (.single 0) u) ⊔ (P.box A).lo
  eval_rel (P) {f : Age G} (hf : 0 ≤ f) :
    eval P (F.scalar (B.rel f)) = P.triAge A f
  /-- A family implementing a slot constraint. -/
  slot : Bool → MP G ι → F
  slot_le (i X) : slot i X ≤ F.scalar 0
  smul_slot (g : Sym) (i X) : g • slot i X = slot i X
  eval_slot (P i X) : eval P (slot i X) = P.slot A i X
  promote {P x} (hx : Apart P x) (X) :
    eval P x ≤ eval (P.cut X) x
  twin {P Q x a} (hx : Apart (P,Q,a) x) (ha : Twin A P Q a) (hw : P.w = Q.w) :
    a.image (eval P x) = eval Q x
  /-- Realization of a principal shift via any cutter away from family support. -/
  eval_cut {P Q : Post G ι} {x} {a : Cut S} (hx : Apart (P,Q,a) x) (ix : x ≤ F.scalar 0)
      {d : B.D.pr} (hd : 0 ≤ d) (hw : Q.w = P.w - B.D.deg d) (hq : Q.Pos)
      (ha : Epic A P Q a) (hk : a.ker = eval P (F.scalar d)) :
    eval P (F.cut d x) = a.rev.image (eval Q x)

variable {A : Slots G ι S} {F : Fam B.D} [Scene F]

namespace Viewer

attribute [simp] eval_bot eval_free smul_slot eval_smul eval_slot

/-- Fits a given choice of axis constraints represented by unary divisors. -/
def Fits (V : Viewer A F) (wire : B.Axis → A.Divisor) : Prop :=
  ∀ (P) (i) {u}, 0 ≤ u → V.eval P (F.scalar (B.axis i u)) = P.cyl A i (wire u (P.get i))

end Viewer

end OAI.NumberTheory.Langlands.BlochKato.Square
