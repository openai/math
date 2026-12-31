module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.FFV
public import OAI.NumberTheory.Langlands.UFrame.Branch

/-!
# FFV at an endpoint branching through the angles

Readout strengthened with:

* probes with cuts varying in the angle;
* competence on fixed cuts.

The lights use indices in the trajectory itself, not rewiring it
as an explicit Sigma product.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter
open FundamentalCurve

variable {S : Store.{0}}
variable {I : Type} {U : UFrame I}

section
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Base} [B.R.NeutralTensor]
  {σ : SpoolData B.R.N.op} {T : Tower B} [T.ProductLaws] [Evaluators T.K]
  {L : T.Lock} {Book : ChartBook S} {M : PackOn Book B.R.N}
  {J : Type} [Finite J]

namespace Sampling

/-- Change just the ultrafilter. -/
abbrev retime (z : Sampling L M J U) (V : UFrame I) : Sampling L M J V where
  song := z.song
  a := z.a
  Λ := z.Λ
  lag := z.lag
  k := z.k
  solo := z.solo
  index := z.index
  Q := z.Q
  pos := z.pos
  z := z.z
  lamp := z.lamp

variable {G : Stock B.R.N.op S} {s : Stage σ S}

/-- Light delivered by a branch through the angles. -/
abbrev gleam (z : Sampling L M J U)
    (g : Console M.op (L.prod (Option J)).op G)
    (wt : UnitWeight σ) (ζ : I → s.I) (h : Tendsto ζ U.f s.U.f) : Light s G U where
  here := ζ
  tends := h
  ray := z.ray g wt

end Sampling

end

section

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K}
  [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  {s : Stage σ S} {G H : Stock K S}

/-- Readout with variable-angle expansion law. -/
structure Sky.FlashRead (g : Sky s G H) (b : Light s G U) (e : b.Emb) : Prop
    extends g.Read b e where
  back (d : ℝ) {X} (a : Sb (s.D.W.eval d X))
      (p : ∀ θ, Sb (G.F (s.atAngle θ X))) :
    g.exp.ex.sub a = s.U.bsub (fun _ => s.D) d (s.spread X)
        (fun θ => g.w.cut d (p θ)) →
    e.emb.sub a = U.bsub b.air d (b.send X)
        (fun i => (b.ray i).live d (p (b.here i)))

/-- Ray-reading regularity, including projection on just one side. -/
structure Sky.Copper (g : Sky s G H) (U : UFrame I) (r : I → Ray σ G) : Prop where
  test (d : ℝ) {X Y : K} (f : Mor X Y) (p : Sb (G.F X)) (q : Sb (G.F Y)) :
    Tendsto
      (fun i => dist
        ((((r i).B.W.eval d).map ((r i).F.map f)).push ((r i).live d p))
        ((r i).live d q))
      U.f
      (𝓝 (dist
        (((s.D.W.eval d).map (s.root.map f)).push (g.w.cut d p))
        (g.w.cut d q)))

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
