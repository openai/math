module
public import OAI.NumberTheory.BSD.C10.Pair.Seed
public import OAI.NumberTheory.BSD.C10.DSL.Rank
public import OAI.NumberTheory.BSD.MRP.ApproxDefs

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.PairSeed

variable {e : Engine} (d : PairSeed e)

/-- Pointwise mass before integration. -/
def massAt {I : Idx} {E : e.External} (t : Formula e (d.base.cfg.pow I) E)
    (Z : QHerm I) (θ : I → Θ) : ℝ :=
  (d.root.pow I).p.rank ((d.root.pow I).varX Z θ) (d.top t) -
    (d.root.pow I).p.rank ((d.root.pow I).varX Z θ) (d.bot t)

structure Core : Prop where
  vol_S : d.S.lim.vol = 1
  shift (I : Idx) (Z : QHerm I) (θ φ : I → Θ) :
    (d.root.pow I).varX (Z + QHerm.diagonal (fun i => (φ i : ℝ) - θ i)) θ =
      (d.root.pow I).varX Z φ
  edge_approx :
    MRP.Approximable (fun _ : Unit => d.S.lim) (fun _ : Unit => d.S.lim)
      (fun _ _ => d.edge.lim)
  massAt_pos (θ : Bool → Θ) : 0 < d.massAt d.pair 0 θ

end OAI.NumberTheory.BSD.C10.PairSeed
