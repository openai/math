module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.SurfaceLines
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile

/-!
# Diagonal addresses and depth

`L` is a family of lines indexed by profiles on `TimeGroup G`.
Take the place over a positive-size cell `U` in this time group.
At an evaluation `e`, how deep does the line for a profile `p` go?

`L.depth e p` is defined using loss of the quotient by this line.
For any fixed `p` it is ae the value at the address; also, if `p` is
continuous (even just at the address), no exceptional set needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open _root_.MeasureTheory TimeGroup ArithmeticIntersections Arith

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  {R : Arith} (L : Lines G R)
  {U : Profile.Cell G} {hU : 0 < U.size}

namespace Lines

def sheet (p : Profile G) : R.C :=
  (R.unit.shadow (L.negative p)).quot

def depth (e : (L.box U hU).Eval) (p : Profile G) : ℝ :=
  (e.loss (L.sheet p)).toReal

def addr (e : (L.box U hU).Eval) : TimeGroup G :=
  Classical.epsilon fun z =>
    ∀ p : Profile G, ContinuousAt p.toFun z → L.depth e p = p z

structure Address (U : Profile.Cell G) (hU : 0 < U.size) : Prop where
  continuous : Continuous (L.addr (hU := hU))
  mem (e) : L.addr (hU := hU) e ∈ closure (U : Set _)
  exists_eq {z} : z ∈ interior (U : Set _) → ∃ e, L.addr (hU := hU) e = z
  map : (ENNReal.ofReal U.size • (L.box U hU).law).map L.addr = (kappa G).restrict U
  trace (e : (L.box U hU).Eval) (p t) :
    e.trace (L.sheet p) t = min (max t 0) (L.depth e p)
  depth_continuous (p) : Continuous (fun e => L.depth (hU := hU) e p)
  depth_ae (p : Profile G) : ∀ᵐ e ∂(L.box U hU).law, L.depth e p = p (L.addr e)
  depth_eq (e : (L.box U hU).Eval) {p : Profile G} :
    ContinuousAt p.toFun (L.addr e) → L.depth e p = p (L.addr e)

end Lines

class HaveAddress : Prop where
  address {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {R : Arith} (L : Lines G R)
    (U) (hU) : L.Address U hU

namespace Lines
export HaveAddress (address)
end Lines

end OAI.NumberTheory.Langlands.FundamentalCurve
