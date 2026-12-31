module

public import OAI.NumberTheory.Langlands.Low.Gear
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
public import OAI.NumberTheory.Langlands.Wires.RunPort
public import OAI.NumberTheory.Langlands.ThroughOp
public import OAI.NumberTheory.Langlands.ScaleCloud
public import OAI.NumberTheory.Langlands.AbelOp

/-!
# A low lantern for the vertical specialization

The moving cuts at raw low points have passive witnesses.
These are in AJ orientation. We dualize in taking the specialization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
  (M : PackOn B K)
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  [Wires.ExtensionKit.{0,0}]

/-- The data needed from a raw low actor. -/
structure Lantern (V : TFun K (FB C)) where
  raw : Cloud
  [central : raw.Central]
  F : TFun K raw.N
  hop : S.Hom raw.S
  amp {d} (hd : 0 < d) :
    (Low.port V hd).sys.Amplifier M ((raw.R.port hd).pull F).sys
  dances {d} (hd : 0 < d) :
    (amp hd).Dances hop (fun X => (raw.R.controller d).storage (F X))
  down_push {c d X} (hc : 0 < c) (h : c ≤ d) (i)
      (p : Sb (win d (V (M.bat i ⊗ₒ X)))) :
    (amp hc).close i ((down _ h).push p) =
      (raw.W.down h (F X)).push ((amp (hc.trans_le h)).close i p)

namespace Lantern

attribute [instance] central

variable {M} {V : TFun K (FB C)} (l : Lantern M V)

def bare {d} (hd : 0 < d) {X} (p : Sb (win d (V X))) : Sb (l.raw.W.eval d (l.F X)) :=
  (l.amp hd).base p

end Lantern

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
