module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Local
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj.Pace

/-!
# One vertical end: V-distance forecast

The interface to FFV at fixed duration, distilled to active, fixed-cut
distances. Any Pace path.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Diagonal WireSys RX
variable {F : Type} [Field F] [NumberField F] {cfg : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

open Filter _root_.Topology

namespace Agora
variable (W : Agora cfg) (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)
variable {A : Stock W.bg.N.op W.store}

variable {J : Type} [Finite J]
variable {AH : Stock W.bg.N.op W.store}
variable (S : Finset Nat.Primes) (hs : d.p ∉ S)
variable (g : Console W.M ((W.T.levelLock S).prod (Option J)).op A)
variable {B : Cloud} {Fcast : TFun W.bg.N.op B.N}
variable (w : Weather A AH B Fcast) (x y : J)
variable [(W.T.levelLock S).CanFold]

def Forecast : Prop :=
  ∀ {I : Type} {U : UFrame I} {ls} {Q} {z : I → Cyc.Pt d.p}
    (pos : ∀ i : I, 0 < Q i), VTraj.Pace U x ls Q z →
    ∀ {u} (hu : 0 < u) {X} (a b : A.sys.pred X),
      Tendsto (fun i =>
        let read := W.answerV d h S hs g y (ls i) (z i) ⟨_,mul_pos (pos i) hu⟩
        dist (read a) (read b)) U.f (𝓝 (dist (w.cut u a) (w.cut u b) / u))

end Agora
end OAI.NumberTheory.Langlands.ArithmeticShtukas
