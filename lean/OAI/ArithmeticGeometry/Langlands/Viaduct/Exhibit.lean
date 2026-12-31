module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Camera
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Core
public import OAI.NumberTheory.Langlands.LevelScalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System
public import OAI.NumberTheory.Langlands.TimeGroup.Back

/-!
# Joint high/low exhibit for the comparison theorem

An abstract exhibit includes the mean identity crucially holding at
longer apertures also. The bridge applies to any exhibit. Further,
we can certify the interpretation on an authentic exhibit
(recording the actual joint law of all mixed PP readings,
motion and extras).
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Filter _root_.MeasureTheory FundamentalCurve
open scoped _root_.Topology

variable {B : Base} [B.R.NeutralTensor]

structure Exhibit (T : Tower B) (c : Camera) where
  N : Negative B c.U
  Ω : Type
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [t2 : T2Space Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  law : Measure Ω
  [regular : law.Regular]
  [prob : IsProbabilityMeasure law]
  [pos : law.IsOpenPosMeasure]
  J : Joint B.R.wires N.L Ω
  g : Ω → T.K
  continuous : Continuous g
  sub_le : B.D.sub ≤ T.D.sub
  low : T.D.sub.sys.Emb N.L
  early {X} (x : T.D.sub.sys.pred X) :
    N.Rep (low x) (fun n => T.D.sub.incl (T.D.action.act (TimeGroup.tauBack (n + c.s)) x))
  align (ω : Ω) {X} (x : T.D.sub.sys.pred X) :
    J.right ω (low x) = J.left ω (T.D.sub.incl (T.D.action.act (1, g ω) x))
  limit {X} (x : B.R.wires.pred X) (y : N.L.pred X) {u} (h : N.Rep y u) (m : ℕ) :
    Tendsto (fun (k,j,n) => overlap B (c.band j) (k - m) n x (u n)) c.frame.f
      (𝓝 (∫ ω, rk (J.left ω x ⊓ J.right ω y) ∂law))

namespace Exhibit

attribute [instance] top compact t2 meas borel regular prob pos

variable {T : Tower B} {c : Camera} (E : Exhibit T c)

def incl : B.D.sub.sys.Emb T.D.sub.sys := WireSys.Sub.inclusion E.sub_le

def clow : B.D.sub.sys.Emb E.N.L := E.low.comp E.incl

end Exhibit

end OAI.ArithmeticGeometry.Langlands.Viaduct
