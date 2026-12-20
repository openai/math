module
public import OAI.NumberTheory.BSD.C10.Match.Mass
public import OAI.NumberTheory.BSD.C10.Match.Caps
public import OAI.NumberTheory.BSD.C10.Variation.GoodRank
public import OAI.NumberTheory.BSD.C11.B.Biform

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.PairSeed
open QHerm
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

variable {e : Engine} (d : PairSeed e)
local notation "br(" i ")" => rankOne (QCol.e i)

structure OK (ε : ℝ) : Prop extends d.Core where
  good {I : Idx} {E : e.External} (t : Formula e (d.base.cfg.pow I) E) : GoodRank (d.mass t)
  mixed {I : Idx} {E : e.External} (t : Formula e (d.base.cfg.pow I) E) (i j : I) :
    ∃ c, Mixed (d.mass t) br(i) br(j) c
  caps {I : Idx} {E : e.External} (t : Formula e (d.base.cfg.pow I) E) :
    (d.root.pow I).Caps (d.mass t) (d.bot t) (d.top t)
  mean (X : QHerm Bool) :
    fderiv ℝ (d.mass d.pair) 0 X = d.mass d.pair 0 * ⟪d.q,X⟫
  nonneg : 0 ≤ d.q
  upper : d.q ≤ (e.a : ℝ) • 1
  offdiag : e.a / 40 ≤ (d.q false true).re
  accurate (i j : Bool) : ∃ c, Mixed (d.mass d.pair) br(i) br(j) c ∧
    |c / d.mass d.pair 0 - contract e.a d.q br(i) br(j)| ≤ ε
  sat (x : QCol Bool) (hx : ‖x‖ = 1) {r s : ℝ} (hr : 0 < r) (hs : d.q.eval x + ε ≤ s) :
    (d.root.pow (.of Bool)).F 0 x (d.bot d.pair) r s ≤
    (d.root.pow (.of Bool)).F 0 x (d.bot d.pair) r (d.q.eval x + ε) + ε * d.mass d.pair 0

end OAI.NumberTheory.BSD.C10.PairSeed
