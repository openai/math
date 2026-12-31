module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieBasic

/-!
# Crude estimates and locality for the quadratic correction

* `bound`: fixed polynomial cost.
* `near`, `around`, `agree`: time locality.
* `crude`: a better polynomial cost for inputs localized in time,
  picking up the **local** frequency cap.
* `bw`: bandwidth transfer. In particular this concerns angular
  generators; see ADS, Y setup and X flat on bandwidth commutation.

These properties work equally well for the transposed correction,
hence play well with taking variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Leak Action

variable [Request] [Design] [Scene] [Pace]

/-- Transfer properties of a bilinear operator on state arrays. -/
structure Transfer [Span] (F : Hy (StateField → StateField → StateField)) : Prop where
  bound {x y : Hy StateField} {A B : Hy ℝ}
      (hx : OBall faint 1 x A) (hy : OBall faint 1 y B) :
    OBall faint 1 (F x y) (m ^ (-50 : ℝ) * A * B)
  motif {x y : Hy StateField}
      (hx : OBall coarse 1 x 1) (hy : OBall coarse 1 y 1) (k : ℕ) :
    Motif k (F x y)
  moot {x y : Hy StateField}
      (hx : OBall coarse 1 x 1) (hy : OBall coarse 1 y 1)
      (h : Moot x ∨ Moot y) :
    Moot (F x y)

  near {x y : Hy StateField} {i : HPane}
      (hx : OBall coarse 1 x 1) (hy : OBall coarse 1 y 1)
      (h : Near x i ∨ Near y i) :
    Near (F x y) i
  around {x y : Hy StateField} {i : HPane}
      (hx : OBall coarse 1 x 1) (hy : OBall coarse 1 y 1)
      (h : Around x i ∨ Around y i) :
    Around (F x y) i
  agree {x y x' y' : Hy StateField} {i : HPane}
      (hx : OBall coarse 1 x 1) (hy : OBall coarse 1 y 1)
      (hx' : OBall coarse 1 x' 1) (hy' : OBall coarse 1 y' 1)
      (ax : Agree x x' i) (ay : Agree y y' i) :
    Agree (F x y) (F x' y') i

  crude {x y : Hy StateField} {A B : Hy ℝ} {i : HPane}
      (hx : OBall faint 1 x A) (hy : OBall faint 1 y B)
      (ha : A ≐[coarse] 1) (hb : B ≐[coarse] 1)
      (h : Around x i ∨ Around y i) (k : ℕ) :
    MotifOver k faint (A * B * P (mark i) ^ (20 + k)) (F x y)
  local_bw {x y : Hy StateField} {i : HPane}
      (hx : OBall coarse 1 x 1) (hy : OBall coarse 1 y 1)
      (h : Around x i ∨ Around y i) :
    FullBw (P (mark i)) (P (mark i)) (F x y)
  tail {x y : Hy StateField} {i : HPane}
      (hx : OBall coarse 1 x 1) (hy : OBall coarse 1 y 1)
      (h : Around x i ∨ Around y i)
      {r : Hy ℝ} (hr : P (mark i) ≺ r) (s : ℝ) :
    RBall coarse.Little (full s) (projOp {j | |r| ≤ lam j.1} (F x y)) 1

  bw {x y : Hy StateField} {l p : Hy ℝ} (hx : Bw l p x) (hy : Bw l p y) :
    FullBw l p (F x y)

class TieTransferAPI [Tie] : Prop where
  tie_transfer [Span] [GoodSpan] : Transfer (fun x y => tie x y)
  coTie_transfer [Span] [GoodSpan] : Transfer (fun x y => coTie x y)

  tie_low [Span] [GoodSpan] {x y : Hy StateField} {l p : Hy ℝ}
      (hx : Bw l p x) (hy : OBall coarse 1 y 1) :
    FullBw p p (tie x y)
  tie_moot [Span] [GoodSpan] {x y : Hy StateField} {l p r : Hy ℝ}
      (hx : Bw l p x) (hy : OBall coarse 1 y 1)
      (hr : p ≺[faint] r) (h : Moot (projOp {i | |tau i.1.1| ≤ |r|} y)) :
    Moot (tie x y)

export TieTransferAPI (tie_transfer coTie_transfer tie_low tie_moot)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
