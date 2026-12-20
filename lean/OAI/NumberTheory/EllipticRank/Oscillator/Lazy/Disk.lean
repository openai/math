module
public import OAI.NumberTheory.RankCircuits.Cash.Field
public import OAI.NumberTheory.RankCircuits.NSA.RTrop

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth

/-- Part of an arena (e.g. those points within a finite distance
of a given point) with distances seen at possibly coarser resolution.
No separation required. -/
structure Disk (g : Scale) where
  Pt : Type 1
  d : Pt → Pt → g.R
  nn (x y) : 0 ≤ d x y
  comm (x y) : d x y = d y x
  self (x) : d x x = 0
  quad (x y X Y) : d x Y ^ 2 + d y X ^ 2 ≤
    d x X ^ 2 + d y Y ^ 2 + 2 * d x y * d X Y
  mid : Pt → Pt → Pt
  midpoint (x y w) : d (mid x y) w ^ 2 ≤
    (d x w ^ 2 + d y w ^ 2)/2 - d x y ^ 2/4

attribute [cash_rule rhs] Disk.nn
attribute [cash_rule] Disk.self

namespace Disk
variable {g : Scale} (V : Disk g)

public meta section
macro "dcash" "[" hs:term,* "]" : tactic =>
  `(tactic| ( $[have := $hs]*; (try simp only [Disk.comm] at *); cash))
end
theorem triangle (x y z) : V.d x z ≤ V.d x y + V.d y z := by
  dcash [V.quad x y y z]

structure Seg (t : g.R) (x y z : V.Pt) : Prop where
  left : 0 ≤ t
  right : t ≤ 1
  cn (w) : V.d z w ^ 2 ≤
    (1-t) * V.d x w ^ 2 + t * V.d y w ^ 2 - t * (1-t) * V.d x y ^ 2

theorem seg_mid (x y) : V.Seg (1/2) x y (V.mid x y) :=
  ⟨by cash, by cash, fun w => by cash [V.midpoint x y w]⟩

namespace Seg
variable {V} {x y z X Y Z : V.Pt} {t : g.R}
variable (p : V.Seg t x y z) (q : V.Seg t X Y Z)

include p
theorem starts : V.d x z = t * V.d x y := by
  have h : V.d x z ≤ t * V.d x y := by dcash [p.cn x,p.left]
  have k : V.d z y ≤ (1-t) * V.d x y := by dcash [p.cn y,p.right]
  dcash [p.left,p.right,p.cn x,p.cn y,V.triangle x z y]

include q
theorem dist : V.d z Z ≤ (1-t) * V.d x X + t * V.d y Y := by
  dcash [p.left,p.right,p.cn Z,q.cn x,q.cn y,V.quad x X y Y]
end Seg

theorem mid_dist (x y X Y) :
    V.d (V.mid x y) (V.mid X Y) ≤ (V.d x X + V.d y Y)/2 := by
  dcash [(V.seg_mid x y).dist (V.seg_mid X Y)]

def loss (x y z) :=
  (V.d x y ^ 2 + V.d y z ^ 2)/2 - V.d x z ^ 2/4

@[cash_rule rhs] theorem loss_nn (x y z) : 0 ≤ V.loss x y z := by
  unfold loss
  dcash [V.midpoint x z y]

/-- Re-centering defect at midpoint. -/
theorem loss_mid (x z) : V.loss x (V.mid x z) z = 0 := by
  have n := V.loss_nn x (V.mid x z) z
  unfold loss at *
  dcash [V.midpoint x z x, V.midpoint x z z]

theorem loss_ge (x y z) : V.d y (V.mid x z) ^ 2 ≤ V.loss x y z := by
  unfold loss
  dcash [V.midpoint x z y]

theorem loss_move (x y z X Z) {r : g.R} (dr : V.d x X + V.d z Z ≤ 2*r) :
    V.loss X y Z ≤ V.loss x y z + 2*r*V.d y (V.mid x z) + r^2 := by
  have a := V.loss_ge x (V.mid X Z) z
  have b := V.loss_mid X Z
  have k : V.loss X y Z ≤ V.loss x y z +
      (V.d x X + V.d z Z) * V.d y (V.mid X Z) -
        V.d (V.mid x z) (V.mid X Z) ^ 2 := by
    unfold loss at *
    dcash [V.quad x X y (V.mid X Z), V.quad z Z y (V.mid X Z)]
  cash only [k,dr,V.triangle y (V.mid x z) (V.mid X Z),V.d (V.mid x z) (V.mid X Z) - r]

end Disk
end OAI.NumberTheory.RankCircuits.Ramp
