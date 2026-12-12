import OAI.Geometry.Skein.CouponArray.CouponCriterion
import OAI.Geometry.Skein.SignedDisk.Closure

/-!
Separation of planar endpoints defines a spacing test on prism families.
-/

/-! A test atom for the spacing diagram. -/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory EnhancedSewing FramedFamily PhasedTangle SpatialAlgebra
open SignedDisk TangleCategory

def DistinctProjections {s : Background .bare diskCylinder} (a : DecoratedTangle s) : Prop :=
  Set.InjOn (fun z => (z.2.val, yc z.1)) (support a.tangle.w) ∧
  ∀ z ∈ support a.tangle.w, a.tangle.w z (vertical, 0) ≠ 0

inductive SeparatedEnds : (c : EdgeColor Topology.Prism.unit) → ObjectFamily c → Prop where
| ofSeparated (p q : OrderedConfig) {c} {n : ObjectFamily c}
    (eq : c.signature Topology.Prism.unit.point = unphasedBackground diskCylinder (BoundarySite p q).p)
    (h : DistinctProjections (n.get Topology.Prism.unit.point)) : SeparatedEnds c n
| ofFamily {P : Topology.Prism} {c : EdgeColor P} (n : ObjectFamily c)
    (l r : Topology.Prism.unit ⟶ P)
    (h : SeparatedEnds _ (n.pull r)) : SeparatedEnds _ (n.pull l)

def separatedEnds : Atom := ⟨SeparatedEnds⟩

end

end OAI.Geometry.Skein.CouponArray
