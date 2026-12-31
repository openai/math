module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowTrial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Widen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Away
public import OAI.NumberTheory.Langlands.Base.PalettesBase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Canopy
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Passing a trial to a child width; claim
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

class TrialProject : Prop where
  /-- Start from a tapered exact trial on a top hub at a wider scope.
  Project and drop the taper. Obtain the final schedule on the child, with
  the indicated fee and on the narrower scope. -/
  project [LMS.RevalueAPI.{0}] {B : Base} [B.Regular] [Full B.R] {T : PlaceTower}
    {m : Marking B} (hm : m.Canopy)
    {W w} {K} {x : Hub B.R} (hx : x.Foundation B.pal K 1 W)
    {i} (hi : Hop W w i) {p : Nat.Primes} {F : GField} (hF : F ∈ K)
    {ι : F →+* Cp p} {r : Request F} (loc : r.Local ι) {u : Taper}
    (fit : u.Fits r p (u.t + w)) (match_top : u.t = i p)
    {a b} (grow : Widen r ι a b) :
    Offers m T ι r (x.taper p r u) b 0 →
    Offers m T ι r ((x.child i).target p r) a (u.dropped.fee r)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
