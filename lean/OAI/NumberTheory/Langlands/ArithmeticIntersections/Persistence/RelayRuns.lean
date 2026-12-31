module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Timber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Parcel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run.Ship
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JunctionOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Lines

/-! # Transporting runs through a relay -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Carry Arith Selection Meters PhysSG Filter

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [HaveSun] [∀ i, Full (A i).R] [Full B.R]
    {T : I → PlaceTower}

structure Trunk (r : Base.Relay U A B) (P : ∀ i, Portable (A i) (T i)) (T' : PlaceTower) where
  ok (i) : Timber (P i)
  twin {a b w : PosReal} (h : a + b = w) (j : Reading) :
    ∀ᶠ i in U.f, Twin (P i) h j
  G : Regs PhysSG B.R
  j : Junction r.p (fun i => (P i).regs) G
  run (w : PosReal) : Run B (Physical.script T') (G.pull (slot w))
  link (w) : Run.Link r (j.pull (slot w)) (fun i => ((P i).run w).retarget T') (run w) Set.univ
  fired (w) : (run w).Fired Set.univ Physical.rate w
  correct (w) : (run w).Correct Set.univ Physical.rate w
  level (w) : (run w).Level w

/-- Global prerequisites for persistence through relays. -/
class Season : Prop extends Enamel, Weather, EvalExtreme, LMS.DichotomyAPI.{0}

variable [Season] [∀ i, (A i).Regular] [B.Regular]
    {r : Base.Relay U A B} {T' : PlaceTower} {P : ∀ i, Portable (A i) (T i)}

lemma pack (hr : r.Paths T T') (hp : ∀ i, (P i).Correct) :
    Nonempty (Trunk r P T') := by
  obtain ⟨G,⟨j⟩⟩ := exists_junction r.p (fun i => (P i).regs)
  have pkg (w) := parcel hr (fun i => (hp i).fired w)
    (fun i => (hp i).correct w) (fun i => (hp i).level w)
  choose b hb hl using fun w => lines (j.pull (slot w))
    (fun i => ((pkg w).ready i).lines)
  choose Q _ link fired correct level using fun w =>
    (pkg w).ship (j.pull (slot w)) (hb w) (hl w)
  exact ⟨fun i => (hp i).timber,fun h j => .of_forall (fun i => (hp i).twin h j),
    G,j,Q,link,fired,correct,fun w =>
    level w (fun i => ((hp i).level w).retarget _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
