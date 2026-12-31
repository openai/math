module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Emit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Moves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.PadMark

/-!
# Marking at fixed height
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip

open ArithmeticGeometry.Langlands
open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField} {s : Trip z p F}

open Meters Jensen

theorem Valid.mark_fixed [Digit.API] [BoxBranchAPI] [ShowsAPI] [Rack.DeleteAPI.{0,0}]
    (h : s.Valid) (i) (e : (B.prime p).Eval)
    {S : Study (Tilt p (Cp p))} {V} (dom : S.Domain V) {c : Cue p}
    (hc : c.Good S V s.q.b) {t} (ht : t ∈ s.q.b.J)
    (joint : z.D.marking.Joint) :
    MarkOn e.system V (z.D.marking p e S V) (fun x => s.emitAt i e (c.y x) t) := by
  let := h.stage.display.lift
  let := h.ppower
  have ok {x} (hx : BLine.pt x ∈ V) : s.OK (c.y x) t := ⟨hc.thick hx,ht⟩
  have m : MarkOn e.system V (z.D.marking p e S V) (fun x =>
      (B.prime p).sections.rep (s.emit i (c.y x) t) e) := by
    refine pad_mark (z.D.lift.loc (z.d.time i) (B.prime p)) e s.key.σ dom.isOpen
      (x := fun x => z.D.screen.sample (p := p) ⟨s.rep, s.stair.shell (c.y x) t⟩)
      (y := fun x => s.state (c.y x) t)
      ?_ (fun _ hx => h.emit (ok hx) _) (fun _ hx => s.key.padded (ok hx).valid) ?_

    · intro x _
      exact z.D.lift.sections _ _ (h.stage.display.screen.reg (Set.mem_univ p) _)
    · apply (joint p e dom).markOn
      have le : (z.D.screen.run z.D.lift (z.d.time i)).mark (Ordinary.strong z.o) ≤
          z.D.marking := le_iSup (fun t =>
            (z.D.screen.run z.D.lift t).mark (Ordinary.strong z.o)) _
      apply le p e S V _
      have hm := Ordinary.Motion.mk s.rep _ (h.moves dom hc ht)
      exact Stencil.Gen.mk _ (Ordinary.stencil_le z.o S dom.isOpen _ hm)
  exact m.congr dom.isOpen (fun _ hx => h.rep (ok hx) i e)

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
