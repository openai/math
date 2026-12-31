module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Transport
public import OAI.NumberTheory.Langlands.Drawing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Enamel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JunctionOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Rays
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Fit

/-! # The readings harden: Transfer implies in particular Drawing -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Arith Carry Selection PhysSG Meters

variable [HaveSun] {I : Type} {U : UFrame I}
    {A : I → Base} {B : Base}
    [∀ i, Full (A i).R] [Full B.R]
    {r : Base.Relay U A B}

omit [HaveSun] in
lemma Levels.drawing {C D} {q : RowBridge r.p C D} {x y}
    (h : Levels q x y) (k : ∃ z, q.Drawing x z) : q.Drawing x y := by
  obtain ⟨z,hz⟩ := k
  have : y = z := by
    apply D.toScore.injective
    ext t : 2
    exact (h t).unique (hz.levels t)
  exact this ▸ hz

namespace Portable.Transfer
variable
    {T : I → PlaceTower} {T' : PlaceTower}
    {P : ∀ i, Portable (A i) (T i)} {Q : Portable B T'}
    (t : Transfer r P Q) (hp : Reserve P)

include hp

theorem line_drawing (w L a) :
    (t.junction.row (slot w L)).Drawing
      (fun i => ((P i).run w).line L a) ((Q.run w).line L a) :=
  (t.line w L a).drawing (hp.line t.junction w L a)

theorem shot_drawing (w j) :
    (t.junction.row (slot w _)).Drawing
      (fun i => ((P i).run w).shot j) ((Q.run w).shot j) :=
  (t.shot w j).drawing (hp.shot t.junction w j)

/-- In particular `ferry.Goes`: transport of regular states preserves
products, push, split, temperature shift and segments. -/
@[expose, implicit_reducible]
noncomputable def ferry [Enamel]
    (hq : Q.Correct) (w : PosReal) (p) : Ferry r p where
  F i := (P i).regs.pull (slot w)
  G := Q.regs.pull (slot w)
  j := t.junction.pull (slot w)
  D i := (P i).states w p
  E := Q.states w p
  ok i := (hp.ok i).states w p
  out := hq.states w p
  gen := t.regular w p
  loc L a := by
    rw [← hq.line]
    simp_rw [← (hp.ok _).line]
    exact ((r.prime p).sun_drawing (t.line_drawing hp w L a)).loc
  bound L a := by
    refine ⟨√(a ^ 2 * (w.val * Physical.rate L)),fun i ω => ?_⟩
    rw [(hp.ok i).anchor_dist]
    exact Real.le_sqrt_of_sq_le (hp.line_sq i w L a).le

end Portable.Transfer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
