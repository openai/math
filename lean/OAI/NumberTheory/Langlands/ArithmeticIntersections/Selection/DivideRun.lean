module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Divides
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Anchor
import OAI.NumberTheory.Langlands.LMS.Centered

/-! # Ordinary-system divisions of samples, anchors and flags -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
open Arith
variable {K : LabelKit} {R : Arith}
    {F : PosReal → Regs K.groupoid R} {m : Mixer F}
    {S : LMS R.B} {L : Lab K}

lemma Divides.spec {x : ∀ t, S ((F t).row L)} (h : Divides m S x)
    {T : LMS R.B} (f : S.Solar T) :
    Divides m T (fun t => f (x t)) := by
  intro a b t e
  rw [← f.map_mul, ← f.map_act, h e]

variable [HaveSun]

omit [HaveSun] in
lemma Divides.dilate [Full R] {x : ∀ t, R.generic ((F t).row L)} (h : Divides m R.generic x)
    (d : ℝ) :
    Divides m R.generic (fun t => Langlands.dilate d (x t)) := by
  intro a b t e
  rw [LMS.mul_dilate, LMS.act_dilate, h e]

lemma Divides.eval {v : R.Place} {x : ∀ t, v.system ((F t).row L)}
    (h : Divides m v.system x) (hg : ∀ t, v.sections.Good (x t)) (ω : v.Eval) :
    Divides m ω.system (fun t => v.sections.rep (x t) ω) := by
  intro a b t e
  rw [← (hg _).rep_mul (hg _), ← ((hg _).mul (hg _)).rep_act, h e]

variable {B : Base} [Full B.R]
    {T : Meters.Script K}
    {G : PosReal → Regs K.groupoid B.R}
    (P : ∀ t, Run B T (G t)) (mix : Mixer G)

structure Divisions (E : Set Nat.Primes) : Prop where
  line (L s) : Divides mix B.R.generic (fun t => (P t).line L s)
  shot (i) : Divides mix B.R.generic (fun t => (P t).shot i)
  sample {p} (hp : p ∈ E) (i : T.samples.Name p) :
    Divides mix (B.prime p).system (fun t => (P t).sample i)

/- Use `Divides.spec`, `.dilate`, `.eval` for local readings of
generic rays at all evaluations. -/

namespace Tape.Valid

variable {o : Loom K} {s : Stage B o} {p : Tape s T}

lemma divisions (hs : s.Valid) {E} (h : p.Valid E) :
    Divisions p.run s.mixer E where
  line L r := Stage.Woven.divides
    (Stage.woven_of_all (hs.combines_anchor L r))
  shot i := (h.shotCoh i).divides
  sample hp i := (h.sampleCoh hp i).divides

end Tape.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
