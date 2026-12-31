module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Digital

/-!
# The dock emission before and after cropping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip

open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField}

abbrev whole (z : Stage B T k) := (vecLab (T.K k) z.m z.W).lab
abbrev row (z : Stage B T k) (i) := z.D.lift.row (z.d.time i) (whole z)

variable (s : Trip z p F)

def state (y : AinfC p) (t : ℝ) : EN.State (z.D.sky.loc (B.prime p)) (whole z) :=
  s.key.state (s.stair.shell y t)

def emit (i : DockIndex) (y : AinfC p) (t : ℝ) :
    (B.prime p).system (row z i) :=
  z.D.lift.loc (z.d.time i) _ (s.state y t)

def emitAt (i) (e : (B.prime p).Eval) (y : AinfC p) (t : ℝ) :
    e.system (row z i) :=
  z.D.lift.fiber (z.d.time i) e (z.D.sky.eval e (s.state y t))

def dry (i) (y : AinfC p) (t : ℝ) :
    (B.prime p).system (z.d.crop i).out :=
  (z.d.crop i).cap _ (s.emit i y t) t

variable {s} {y : AinfC p} {t : ℝ}

theorem OK.reg (h : s.OK y t) : z.D.sky.reg (s.state y t) :=
  s.key.reg h.valid

theorem Valid.emit (h : s.Valid) (hok : s.OK y t) (i) :
    (B.prime p).sections.Good (s.emit i y t) := by
  have := h.stage.display.lift
  exact z.D.lift.sections _ _ hok.reg

theorem Valid.rep (h : s.Valid) (hok : s.OK y t) (i e) :
    (B.prime p).sections.rep (s.emit i y t) e = s.emitAt i e y t := by
  have := h.stage.display.lift
  exact z.D.lift.eval _ _ _ hok.reg

theorem state_zero (s : Trip z p F) (hy : Thick s.q.b.δ y) :
    s.state y 0 = 0 := by
  unfold state
  rw [s.stair.zero hy, s.key.state_std]

theorem emit_zero (s : Trip z p F) (hy : Thick s.q.b.δ y) (i) :
    s.emit i y 0 = 0 := by
  unfold emit
  rw [state_zero _ hy, EN.Print.map_zero]

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
