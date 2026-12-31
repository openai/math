module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SplitTune
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.LevelScalar

/-! Interface: the spindle's slot pairs as a tuning fork for all scalar AJ tapes. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Mixed
variable {B : Base} [B.R.NeutralTensor]

def tine (B : Base) [B.R.NeutralTensor] (s : Spindle B.R)
    (i : Box (1/50)) {w} (h : (s.X w).Neutral) : B.R.wires.pred h.inN :=
  s.slot w ⊥ i.profile

inductive RingPair (B : Base) [B.R.NeutralTensor] (s : Spindle B.R)
    (c : ℝ) : ∀ {Z}, B.R.wires.pred Z → B.R.wires.pred Z → Prop where
  | mk (i j) (band : i.band = j.band)
      (bound : c < (i.age - j.age) * i.band.lower)
      {w} (hw : i.mass < w) (h : (s.X w).Neutral) :
      RingPair B s c (tine B s i h) (tine B s j h)

structure TuningFork (s : Spindle B.R) : Prop where
  scalar (i) {w} (hw : 0 ≤ w) (h : (s.X w).Neutral) :
    B.D.sub.mem (tine B s i h)
  translate (i) {w} (hw : 0 ≤ w) (h : (s.X w).Neutral) (t : ℝ) :
    B.D.eval (Multiplicative.ofAdd t, 1) (tine B s i h) = tine B s (i.shift t) h
  tunes (T : Tape B.P (1/50)) : T.Valid → T.Full → T.uses = Set.univ → T.mult = 1 →
    Tunes (RingPair B s) T

class ForkAPI : Prop where
  tuning {B : Base} [B.R.NeutralTensor] [B.Valid] {s : Spindle B.R}
    (hs : s.Valid B.pal Set.univ 1) : TuningFork (B := B) s

end OAI.NumberTheory.Langlands.ArithmeticShtukas
