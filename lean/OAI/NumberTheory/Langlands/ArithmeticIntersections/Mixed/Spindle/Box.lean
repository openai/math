module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces

/-!
# Single-box spindle criteria

A small set of laws (`Spindle.BoxValid`), using only rectangular profiles, sufficient
for the scalar tape completion by offsets in P1 mixed:assembled.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped Ac

variable {R : Arith}

/-- Box slot. -/
def Spindle.box (s : Spindle R) (w : ℝ) (B : Box 0.54) : (s.X w).Cut :=
  s.slot w ⊥ B.profile

/-- Box laws at multiplier `r`. Also require validity of places `P`. -/
structure Spindle.BoxValid (s : Spindle R) (P : PrimePlaces R) (r : ℝ) : Prop where
  shaft : s.toShaft.Valid r
  pos : 0 < r

  box_rank {w B} : B.mass < w → R.rank (s.box w B).obj = r * B.mass
  box_mono {w B C} : B ≤ C → C.mass < w → B.mass < w → s.box w B ≤ s.box w C
  box_push {w v i} (B) : Hop w v i →
    ((s.X w).map (s.X v) (s.rad w v i)).push (s.box w B) = s.box v B

  affine (B) : ∃ d : ℝ, ∀ w, B.mass < w →
    (s.X w).d (s.box w B) = ↑(d - r * B.moment * w)
  price : ∃ C : ℝ, ∀ w B, B.mass < w →
    ↑(-(r * B.moment * (w + C * B.age * Real.log (2 / B.band.len)))) ≤
      (s.X w).d (s.box w B)

  period {p t x y h} (hh : 0 < h) {w a b} :
    FBand.Partition t x y → y - x = logPrime p → w = h * logPrime p → a ≤ b →
    t.sup (fun I => P.sp p a b (s.X w) (s.box w ⟨I,h,hh⟩)) = ⊤

  increment {p B t w a b} : B.age * logPrime p < t → t ≤ w →
    a ≤ b → b - a ≤ (t - B.age * logPrime p) * B.band.lower →
    P.sp p a b (s.X w) (s.box w B) ≤
      P.sp p a b (s.X w) ((s.node w).L (Finsupp.single p t))

  cross {p j B C w a b} : Cross p j B C a b → B.mass < w → C.mass < w →
    P.sp p a b (s.X w) (s.box w C) ≤ P.sp p a b (s.X w) (s.box w B)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
