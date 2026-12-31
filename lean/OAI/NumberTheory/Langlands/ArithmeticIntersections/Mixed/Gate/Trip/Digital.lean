module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom

/-!
# Geometry of the stair shells on a dock trip
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip

open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField}

variable (s : Trip z p F)

abbrev rep := vecRep (T.K k) z.m s.V

abbrev geom := z.o.digit p s.rep

def Matches (v : AbovePrime (T.K k) p) : Prop :=
  (through T le_rfl v).comp (GField.incl s.le) = s.q.ι

structure OK (y : AinfC p) (t : ℝ) : Prop where
  thick : Thick s.q.b.δ y
  mem : t ∈ s.q.b.J

variable {s} {y : AinfC p} {t : ℝ}

theorem OK.valid (h : s.OK y t) : s.geom.valid (s.stair.shell y t) := by
  refine ⟨0, s.q.S*t, Filter.Eventually.of_forall fun n => ?_⟩
  rw [mul_zero]
  exact s.stair.bounds h.thick h.mem n

theorem Valid.ppower (h : s.Valid) : ∀ i, Digit.PPower p (s.rep.seq i) :=
  h.pure.vec _ _

theorem Valid.geom [Digit.API] (h : s.Valid) : s.geom.Laws := by
  let := h.ppower
  let : z.o.digitScale.Rate (fun i => s.rep.seq i) := ⟨z.o.finiteRate _⟩
  infer_instance

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
