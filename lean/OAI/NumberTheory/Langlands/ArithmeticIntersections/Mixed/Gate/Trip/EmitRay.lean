module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Emit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Play
public import OAI.NumberTheory.Langlands.Matches
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Distance
import OAI.NumberTheory.Langlands.MatchesPath

/-!
# The full emission geodesic and sector comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip

open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField}

variable {s : Trip z p F} {v : AbovePrime (T.K k) p}

theorem matching [B.R.Grouping] [B.R.GroupingEval]
    {e : (B.prime p).Eval} (hm : B.Matches T e s.q.ι) :
    ∃ v, s.Matches v ∧ e.Picks (B.place (T.K k) (.finite v.val)) := by
  obtain ⟨v, pick, eq⟩ := hm.witness s.le
  refine ⟨v, Eq.trans ?_ eq.symm, pick⟩
  ext
  simp [through, PlaceTower.through]

theorem Valid.at_zero (h : s.Valid) {y} (hy : Thick s.q.b.δ y) (i e) :
    s.emitAt i e y 0 = 0 := by
  have := h.stage.display.lift
  have := z.D.lift.blue
  unfold emitAt
  rw [state_zero s hy, (z.D.sky.evalGood _).eval_zero, EN.Print.map_zero]

variable [Digit.API]

theorem Valid.emit_speed (h : s.Valid) (hm : s.Matches v) (i) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ e y, Thick s.q.b.δ y → ∀ t ∈ s.q.b.J, ∀ u ∈ s.q.b.J,
      dist (s.emitAt i e y t) (s.emitAt i e y u) = |t-u| * a := by
  obtain ⟨a, ha, speed⟩ := h.speed hm
  refine ⟨Real.sqrt (z.d.time i).val * a, by positivity, fun e y hy t ht u hu => ?_⟩
  have vt := (show s.OK y t from ⟨hy, ht⟩).valid
  have vu := (show s.OK y u from ⟨hy, hu⟩).valid
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  unfold emitAt state
  rw [EN.Print.dist_sq, s.key.eval e vt vu, speed hy t ht u hu,
    mul_left_comm |t-u|, mul_pow (Real.sqrt _), Real.sq_sqrt (z.d.time i).property.le]

theorem Valid.res_emit (h : s.Valid) (hm : s.Matches v)
    {j c y t x} (ht : s.Touch j c y t) (pos : 0 < t) (hx : s.Melody j c x) (i) :
    (B.prime p).res (B.place (T.K k) (.finite v.val)) (s.emit i y t) =
      (press z.D).loc (z.d.time i) _ (z.d.frame.mark v.val (x.scale t)) := by
  have := h.stage.display.lift
  unfold Trip.emit state
  rw [z.D.lift.restrict _ (B.subsector_prime v.property), ← h.marked hm ht pos hx]
  rfl

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
