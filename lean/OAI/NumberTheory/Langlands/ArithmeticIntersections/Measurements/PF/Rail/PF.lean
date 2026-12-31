module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Link
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Car.Trip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Mean

/-!
# Sensor comparison with split shifts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal
open Arith Clips Folio
open scoped PrimeCentral

variable {B : Base} {N L I S : Type} {α β : Shape}
variable [Full B.R]
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}
variable (s : Shelf X)
variable [Finite L] [Finite I]
open Wide

/-- Measured price data: background, an explicit-tag version (equals shifted via `at_shift`). -/
def Car.rides (T : Station X)
    (y : Car B L I α β) (seats : Nat.Primes → y.Seat N) : T.samples.Pack L :=
  fun p i => y.localTag X p i (seats p)

variable [VerticalSystem] [Nontrivial N] [B.Regular] [SensorTheorem]
variable {x y : Car B L I α β} {d : x.Seat N}

/-- The no-sensor case agrees with generic pricing in the librarian's shifted flags,
prices after **sum over labels** as throughout. -/
theorem bare (T : Station X)
    (hx : x.Valid d) (hint : x.Funded 0) :
    T.samples.price (T.render hx.play) =
      (s.full.token (x.src X 0 d) (x.tgt X 0 d) d.format d.score (x.housed X 0 d)).price := by
  rw [(SensorTheorem.results T).bare _ (hx.integral hint)]
  exact (Car.at_rack s 0 hx).2.price

variable [B.R.Grouping] [B.R.GroupingEval] [Mask.API] [TestAPI]
variable {b : Batch N L} {F : Format S I}

/-- P:pf with split shifts. `y` measured background with trip layouts:
seat at averaged layout `z`, prime-wise layouts w, in common apartments g;
outside budget o.
Link specifies restriction maps and agreement for the support layout. -/
theorem pf (T : Station X) (hb : b.Valid) (hx : x.Valid d) (hint : x.Funded 0)
    (hp : b.P T hx.play ≠ ⊥) (u : b.Param) (hu : b.Sub T hx.play u)
    {E} (h : Finset.Nonempty E) {o : Outside B E}
    (g : S → Apt N) {z w} (hy : y.Trip F z w o)
    (r : x.Link y d (y.seat F g z)) (c : ℝ)
    (hc : r.toll s 0 ((E.card : ℝ)⁻¹).toNNReal ≤ ↑c)
    {v : b.Moves} (hv : b.Balanced E v) {fee} (hf : b.Pays E v u fee) :
    let μ := b.measure T.samples (y.rides T (fun p => y.seat F g (w p))) v
    (∀ p ∈ E, Charts.RealAverage T μ p) ∧
    E.card * (b.P T hx.play).toReal ≤
      (∑ p ∈ E, Charts.integral T μ p) + (cost X o + E.card * c + ∑ i, fee i) := by
  obtain ⟨sale, hr, hpay⟩ := hy.redeemed g h T c
  have cmp := (SensorTheorem.results T).comparison b _ hb (hx.integral hint)
  have k := Charts.pf hb cmp hp h hu sale v (cost X o + E.card * c) fee
    (by rw [hr]; exact r.restrict s _ _ hx (hy.standing.valid g) c hc) hv hf
  rw [hpay] at k
  exact k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
