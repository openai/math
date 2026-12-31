module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run.Noon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Exhibit

/-!
# Matinée — appearance at every node
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Arith Selection
open scoped NNReal

variable {K : LabelKit} {σ : Script K} {B : Base} [HaveSun] [Full B.R]
variable {p : Nat.Primes} {o : Loom K}

/-- Node conclusions for a swatch at measured primes.
Includes velocity of generic shots (`strike`). -/
structure Matinee (P : Swatch B o σ) (E : Set Nat.Primes) : Prop where
  table : P.Valid E
  tight : P.Tight E
  strike (t) (i) : dist (P.tape.shot t i) 0 ^ 2 = t.val * σ.shots.mass i
  stage (t) {p} (hp : p ∈ E) : Daylight ((P.tape.run t).casting p) o.rate t
  seat (t) {p} (hp : p ∈ E) (e : (B.prime p).Eval) :
    Daylight ((P.tape.run t).castEval e) o.rate t

omit [HaveSun] in
private lemma geo {X : Type} [MetricSpace X] {f : ℝ → X} (k)
    (h : ∀ s t, dist (f s) (f t) ^ 2 = k * (s-t)^2) : IsGeoLine f := by
  intro s t
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [h, mul_pow, sq_abs, h]; ring

variable {E : Finset Nat.Primes} [EvalRank]

lemma matinee_of_lines {P : Swatch B o σ} (tab : P.Valid E) (tight : P.Tight E)
    (ne : E.Nonempty)
    (line : ∀ t A z w p, p ∈ E → ∀ e : (B.prime p).Eval,

      let c := ((P.tape.run t).castEval e).anchor A
      dist (c z) (c w)^2 = t.val * o.rate A * (z-w)^2) :
    Matinee P E := by
  have f := tab.tape.toFired.run tab.stage
  have ev (t) (p) (hp : p ∈ E) (e : (B.prime p).Eval) :
      ((P.tape.run t).castEval e).GoodAt o.rate t .always :=
    fun _ _ _ _ h => tab.tape.correct t hp e h trivial
  have ag (t) (p) (hp : p ∈ E) :
      ((P.tape.run t).casting p).GoodAt o.rate t .always :=
    ((f t).smooth_casting hp).goodAt (ev t p hp)
  refine ⟨tab,tight,fun t i => ?_, fun t p hp => ?_, fun t p hp e => ?_⟩
  · obtain ⟨p,hp⟩ := ne
    exact (Run.casting_sun _).strike (f t) (ag t p hp) i
  · exact (Run.casting_sun _).daylight (f t) (ag t p hp) fun A =>
      geo (t.val * o.rate A) fun z w => square_at_eval _ _ (line t A z w p hp)
  · exact (Run.castEval_sun _ e).daylight (f t) (ev t p hp e) fun A =>
      geo (t.val * o.rate A) fun z w => line t A z w p hp e

variable {U : UFrame ℕ} {c : Crown U o.proto} {f : Tailor o c σ}
variable {T : PlaceTower} {s : Story.Schedule} [VerticalSystem] [TestAPI]

open Drawer Lantern

set_option backward.isDefEq.respectTransparency.types false in
lemma Tailor.Ready.matinee (w : f.Ready T E s) {d : Console U B} (b : d.Broadcasting E T s) :
    Matinee (f.wear d E) E := by

  apply matinee_of_lines (w.valid b) (w.toPaidUp.tight b) b.nonempty
  intro t A z u p hp e
  let X := o.grid.part t A
  have g z := b.line (o := o) w.on X z hp 1 zero_le_one
  simp only [one_mul, one_dilate] at g
  let ch := b.channel hp e
  apply ch.square ((g z).seen e) ((g u).seen e)
  rw [← o.rate_part]
  exact (red_square U p _ (c.tendsto_inertia w.on X) z u).mono_left ch.sky

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

