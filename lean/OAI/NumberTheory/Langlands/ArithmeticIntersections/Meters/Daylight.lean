module

public import OAI.NumberTheory.Langlands.CAT0Line
public import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Casting
public import OAI.NumberTheory.Langlands.LMS.Rail
public import OAI.NumberTheory.Langlands.IsGeoLine.ParallelTest

/-!
# The metric voice of a node run
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open scoped NNReal

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
variable {σ : Script K} {p : Nat.Primes} {T : LMS C} {F : SGFun K.groupoid (Row.core C)}
variable {P : Casting σ p T F} {r : Lab K → ℝ} {k : ℝ}

/-- Daylight criterion. Will hold at both each sector sample and the aggregate. -/
structure Daylight (P : Casting σ p T F) (r : Lab K → ℝ) (k : ℝ) : Prop where
  good : P.GoodAt r k .always
  rail : T.Rail F P.anchor
  speed (A) : dist (P.anchor A 1) 0 ^ 2 = k * r A
  shot (i) (h h' : ℝ≥0) :
    dist (P.shot i h) (P.shot i h') ^ 2 = k * σ.shots.mass i * (h - (h' : ℝ))^2

namespace Daylight

variable {A : Lab K}

structure Offset (P : Casting σ p T F) {A : Lab K} (x : T (F.row A)) (q l : ℝ) : Prop where
  norm : dist x 0 ^ 2 = q
  parallel : GeoParallel (P.anchor A) x
  length : (titsEnd (P.anchor A)).busemann 0 x = -l

variable (d : Daylight P r k)
include d

lemma offset (x : T (F.row A)) (q l : ℝ)
    (h : ∀ z, dist x (P.anchor A z) ^ 2 = q - 2*z*l + z^2 * (k * r A)) :
    Offset P x q l := by
  have h0 := h 0

  have line := d.rail.line A
  have g : GeoParallel (P.anchor A) x := by
    rw [line.parallel_test]
    intro z
    rw [h, h, h, d.rail.zero, d.speed]
    ring
  rw [d.rail.zero] at h0
  refine ⟨by simpa using h0,g,?_⟩
  have e := line.dist_slide_sq (line.parallel 0) g 1
  rw [line.slide_line, zero_add, d.rail.zero, d.speed, dist_comm _ x, h,
    dist_comm 0 x, h0] at e
  linear_combination -e/2

lemma sample (i) :
    Offset P (P.sample i) (k * σ.samples.sq i) (k * σ.samples.lon i) := by
  apply d.offset
  intro z
  exact (d.good (.sample i z)).trans (by ring)

lemma position (i) (h : ℝ≥0) :
    Offset P (P.shot i h) (k * σ.shots.mass i * h^2) (k * σ.shots.mass i * h) := by
  apply d.offset
  intro z
  exact (d.good (.shot i h z)).trans (by ring)

lemma energy {x y : T (F.row A)} {q q' l l'}
    (hx : Offset P x q l) (hy : Offset P y q' l') (z z' : ℝ) :
    dist (slide (P.anchor A) x z) (slide (P.anchor A) y z') ^ 2 =
      dist x y ^ 2 + 2 * (z-z') * (l-l') + (z-z')^2 * (k * r A) := by
  have h := (titsEnd (P.anchor A)).busemann_add 0 x y
  rw [hx.length, hy.length] at h
  have e : (titsEnd (P.anchor A)).busemann x y = l-l' := by linarith
  rw [(d.rail.line A).dist_slide_slide_sq hx.parallel hy.parallel, e,
    d.rail.zero, d.speed]


/-- Both shot-energy formulas. -/
theorem shot_energy (i) (h h' : ℝ≥0) (z z' : ℝ) :
    dist (slide (P.anchor _) (P.shot i h) z) (slide (P.anchor _) (P.shot i h') z') ^ 2 =
      k * ((r (σ.shots.lab i) - σ.shots.mass i)*(z-z')^2 +
        σ.shots.mass i*(z+h-z'-h')^2) := by
  rw [d.energy (d.position i h) (d.position i h'), d.shot]
  ring

end Daylight
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

