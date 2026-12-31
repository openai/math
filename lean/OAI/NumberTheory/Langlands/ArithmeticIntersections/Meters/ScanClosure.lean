module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ScanAPI
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.ScanGeometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Echo
import OAI.NumberTheory.Langlands.ChainSubgaussian
import OAI.NumberTheory.Langlands.LMS.GaussMix

/-!
# Gaussian displacement via a dyadic chain of belts

This closes the scan API. The paired curve hypotheses together give
a subgaussian MGF. Repeated halving of the belt gives a chain of
square roots of the displacement law. Indeed the curves continue to
hold after changing rates (with the evident change in energy). So
the remainder of rate zero contributes Dirac at zero and the other
two identical pieces give identical laws. Thus the dyadic Gaussian
criterion applies.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand

open Geometry.Langlands

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Patchwork Filter Epoch ProbabilityTheory _root_.MeasureTheory
open scoped Ac Topology

variable {p : ℕ} [Fact p.Prime] {N D : Type} [Finite D] {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C] {L : LabelCat C (Shelf D)} [L.Law]
variable {w : Stand L r}

omit [Finite D] in
lemma subgaussian {k : w.film.price.Recovery} {A : Row L.cat}
    {x y : w.film.charts A} {v : NNReal}
    (h : ∀ J, 0 < J → w.film.price.Q x y J = Real.exp (v / (2 * J ^ 2) : ℝ))
    (h' : ∀ J, 0 < J → w.film.price.Q y x J = Real.exp (v / (2 * J ^ 2) : ℝ)) :
    HasSubgaussianMGF id v (displacement (k.map x) (k.map y)) := by
  let B (a b : w.film.charts A) (t : ℝ) :=
    Integrable (fun z => Real.exp (t * z)) (displacement (k.map a) (k.map b)) ∧
      ∫ z, Real.exp (t * z) ∂displacement (k.map a) (k.map b) ≤ Real.exp (v * t ^ 2 / 2)
  have pos (a b : w.film.charts A)
      (hab : ∀ J, 0 < J → w.film.price.Q b a J = Real.exp (v / (2 * J ^ 2) : ℝ))
      (t : ℝ) (ht : 0 < t) : B a b t := by
    have c := k.exp_bound b a (inv_pos.mpr ht)
    rw [hab _ (inv_pos.mpr ht), show (v : ℝ) / (2 * t⁻¹ ^ 2) = v * t^2 / 2 by field_simp] at c
    simpa only [div_inv_eq_mul, mul_comm _ t] using c
  suffices h : ∀ t, B x y t from ⟨fun t => (h t).1, fun t => (h t).2⟩
  intro t
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · exact pos x y h' t ht
  · simp [B]
  · have c := pos y x h (-t) (neg_pos.mpr ht)
    unfold B at c
    rw [← map_neg_displacement, integral_map measurable_neg.aemeasurable
      (by fun_prop), integrable_map_measure (by fun_prop) measurable_neg.aemeasurable] at c
    simpa [Function.comp_def] using c

namespace Prepared

open MeasureTheory.Langlands

variable {k : w.film.price.Recovery} (z : Prepared k)
open scoped SG
include z

lemma prod_law (S T : Shelf D)
    {x x' : r.Clip S.flat} {y y' : r.Clip T.flat}
    (hx : r.Tame norming x) (hy : r.Tame norming y)
    (hx' : r.Tame norming x') (hy' : r.Tame norming y') :
    displacement (w.mark k (S ⋄₉ T) (bothClip x y)) (w.mark k (S ⋄₉ T) (bothClip x' y')) =
      displacement (w.mark k S x) (w.mark k S x') ∗
      displacement (w.mark k T y) (w.mark k T y') := by
  rw [← z.prod S T hx hy, ← z.prod S T hx' hy', k.S.displ_act, k.convolution]

variable (X : Lab finiteKit)
variable {x y : D → r.Clip (fun _ => X)} {v : D → ℝ}
variable (hx : ∀ d, r.Tame (fun _ => 1) (x d)) (hy : ∀ d, r.Tame (fun _ => 1) (y d))
variable (h : ∀ d, r.Curve (fun _ => 1) (x d) (y d) (v d))
include hx hy h

lemma gaussian (A : Belt D) (h' : ∀ d, r.Curve (fun _ => 1) (y d) (x d) (v d)) :
    let a := w.mark k (A.register X) (belt A X x)
    let b := w.mark k (A.register X) (belt A X y)
    displacement a b = gaussianReal 0 (dist a b ^ 2).toNNReal := by
  let μ (B : Belt D) := displacement (w.mark k (B.register X) (belt B X x))
    (w.mark k (B.register X) (belt B X y))
  have tx B := Tame.belt B X hx
  have ty B := Tame.belt B X hy
  have step P : ∃ B, μ P = μ B ∗ μ B := by
    obtain ⟨B, R, h0, g, eg⟩ := belt_half (r := r) P X
    have d := z.dist_sq (L.sensorRow _) (tx R) (ty R) (Curve.belt R X h)
    simp [h0] at d
    have rest : displacement (w.mark k (R.register X) (belt R X x))
        (w.mark k (R.register X) (belt R X y)) = Measure.dirac 0 := by
      rw [mark, mark, d, displacement_self, k.S.mass, ENNReal.ofReal_one, one_smul]
    use B
    unfold μ
    rw [← z.gate g (((tx B).pair (tx B)).pair (tx R)) (tx P) (eg x),
      ← z.gate g (((ty B).pair (ty B)).pair (ty R)) (ty P) (eg y), k.S.displ_act,
      z.prod_law _ _ ((tx B).pair (tx B)) (tx R) ((ty B).pair (ty B)) (ty R),
      z.prod_law _ _ (tx B) (tx B) (ty B) (ty B)]
    rw [rest, Measure.conv_dirac_zero]
  choose next e using step
  have chain : SquareChain (fun n => μ (next^[n] A)) := fun n => by
    dsimp only
    have (B : Belt D) : IsFiniteMeasure (μ B) := by unfold μ; infer_instance
    rw [convOrZero_eq_conv, Function.iterate_succ_apply']
    exact e _

  intro a b
  have c := z.dist_sq (L.sensorRow _) (tx A) (ty A) (Curve.belt A X h)
  change dist a b ^ 2 = _ at c
  have sg : HasSubgaussianMGF id (dist a b ^ 2).toNNReal (displacement a b) := by
    apply subgaussian
    · intro J hJ
      rw [z.valid.bound _ (tx A) (ty A) (Curve.belt A X h) J hJ, ← c,
        Real.coe_toNNReal _ (sq_nonneg _)]
    · intro J hJ
      rw [z.valid.bound _ (ty A) (tx A) (Curve.belt A X h') J hJ, ← c,
        Real.coe_toNNReal _ (sq_nonneg _)]
  have prob P : IsProbabilityMeasure (μ P) := by
    rw [isProbabilityMeasure_iff, ← ENNReal.toReal_eq_one_iff, ← measureReal_def]
    simp [μ]
  have g : IsGaussian (displacement a b) :=
    chain.gaussian_of_subgaussian (fun _ => prob _) sg 0
  refine (g.eq_gaussianReal _).trans ?_
  have m : ∫ t, id t ∂displacement a b = 0 := by
    rw [show id = (fun x : ℝ => x) from rfl, integral_displacement]
    unfold a b mark
    rw [z.rank _ (ty A), z.rank _ (tx A), sub_self]
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable m, m, dist_eq_d₂]
  simp only [id_eq, integral_sq_displacement]

end Prepared

lemma Prepared.scans {k : w.film.price.Recovery} (h : Prepared k) : w.Scans k where
  admissible A := h.valid.slate A
  bound A := h.valid.bound A
  blank := fun A => h.blank A
  rank A := h.rank A
  dist_sq A := h.dist_sq A
  prod := h.prod
  gate := h.gate
  hearth := h.hearth
  gauss B X _ _ _ hx hy p q := h.gaussian X hx hy p B q

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

public theorem scanAPI : ScanAPI where
  scans tame _ valid lawful res k :=
    (show Stand.Prepared k from ⟨tame, valid, lawful, res⟩).scans

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
