module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.NearbyMarking
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.AffineCharts
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Maxima
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Affording evaluation

Credits as throughout and in particular FlagGeneration.GrowthBounds and FlagGeneration.GeometricDetection.Window
(evaluation by induction, BoundedGenerators.rep).
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open FlagGeneration.GrowthBounds

omit [FiniteDimensional ℚ E] in
lemma coord_le_mass (B : BoundaryPair E ι) (x) : ‖x‖ ≤ mass B x :=
  (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg _)))

omit [FiniteDimensional ℚ E] in
lemma inv_le_mass (B : BoundaryPair E ι) (x) : ‖B.eval x‖⁻¹ ≤ mass B x :=
  le_add_of_nonneg_left (by positivity)

variable {s t : GrowthTerm}

lemma afford_eval_const (a : B.A) : BoundExists fun u =>
    ∀ {r} {x : B.H.Pt}, WithinBound r (mass B (B.coord x)) s → WithinBound r (x a) u := by
  induction a using B.induction with
  | base k =>
    start_ticket; intro r x _
    rw [Sol.commutes]
    exact .fixed
  | X i =>
    start_ticket; intro r x hx
    exact hx.of_norm_le ((norm_le_pi_norm (B.coord x) i).trans (coord_le_mass B _))
  | add _ _ f g =>
    start_ticket; intro r x hx
    rw [_root_.map_add]
    exact (f.pay hx).add (g.pay hx)
  | mul _ _ f g =>
    start_ticket; intro r x hx
    rw [_root_.map_mul]
    exact (f.pay hx).mul (g.pay hx)
  | inv =>
    start_ticket; intro r x hx
    rw [B.apply_inv]
    exact hx.of_norm_le (by rw [norm_inv]; exact inv_le_mass B _)

lemma afford_eval (B : BoundaryPair E ι) : BoundExists fun u =>
    ∀ {r} {x : B.H.Pt} {a : B.A}, WithinBound r (mass B (B.coord x)) s →
      WithinBound r a t → WithinBound r (x a) u := by
  obtain ⟨_,y,f,hf,h⟩ := BoundedGenerators.rep (A := B.A)
  start_ticket
  intro r x a hx ha
  rw [← h a]
  change WithinBound _ (x.toRingHom.toRatAlgHom.comp (MvPolynomial.aeval y) (f a)) _
  rw [MvPolynomial.comp_aeval]
  exact WithinBound.aevalPaid.pay (hf.run ha)
    (WithinBound.piGather (t := fun i => (afford_eval_const (s := s) (y i)).bill)
      (fun i => (afford_eval_const (y i)).pay hx))

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
