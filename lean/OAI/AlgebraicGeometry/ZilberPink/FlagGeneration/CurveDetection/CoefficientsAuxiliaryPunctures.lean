module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsFactors
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsCoefficients
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineLimits
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Meridian
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsVerticalLoops

/-!
# Puncture tests for side coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

variable {P : Plain E (Option (J ι))} {b c : ℚ}

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}

variable {A : EvaluationMaps D H} {n : Type} [DecidableEq n] [Fintype n] {N : ℕ}

open LogLattice Filter _root_.Topology

lemma continuous_gradeUnit (d : n → ℤ) :
    Continuous (gradeUnit d : ℂˣ →* GL n ℂ) := by
  have h : Continuous (fun x : ℂˣ => (gradeUnit d x).val) := by
    simp only [gradeUnit_val]
    apply continuous_matrix
    intro i j
    by_cases e : i = j
    · subst j; simp only [diagonal_apply_eq]
      exact Units.continuous_val.comp (continuous_id'.zpow _)
    · simp [e]; exact continuous_const
  apply Units.continuous_iff.mpr
  exact ⟨h,(h.comp continuous_inv).congr fun x => congrArg Units.val (map_inv _ _)⟩

lemma gauge_limit {X : Type} {l : Filter X} {f : X → ℂˣ}
    (h : Tendsto (fun x => (f x).val) l (𝓝 1)) :
    Tendsto (fun x => LegendreFamily.gauge (f x)) l (𝓝 1) := by
  have k : Tendsto f l (𝓝 1) := by
    apply Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff.mpr
    exact h
  rw [← map_one LegendreFamily.gauge]
  exact ((continuous_gradeUnit _).tendsto 1).comp k

lemma size_eq (u : ℂˣ) :
    gradeUnit size u⁻¹ = LegendreFamily.gauge (u^2) := by
  apply Units.ext
  rw [LegendreFamily.gauge,gradeUnit_val,gradeUnit_val]
  congr 1
  funext i
  fin_cases i <;> simp [size]

private lemma side_aux (A : EvaluationMaps D H) (i : Bool)
    {p : P.H.Pt} (s : D.out.total.H.Mark) (z)
    (e : D.out.base.pt (D.out.total.H.loc s) = p) (h : D.out.total.H.eval s D.out.z = z) :
    (A.yVal s).val = (1 + z)^2 ∧
      LegendreFamily.coord ((pass (A.sideOut i)).lift s) =
        (2 * (1+z)^2 + P.coord p (some (ti i)) * z) / (1+z)^2 := by
  have t := (A.yVal_val s).trans (by rw [h])
  have d : (1+z)^2 ≠ 0 := t ▸ (A.yVal s).ne_zero
  refine ⟨t,?_⟩
  change (LegendreFamily.line E).coord ((LegendreFamily.line E).H.loc _) () = _
  rw [(pass (A.sideOut i)).loc_lift]
  change (LegendreFamily.line E).coord ((A.sideOut i).pt _) () = _
  rw [A.sideOut_pt,e,show D.out.total.H.loc s _ = _ from h,
    add_div,mul_div_cancel_right₀ _ d]
  rfl

lemma CoefficientFactors.side_test (C : CoefficientFactors A n N) (i) (p : P.H.Pt) :
    Test D.out (C.side i) 1 size p where
  clean z h := by simp at h
  other z _ _ a M m e := by
    let y := fun t => (1 + (z+t))^2
    have ay : AnalyticAt ℂ y 0 :=
      (analyticAt_const.add (analyticAt_const.add analyticAt_id)).pow _
    let x := fun t => 2 * y t + P.coord p (some (ti i)) * (z+t)
    have ax : AnalyticAt ℂ x 0 :=
      (analyticAt_const.mul ay).add (analyticAt_const.mul (analyticAt_const.add analyticAt_id))
    have ne : x 0 ≠ 0 ∨ y 0 ≠ 0 := by
      refine or_iff_not_imp_right.mpr fun s => ?_
      rw [not_ne_iff] at s
      have : z ≠ 0 := by rintro rfl; norm_num [y] at s
      unfold x
      rw [s,mul_zero,zero_add,add_zero]
      exact mul_ne_zero (H.tne p i) this
    simp only [C.side_P]
    exact C.aux.growth _ x y _
      (meridian_pass (V := C.bolt.toArithmeticSystem) (pass (A.sideOut i)) m).cont
      ax ay ne (e.mono fun t ht => side_aux A i _ _ ht.1 ht.2)
  infinity a M m e := by
    obtain ⟨rfl,g⟩ := ordinary_pass (pass (A.sideOut i)) C.aux.good m
      ((A.side_far p i).comp (D.over_infty e))
    have h : Tendsto (fun z => (A.yVal (a z) * qUnit z ^ 2).val) high (𝓝 1) := by
      have f := ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_q).const_add 1).pow 2
      rw [add_zero,one_pow] at f
      refine f.congr' (e.mono fun z hz => ?_)
      dsimp only
      rw [Units.val_mul,A.yVal_val,hz.2,Units.val_pow_eq_pow_val,← mul_pow]
      change (1+q z)^2 = ((1 + (q z)⁻¹) * q z)^2
      rw [add_mul,inv_mul_cancel₀ (q_ne z),one_mul,add_comm]
    simp only [C.side_P,size_eq,mul_assoc,← map_mul]
    exact ⟨trivial,g.mul (Polylog.of_tendsto (gauge_limit (h.mono_left imray_le_high)))⟩
