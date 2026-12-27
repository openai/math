module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BasicImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

/-!
# Orbit estimates for narrow supports

For the cost calculation on plates.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau

open P2 Displacement Guard MeasureTheory
open scoped ENNReal
variable {F : Level} (w : FPlace F) {f g : Profile}

lemma measurable_potential (F : Level) (v : Place F) (f : Profile) :
    Measurable (potential F v f) := by
  unfold potential
  apply TimeType.measurable_R.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((f.measurable_down F).comp measurable_mul).stronglyMeasurable

open Rx

private lemma cap_le_potential (v : Place F)
    (fg : 0 ≤ f) (fk : f.Compact) {x : F.Time}
    (hx : f.down F x = 0) (y : F.Time) :
    finiteSum w v (orbit w x) (ofSeam f) (some x) (some y) ≤
      ENNReal.ofReal (potential F (.finite w) f x) := by
  rw [ofReal_potential_finite w fg fk hx, finiteSum_eq]
  simp
  exact ENNReal.tsum_le_tsum fun i => mul_le_mul_right (min_le_right ..) _

lemma cost_pair {C : ℝ}
    (fp : 0 ≤ f) (gp : 0 ≤ g) (fk : f.Compact) (gk : g.Compact)
    (dis : ∀ x, f.down F x * g.down F x = 0)
    (h : ∀ x y, 0 < f.down F x → 0 < g.down F y →
      potential F (.finite w) f y + potential F (.finite w) g x ≤ C) :
    cost F (.finite w) (ofSeam f) (ofSeam g) ≤ ENNReal.ofReal C := by
  apply cost_fin_seams_le
  intro x y oxy hx hy
  rw [finiteSum_add _ _ _ ((ofSeam_nonneg f).mpr fp) ((ofSeam_nonneg g).mpr gp)]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (h _ _ hx hy))
  have P {a : Profile} (ha : 0 ≤ a) (z) : 0 ≤ potential F (.finite w) a z :=
    mul_nonneg z.R_pos.le (integral_nonneg fun _ => ha _)
  rw [ENNReal.ofReal_add (P fp _) (P gp _)]
  apply add_le_add
  · rw [finiteSum_comm, oxy.orbit_eq]
    exact cap_le_potential w _ fp fk ((mul_eq_zero.mp (dis y)).resolve_right hy.ne') x
  · exact cap_le_potential w _ gp gk ((mul_eq_zero.mp (dis x)).resolve_left hx.ne') y

open Common

lemma narrow_orbit {x : F.Time}
    (hn : ∀ y, f.down F y ≠ 0 → |y.t - x.t| < period w) :
    (∑' y : orbit w x, (y : F.Time).R * f.down F y) =
    index w * x.R * (Law.subgroup (w.inertiaOver ℚ)).expect
      (fun g => f.down F (x * ⟨0,g⟩)) := by
  classical
  let embed (g : w.inertiaOver ℚ) : orbit w x :=
    ⟨x * ⟨0,g⟩, (sameOrbit_iff_of_eq (by simp)).mpr (by simp)⟩
  have inj : Function.Injective embed := by
    intro a b e
    exact Subtype.ext (congrArg TimeType.g (mul_left_cancel (congrArg Subtype.val e)))
  rw [← inj.tsum_eq]
  · rw [tsum_fintype, Law.expect_subgroup]
    change _ = _ * ((index w : ℝ)⁻¹ * _)
    rw [mul_comm _ x.R, mul_assoc, mul_inv_cancel_left₀ (by exact_mod_cast (index_pos w).ne'),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => congrArg₂ _ ?_ rfl
    simp [TimeType.R, embed]
  · rintro ⟨y, (hy : SameOrbit w x y)⟩ h
    change y.R * f.down F y ≠ 0 at h
    have et := hy.t_eq (hn y (right_ne_zero_of_mul h))
    refine ⟨⟨_, (sameOrbit_iff_of_eq et).mp hy⟩, Subtype.ext ?_⟩
    ext <;> simp [embed, et]

lemma narrow_potential {x : F.Time}
    (hn : ∀ y, f.down F y ≠ 0 → |y.t - x.t| < period w) (hx : f.down F x = 0) :
    potential F (.finite w) f x =
    period w * x.R * ∑ g : F.G, Herbrand.mass (w.upper ℚ) g *
      f.down F (x * ⟨0,g⟩) := by
  let H (y : F.Time) := f.down F (x * y)
  have hh {y} (ne : H y ≠ 0) : |y.t| < period w := by simpa using hn _ ne
  have hi : Integrable H (Measure.sum (atomBand w)) := by
    change Integrable H (gamma F (.finite w))
    let s : Set F.Time := TimeType.t ⁻¹' Set.Icc (-period w) (period w)
    have ks : IsCompact s := TimeType.isCompact_preimage_t isCompact_Icc
    obtain ⟨C,hC⟩ := f.bounded
    refine ((integrable_indicator_iff ks.measurableSet).mpr
      (integrableOn_const (gamma_finite_lt_top w ks).ne) :
      Integrable (s.indicator (fun _ => C)) _).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((f.measurable_down F).comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    · by_cases hy : y ∈ s
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]; exact hC _
      · have : H y = 0 := by_contra fun ne => hy (abs_le.mp (hh ne).le)
        simp [this, hy]
  have eq (j) : (∫ y, H y ∂atomBand w j) =
      ∑ g : F.G, Displacement.weight w j g * H (atom w j g) := by
    have hi' := hi.mono_measure (Measure.le_sum _ j)
    unfold atomBand at *
    rw [integral_sum_measure hi', tsum_fintype]
    simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    simp_rw [ENNReal.toReal_ofReal (Displacement.weight_nonneg ..)]
  change x.R * (∫ y, H y ∂Measure.sum (atomBand w)) = _
  rw [integral_sum_measure hi, tsum_eq_single 0]
  · rw [eq, mul_comm (period w), mul_assoc, Finset.mul_sum _ _ (period w)]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have e : atom w 0 g = ⟨0,g⟩ := by simp [atom]
    rw [← e]
    change _ = _ * (_ * H _)
    by_cases hg : g = 1
    · simp [hg, H, hx]
    rw [← mul_assoc, Displacement.weight, _root_.ite_eq_left rfl, _root_.ite_eq_right hg]
    rfl
  · intro j jne
    rw [eq]
    have hj : 1 ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs jne
    apply Finset.sum_eq_zero
    intro g _
    suffices H (atom w j g) = 0 by rw [this, mul_zero]
    by_contra h
    have : |(j : ℝ) * period w| < period w := hh h
    rw [abs_mul, abs_of_pos (period_pos w)] at this
    exact this.not_ge (le_mul_of_one_le_left (period_pos w).le hj)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau
