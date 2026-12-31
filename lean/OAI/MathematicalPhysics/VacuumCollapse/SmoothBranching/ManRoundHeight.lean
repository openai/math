module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Sphere area by height

Zone formula in dimension three: height and transverse direction are
independent and the height marginal is uniform. Also record a related
quadratic map (a doubled angle) with its Jacobian on a hemisphere.
`graph` gives disk coordinates for the top hemisphere.
And `integral_skew`: a rotation derivative integrates to zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

namespace Round

open MeasureTheory Set Filter Real
open scoped ENNReal

/-!
In axial/transverse-radius coordinates `(t,p)`, change variables
to radius and height fraction `(r, h)`. Thus `r^2 dr dh = p dt dp`:
at fixed t we have `p dp = r dr`, at fixed r we have `dt = r dh`.
-/

def cylindrical (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * x.2, x.1 * √(1 - x.2 ^ 2))

lemma cyl_meas : Measurable cylindrical := by
  unfold cylindrical
  fun_prop

lemma pos (t r : ℝ) (h : |t| < r) : 0 < r ^ 2 - t ^ 2 := by
  rw [sub_pos, ← sq_abs t]
  exact pow_lt_pow_left₀ h (abs_nonneg _) (by decide)

lemma radial_slice (t : ℝ) (g : ℝ → ℝ≥0∞) (mg : Measurable g) :
    ∫⁻ p, g p ∂radialLaw 2 =
      ∫⁻ r in Ioi |t|, ENNReal.ofReal r * g √(r ^ 2 - t ^ 2) := by
  let f (r : ℝ) := √(r ^ 2 - t ^ 2)
  have pf r (hr : r ∈ Ioi |t|) : 0 < f r := sqrt_pos.2 (pos _ _ hr)
  have image : f '' Ioi |t| = Ioi 0 := by
    refine Subset.antisymm (image_subset_iff.mpr fun r hr ↦ pf r hr) ?_
    intro p (hp : 0 < p)
    refine ⟨√(t ^ 2 + p ^ 2), ?_, ?_⟩
    · rw [mem_Ioi, ← sqrt_sq_eq_abs]
      exact sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
    · dsimp [f]
      rw [sq_sqrt (by positivity), add_sub_cancel_left, sqrt_sq hp.le]
  have d (r) (hr : r ∈ Ioi |t|) : HasDerivWithinAt f (r / f r) (Ioi |t|) r := by
    have base : HasDerivAt (fun r : ℝ ↦ r ^ 2 - t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).sub_const (t ^ 2)
    rw [← mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num)]
    exact (base.sqrt (pos _ _ hr).ne').hasDerivWithinAt
  have mono : MonotoneOn f (Ioi |t|) := fun x hx y _ h ↦
    sqrt_le_sqrt (sub_le_sub
      (pow_le_pow_left₀ ((abs_nonneg _).trans (le_of_lt hx)) h _) le_rfl)
  rw [radialLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mg,
    ← image, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi d mono]
  refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
  have rp : 0 < r := (abs_nonneg _).trans_lt hr
  simp only [Pi.mul_apply]
  rw [show 2 - (1 : ℕ) = 1 from rfl, pow_one, ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg rp.le (pf _ hr).le),
    div_mul_cancel₀ _ (pf _ hr).ne']

lemma height_slice (r : ℝ) (hr : 0 < r)
    (g : ℝ × ℝ → ℝ≥0∞) (mg : Measurable g) :
    (∫⁻ t in Ioo (-r) r, ENNReal.ofReal r * g (t, √(r ^ 2 - t ^ 2))) =
      ENNReal.ofReal (r ^ 2) * ∫⁻ h in Ioo (-1) 1, g (cylindrical (r, h)) := by
  have image : (r * ·) '' Ioo (-1) 1 = Ioo (-r) r := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using And.intro (mul_lt_mul_of_pos_left hx.1 hr)
        (mul_lt_mul_of_pos_left hx.2 hr)
    · intro ht
      exact ⟨t / r, ⟨(lt_div_iff₀ hr).mpr (by simpa using ht.1),
        (div_lt_iff₀ hr).mpr (by simpa using ht.2)⟩, mul_div_cancel₀ _ hr.ne'⟩
  have d h (_ : h ∈ Ioo (-1) 1) : HasDerivWithinAt (r * ·) r (Ioo (-1) 1) h := by
    simpa using ((hasDerivAt_id' h).const_mul r).hasDerivWithinAt (s := Ioo (-1) 1)
  rw [← image, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo d
      (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hr.le),
    ← lintegral_const_mul _ (show Measurable (fun h ↦ g (cylindrical (r, h))) from
      mg.comp (cyl_meas.comp (measurable_const.prodMk measurable_id)))]
  refine lintegral_congr fun h ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← sq,
    show r ^ 2 - (r * h) ^ 2 = r ^ 2 * (1 - h ^ 2) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq hr.le]
  rfl

lemma reorder (G : ℝ → ℝ → ℝ≥0∞) (m : Measurable (Function.uncurry G)) :
    (∫⁻ t : ℝ, ∫⁻ r in Ioi |t|, G t r) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ t in Ioo (-r) r, G t r := by
  let F : ℝ × ℝ → ℝ≥0∞ := {x | |x.1| < x.2}.indicator (Function.uncurry G)
  have mt : Measurable F :=
    m.indicator (measurableSet_lt continuous_fst.abs.measurable measurable_snd)
  have row (t) : (∫⁻ r in Ioi |t|, G t r) = ∫⁻ r in Ioi (0 : ℝ), F (t, r) := by
    change _ = ∫⁻ r in Ioi (0 : ℝ), (Ioi |t|).indicator (G t) r
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (abs_nonneg _))]
  have col r : (∫⁻ t in Ioo (-r) r, G t r) = ∫⁻ t, F (t, r) := by
    rw [show Ioo (-r) r = {t | |t| < r} from Set.ext fun _ ↦ abs_lt.symm,
      ← lintegral_indicator (show MeasurableSet {t | |t| < r} from
        measurableSet_lt continuous_id.abs.measurable measurable_const)]
    rfl
  simp_rw [row, col]
  exact lintegral_lintegral_swap mt.aemeasurable

lemma cylinder_lintegral (g : ℝ × ℝ → ℝ≥0∞) (mg : Measurable g) :
    (∫⁻ x, g x ∂volume.prod (radialLaw 2)) =
      ∫⁻ y, g (cylindrical y)
        ∂(radialLaw 3).prod (volume.restrict (Ioo (-1) 1)) := by
  have m : Measurable (fun y ↦ g (cylindrical y)) := mg.comp cyl_meas
  rw [lintegral_prod _ mg.aemeasurable, lintegral_prod _ m.aemeasurable]
  refine (lintegral_congr (fun t ↦ radial_slice t (fun p ↦ g (t, p))
    (mg.comp (measurable_const.prodMk measurable_id)))).trans ?_
  rw [reorder _ (by unfold Function.uncurry; fun_prop),
    radialLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      m.lintegral_prod_right']
  exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
    height_slice r hr g mg)

lemma by_tests {X} [MeasurableSpace X] {μ ν : Measure X}
    (h : ∀ g : X → ℝ≥0∞, Measurable g → (∫⁻ x, g x ∂μ) = ∫⁻ x, g x ∂ν) : μ = ν :=
  Measure.ext fun s hs ↦ by
    rw [← lintegral_indicator_one hs, h (s.indicator 1) (measurable_const.indicator hs),
      lintegral_indicator_one hs]

lemma cylinder :
    MeasurePreserving cylindrical ((radialLaw 3).prod (volume.restrict (Ioo (-1) 1)))
      (volume.prod (radialLaw 2)) :=
  ⟨cyl_meas, by_tests fun g mg ↦ (lintegral_map mg cyl_meas).trans
    (cylinder_lintegral g mg).symm⟩

lemma combine :
    MeasurePreserving (fun x : ℝ × V 2 ↦ (Fin.cons x.1 x.2 : V 3))
      (volume.prod volume) volume := by
  convert! (volume_preserving_piFinSuccAbove (fun _ : Fin (2 + 1) ↦ ℝ) 0).symm _ using 1
  ext ⟨t, v⟩ i
  fin_cases i <;> rfl

/-- Reconstruct from height along coordinate 0 and transverse direction. -/
@[expose] public def zoneMap (x : ℝ × V 2) : V 3 :=
  Fin.cons x.1 (√(1 - x.1 ^ 2) • x.2)

local notation "Z" => Measure.prod (Measure.restrict volume (Ioo (-1 : ℝ) 1)) (roundArea 2)

public lemma zone_cts : Continuous zoneMap := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.cases <;> simp [zoneMap]
  all_goals fun_prop

lemma zone_meas : Measurable zoneMap := zone_cts.measurable

public lemma zoneMap_unit {h} (hh : h ∈ Icc (-1 : ℝ) 1) {v : V 2} (hv : rad v = 1) :
    rad (zoneMap (h, v)) = 1 := by
  have hh' : 0 ≤ 1 - h ^ 2 := by
    simpa using sub_nonneg.mpr (sq_le_sq.mpr
      (show |h| ≤ |(1 : ℝ)| from (abs_le.mpr hh).trans (le_abs_self _)))
  rw [rad_eq_one, zoneMap, dotProduct, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  change _ + (_ • v) ⬝ᵥ (_ • v) = _
  rw [smul_dotProduct, dotProduct_smul, rad_eq_one.mp hv, smul_eq_mul, smul_eq_mul, mul_one,
    mul_self_sqrt hh']
  ring

lemma zone_polar :
    MeasurePreserving (fun x ↦ x.1 • zoneMap x.2) ((radialLaw 3).prod Z) volume := by
  convert combine.comp (((MeasurePreserving.id _).prod polar).comp
    ((measurePreserving_prodAssoc _ _ _).comp
      ((cylinder.prod (.id _)).comp ((measurePreserving_prodAssoc _ _ _).symm _)))) using 1
  ext ⟨r, h, v⟩ i
  change (r • zoneMap (h, v)) i = (Fin.cons (r * h) ((r * √(1 - h ^ 2)) • v) : V 3) i
  cases i using Fin.cases <;> simp [zoneMap, mul_assoc]

lemma zone_unit_ae : ∀ᵐ x ∂Z, rad (zoneMap x) = 1 := by
  filter_upwards [
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo),
    Measure.quasiMeasurePreserving_snd.ae ae_unit] with x hx hv
    using zoneMap_unit (Ioo_subset_Icc_self hx) hv

/-- Zone formula. -/
public lemma zone : MeasurePreserving zoneMap Z (roundArea 3) := by
  refine ⟨zone_meas, Measure.ext fun s ms ↦ ?_⟩
  rw [Measure.map_apply zone_meas ms]
  have eq := (split.comp zone_polar).measure_preimage
    ((measurableSet_Iio (a := (1 : ℝ))).prod ms).nullMeasurableSet
  rw [Measure.prod_prod] at eq
  have mass := radial_Iio (n := 3) zero_le_one
  have lo : radialLaw 3 (Iio 1) ≠ 0 := by rw [mass]; positivity
  have hi : radialLaw 3 (Iio 1) ≠ ∞ := by rw [mass]; exact ENNReal.ofReal_ne_top
  rw [← ENNReal.mul_right_inj lo hi, ← eq, ← Measure.prod_prod]
  apply measure_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae radial_ae,
    Measure.quasiMeasurePreserving_snd.ae zone_unit_ae] with x hr hu
  rw [eq_iff_iff]
  change _ ↔ (rad (x.1 • zoneMap x.2), dir (x.1 • zoneMap x.2)) ∈ Iio 1 ×ˢ s
  rw [rad_smul, abs_of_pos hr,
    hu, mul_one, dir_smul hr, dir_eq hu]
  rfl

/-- Orthogonal transitivity on unit vectors (Householder). -/
public lemma orthogonal_between {n} {x y : V n} (hx : rad x = 1) (hy : rad y = 1) :
    ∃ L : V n →ₗ[ℝ] V n, L x = y ∧ ∀ a b, L a ⬝ᵥ L b = a ⬝ᵥ b := by
  by_cases he : x = y
  · exact ⟨.id, he, fun _ _ ↦ rfl⟩
  let v := x - y
  have hv : (v ⬝ᵥ v) ≠ 0 := by
    rw [← rad_sq]
    exact pow_ne_zero _ (rad_eq_zero.not.mpr (sub_ne_zero.mpr he))
  let L : V n →ₗ[ℝ] V n := {
    toFun := fun a ↦ a - (2 * (v ⬝ᵥ a) / (v ⬝ᵥ v)) • v
    map_add' := by
      intro a b
      rw [dotProduct_add, mul_add, add_div, add_smul]
      abel
    map_smul' := by
      intro c a
      rw [dotProduct_smul, smul_eq_mul, RingHom.id_apply, smul_sub c, smul_smul,
        mul_left_comm 2 c, mul_div_assoc]
  }
  refine ⟨L, ?_, ?_⟩
  · have eq : 2 * (v ⬝ᵥ x) = v ⬝ᵥ v := by
      simp only [v, sub_dotProduct, dotProduct_sub, rad_eq_one.mp hx, rad_eq_one.mp hy,
        dotProduct_comm y x]
      ring
    change x - _ • v = y
    rw [eq, div_self hv, one_smul, sub_sub_cancel]
  · intro a b
    change (a - _ • v) ⬝ᵥ (b - _ • v) = _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm a v]
    field_simp
    ring

def pole : V 3 := Fin.cons 1 (0 : V 2)

lemma pole_dot (u : V 3) : pole ⬝ᵥ u = u 0 := by
  simp [pole, dotProduct, Fin.sum_univ_succ]

lemma chart {d : V 3} (hd : rad d = 1) :
    ∃ L : V 3 →ₗ[ℝ] V 3, L pole = d ∧
      MeasurePreserving (L ∘ zoneMap) Z (roundArea 3) ∧
      ∀ x, d ⬝ᵥ (L ∘ zoneMap) x = x.1 := by
  have hp : rad pole = 1 := by rw [rad_eq_one, pole_dot]; rfl
  obtain ⟨L, eq, h⟩ := orthogonal_between hp hd
  refine ⟨L, eq, (orthogonal L (by intro a; rw [rad, h]; rfl)).comp zone, fun x ↦ ?_⟩
  rw [← eq, Function.comp_apply, h, pole_dot]
  rfl

lemma meas_height (d : V 3) : Measurable (d ⬝ᵥ ·) := by
  unfold dotProduct
  fun_prop

public lemma height {d : V 3} (hd : rad d = 1) :
    MeasurePreserving (d ⬝ᵥ ·) (roundArea 3)
      (ENNReal.ofReal (2 * π) • (volume.restrict (Ioo (-1) 1))) := by
  obtain ⟨L, -, z, h⟩ := chart hd
  have eq : (d ⬝ᵥ ·) ∘ (L ∘ zoneMap) = Prod.fst := funext h
  refine ⟨meas_height _, ?_⟩
  rw [← z.map_eq, Measure.map_map (meas_height _) z.measurable, eq, Measure.map_fst_prod,
    area_two]

public lemma integral_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : V 3} (hd : rad d = 1) {g : ℝ → E}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1) 1))) :
    (∫ u, g (d ⬝ᵥ u) ∂roundArea 3) =
      (2 * π) • ∫ h in Ioo (-1) 1, g h := by
  have hm : AEStronglyMeasurable g ((roundArea 3).map (d ⬝ᵥ ·)) := by
    rw [(height hd).map_eq]
    exact hg.smul_measure _
  rw [← integral_map (meas_height d).aemeasurable hm, (height hd).map_eq,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

def double (h : ℝ) : ℝ := 2 * h ^ 2 - 1

lemma dou_zone {h} (hh : h ∈ Ioo 0 1) (v) :
    zoneMap (double h, v) = (2 * h) • zoneMap (h, v) - pole := by
  have eq : 1 - double h ^ 2 = (2 * h) ^ 2 * (1 - h ^ 2) := by unfold double; ring
  unfold zoneMap pole
  dsimp only
  rw [eq, sqrt_mul (sq_nonneg _), sqrt_sq (mul_nonneg (by norm_num) hh.1.le)]
  ext i
  cases i using Fin.cases <;> simp [double]
  all_goals ring

lemma dou_lintegral (g j : ℝ → ℝ≥0∞) (eq : ∀ h ∈ Ioo 0 1, j h = g (double h)) :
    (∫⁻ h in Ioo (-1) 1, ENNReal.ofReal (4 * h) * j h) =
      ∫⁻ t in Ioo (-1) 1, g t := by
  have der (h) (_ : h ∈ Ioo 0 1) : HasDerivWithinAt double (4 * h) (Ioo 0 1) h := by
    rw [show 4 * h = 2 * (↑(2 : ℕ) * h ^ (2 - 1 : ℕ)) by norm_num; ring]
    exact (((hasDerivAt_pow 2 h).const_mul 2).sub_const 1).hasDerivWithinAt
  have mono : MonotoneOn double (Ioo 0 1) := fun x hx _ _ h ↦
    sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le h _) (by norm_num)) le_rfl
  have im : double '' Ioo 0 1 = Ioo (-1) 1 := by
    ext t
    simp only [mem_image, mem_Ioo, double]
    constructor
    · rintro ⟨h, ⟨lo, hi⟩, rfl⟩
      have := pow_lt_pow_left₀ hi lo.le (show (2 : ℕ) ≠ 0 by decide)
      constructor
      · linarith [pow_pos lo 2]
      · linarith
    · rintro ⟨lo, hi⟩
      have p : 0 < (t + 1) / 2 := by linarith
      refine ⟨√((t + 1) / 2), ⟨sqrt_pos.2 p, ?_⟩, by rw [sq_sqrt p.le]; ring⟩
      exact (sqrt_lt_sqrt p.le (show _ < 1 by linarith)).trans_eq sqrt_one
  conv_rhs =>
    rw [← im, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo der mono]
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro h
  by_cases hh : h ∈ Ioo 0 1
  · have hh' : h ∈ Ioo (-1) 1 := ⟨lt_trans (by norm_num) hh.1, hh.2⟩
    rw [indicator_of_mem hh, indicator_of_mem hh', eq h hh]
  rw [indicator_of_notMem hh]
  by_cases hx : h ∈ Ioo (-1) 1
  · have : h ≤ 0 := not_lt.mp fun p ↦ hh ⟨p, hx.2⟩
    rw [indicator_of_mem hx, ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) this), zero_mul]
  · exact indicator_of_notMem hx _

/-- The map sending a unit vector to the ray reflection of axis `d`
about its line (on the positive-height hemisphere) has Jacobian
four times its height. -/
public lemma reflect {d : V 3} (hd : rad d = 1) :
    MeasurePreserving (fun r ↦ (2 * (d ⬝ᵥ r)) • r - d)
      ((roundArea 3).withDensity (fun r ↦ ENNReal.ofReal (4 * (d ⬝ᵥ r)))) (roundArea 3) := by
  obtain ⟨L, pole_eq, z, ht⟩ := chart hd
  let f (r) := (2 * (d ⬝ᵥ r)) • r - d
  have mf : Measurable f :=
    ((measurable_const.mul (meas_height d)).smul measurable_id).sub measurable_const
  refine ⟨mf, by_tests fun g mg ↦ ?_⟩
  let G (r) := ENNReal.ofReal (4 * (d ⬝ᵥ r)) * g (f r)
  have mw := (measurable_const (a := (4 : ℝ)) |>.mul (meas_height d)).ennreal_ofReal
  have mG : Measurable G := mw.mul (mg.comp mf)
  rw [lintegral_map mg mf]
  refine (lintegral_withDensity_eq_lintegral_mul _ mw (mg.comp mf)).trans ?_
  change ∫⁻ r, G r ∂roundArea 3 = _
  rw [← z.map_eq, lintegral_map mG z.measurable, lintegral_map mg z.measurable]
  rw [lintegral_prod_symm _ (by exact (mG.comp z.measurable).aemeasurable),
    lintegral_prod_symm _ (by exact (mg.comp z.measurable).aemeasurable)]
  apply lintegral_congr
  intro v
  simp only [G, f, ht]
  apply dou_lintegral
  intro h hh
  simp only [Function.comp_apply, dou_zone hh, map_sub, map_smul, pole_eq]

public lemma integral_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : V 3} (hd : rad d = 1) {g : V 3 → E}
    (hg : AEStronglyMeasurable g (roundArea 3)) :
    (∫ u, g u ∂roundArea 3) =
      ∫ r, max (4 * (d ⬝ᵥ r)) 0 • g ((2 * (d ⬝ᵥ r)) • r - d) ∂roundArea 3 := by
  have h := reflect hd
  calc
    _ = _ := (congrArg (fun μ ↦ ∫ u, g u ∂μ) h.map_eq).symm
    _ = _ := by
      rw [integral_map h.measurable.aemeasurable (by rwa [h.map_eq]),
        integral_withDensity_eq_integral_toReal_smul
          (by exact (measurable_const.mul (meas_height d)).ennreal_ofReal)
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal']

public lemma integral_zone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V 3 → E} (hg : Integrable g (roundArea 3)) :
    (∫ u, g u ∂roundArea 3) =
      ∫ h in Ioo (-1) 1, ∫ v, g (zoneMap (h, v)) ∂roundArea 2 := by
  rw [← zone.map_eq, integral_map zone_meas.aemeasurable
    (zone.map_eq.symm ▸ hg.1)]
  exact integral_prod _ (zone.integrable_comp_of_integrable hg)

/-! ## Infinitesimal rotation invariance in any dimension -/

open scoped Topology
open NormedSpace

variable {n : ℕ} (L : V n →ₗ[ℝ] V n)

def rot (t : ℝ) : V n →L[ℝ] V n :=
  NormedSpace.exp (t • L.toContinuousLinearMap)

lemma rot_zero : rot L 0 = 1 := by simp [rot]

lemma rot_der (x : V n) (t : ℝ) :
    HasDerivAt (fun s ↦ rot L s x) (L (rot L t x)) t :=
  ((ContinuousLinearMap.apply ℝ (V n) x).hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' L.toContinuousLinearMap t)

lemma rot_rad (hL : ∀ x, x ⬝ᵥ L x = 0) (t) (x : V n) :
    rad (rot L t x) = rad x := by
  let F (x : V n) := rad x ^ 2
  have diff : Differentiable ℝ F := contDiff_sq_rad.differentiable one_ne_zero
  have der (s) : HasDerivAt (fun u ↦ F (rot L u x)) 0 s := by
    have d := (diff _).hasFDerivAt.comp_hasDerivAt s (rot_der L x s)
    unfold F at d
    rw [fderiv_sq_rad, hL, mul_zero] at d
    exact d
  have eq := is_const_of_deriv_eq_zero (fun s ↦ (der s).differentiableAt)
    (fun s ↦ (der s).deriv) t 0
  simp only [F, rot_zero, one_apply_eq_self] at eq
  exact (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp eq

/-- A rotation derivative integrates to zero. -/
public lemma integral_skew {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : ∀ x, x ⬝ᵥ L x = 0) {f : V n → E}
    (hf : ∀ x, rad x = 1 → ContDiffAt ℝ 1 f x) :
    (∫ x, fderiv ℝ f x (L x) ∂roundArea n) = 0 := by
  let g x := fderiv ℝ f x (L x)
  have hg : ContinuousOn g {x | rad x = 1} := fun x hx ↦
    (((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply
      L.continuous_of_finiteDimensional.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_rad_eq _).exists_bound_of_continuousOn hg
  have integr : Integrable f (roundArea n) :=
    integrable fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have m t : MeasurePreserving (rot L t) (roundArea n) (roundArea n) :=
    orthogonal (rot L t).toLinearMap (rot_rad L hL t)
  have eq t : (∫ x, f (rot L t x) ∂roundArea n) = ∫ x, f x ∂roundArea n := by
    rw [← integral_map (m t).measurable.aemeasurable
      ((m t).map_eq.symm ▸ integr.1), (m t).map_eq]
  have unit {x} (hx : rad x = 1) t : rad (rot L t x) = 1 := (rot_rad L hL t x).trans hx
  have der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ f (rot L t x)) (F' := fun t x ↦ g (rot L t x))
    (x₀ := 0) (bound := fun _ ↦ C) univ_mem
    (.of_forall fun t ↦ ((m t).integrable_comp_of_integrable integr).1)
    ((m 0).integrable_comp_of_integrable integr)
    ((m 0).integrable_comp_of_integrable (integrable hg)).1
    (ae_unit.mono fun x hx t _ ↦ hC _ (unit hx t))
    (integrable_const _)
    (ae_unit.mono fun x hx t _ ↦
      ((hf _ (unit hx t)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        (rot_der L x t))).2
  simp only [eq, rot_zero, one_apply_eq_self] at der
  exact der.unique (hasDerivAt_const _ _)

/-! ## The top hemisphere as graph over a disk -/

def z (p : ℝ) : ℝ := √(1 - p ^ 2)

/-- Graph coordinates on the top hemisphere. -/
@[expose] public def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.skyDir (v : V 2) : V 3 :=
  ![v 0, v 1, √(1 - rad v ^ 2)]

def cyc : V 3 →ₗ[ℝ] V 3 where
  toFun x := ![x 1, x 2, x 0]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' a x := by ext i; fin_cases i <;> rfl

lemma zone_top : MeasurePreserving (cyc ∘ zoneMap) Z (roundArea 3) := by
  have ortho (x) : rad (cyc x) = rad x := by
    rw [rad, rad]
    simp only [dotProduct, Fin.sum_univ_three]
    exact congrArg _ ((add_comm _ (x 0 * x 0)).trans (add_assoc _ _ _).symm)
  exact (orthogonal _ ortho).comp zone

lemma z_pos {p : ℝ} (hp : p ∈ Ioo 0 1) : 0 < 1 - p ^ 2 := by
  simpa using pow_lt_pow_left₀ hp.2 hp.1.le (show (2 : ℕ) ≠ 0 by decide)

lemma z_z {p : ℝ} (hp : p ∈ Ioo 0 1) : z (z p) = p := by
  rw [z, z, sq_sqrt (z_pos hp).le, sub_sub_cancel, sqrt_sq hp.1.le]

lemma z_change (g : ℝ → ℝ≥0∞) :
    ∫⁻ h in Ioo 0 1, g h =
      ∫⁻ p in Ioo 0 1, ENNReal.ofReal (p * (z p)⁻¹) * g (z p) := by
  have der p (hp : p ∈ Ioo 0 1) : HasDerivWithinAt z (-(p * (z p)⁻¹)) (Ioo 0 1) p := by
    have base : HasDerivAt (fun p : ℝ ↦ 1 - p ^ 2) (2 * -p) p := by
      simpa using (hasDerivAt_pow 2 p).const_sub 1
    rw [← neg_mul, ← div_eq_mul_inv, ← mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num)]
    exact (base.sqrt (z_pos hp).ne').hasDerivWithinAt
  have into : MapsTo z (Ioo 0 1) (Ioo 0 1) := by
    intro p hp
    exact ⟨sqrt_pos.2 (z_pos hp), (sqrt_lt_sqrt (z_pos hp).le
      (sub_lt_self _ (pow_pos hp.1 _))).trans_eq sqrt_one⟩
  have im : z '' Ioo 0 1 = Ioo 0 1 :=
    into.image_subset.antisymm fun p hp ↦ ⟨_, into hp, z_z hp⟩
  have anti : AntitoneOn z (Ioo 0 1) := fun p hp _ _ le ↦
    sqrt_le_sqrt (sub_le_sub le_rfl (pow_le_pow_left₀ hp.1.le le _))
  conv_lhs =>
    rw [← im, lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioo der anti]
  simp_rw [neg_neg]

def weight (v : V 2) := ENNReal.ofReal (z (rad v))⁻¹

public lemma skyDir_meas : Measurable skyDir := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_pi_apply _
  · exact measurable_pi_apply _
  · exact (measurable_const.sub (continuous_rad.measurable.pow_const 2)).sqrt

lemma weight_meas : Measurable weight :=
  (measurable_const.sub (continuous_rad.measurable.pow_const 2)).sqrt.inv.ennreal_ofReal

lemma disk_slice {v : V 2} (hv : rad v = 1) (g : V 3 → ℝ≥0∞) (mg : Measurable g) :
    ∫⁻ p, weight (p • v) * g (skyDir (p • v)) ∂radialLaw 2 =
      ∫⁻ h in Ioo 0 1, g ((cyc ∘ zoneMap) (h, v)) := by
  have m : Measurable (fun p : ℝ ↦ weight (p • v) * g (skyDir (p • v))) :=
    (weight_meas.mul (mg.comp skyDir_meas)).comp (measurable_id.smul measurable_const)
  rw [radialLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) m,
    z_change (fun h ↦ g ((cyc ∘ zoneMap) (h, v))),
    show Ioo (0 : ℝ) 1 = Iio 1 ∩ Ioi 0 from Set.ext fun _ ↦ and_comm,
    ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
  refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun p (hp : 0 < p) ↦ ?_)
  have r : rad (p • v) = p := by rw [rad_smul, abs_of_pos hp, hv, mul_one]
  rw [Pi.mul_apply, show 2 - (1 : ℕ) = 1 from rfl, pow_one, weight, r]
  by_cases hh : p ∈ Iio 1
  · have tp : skyDir (p • v) = (cyc ∘ zoneMap) (z p, v) := by
      rw [skyDir, r]
      change _ = ![(z (z p) • v) 0, (z (z p) • v) 1, z p]
      rw [z_z ⟨hp, hh⟩]
      rfl
    rw [indicator_of_mem hh, tp, ENNReal.ofReal_mul hp.le, mul_assoc]
  · have le : 1 ≤ p := not_lt.mp hh
    have eq : z p = 0 := sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (one_le_pow₀ le))
    rw [eq, inv_zero, ENNReal.ofReal_zero, zero_mul, mul_zero, indicator_of_notMem hh]

/-- Disk coordinates for the top open hemisphere. Weight vanishes off the disk. -/
public lemma graph :
    MeasurePreserving skyDir
      (volume.withDensity (fun v ↦ ENNReal.ofReal (√(1 - rad v ^ 2))⁻¹))
      ((roundArea 3).restrict {x | 0 < x 2}) := by
  change MeasurePreserving skyDir (volume.withDensity weight) ((roundArea 3).restrict _)
  refine ⟨skyDir_meas, by_tests fun g mg ↦ ?_⟩
  let s := {x : V 3 | 0 < x 2}
  have ms : MeasurableSet s := measurableSet_lt measurable_const (measurable_pi_apply 2)
  rw [lintegral_map mg skyDir_meas]
  refine (lintegral_withDensity_eq_lintegral_mul _ weight_meas (mg.comp skyDir_meas)).trans ?_
  have m : Measurable (weight * (g ∘ skyDir)) := weight_meas.mul (mg.comp skyDir_meas)
  rw [← polar.map_eq, lintegral_map m polar.measurable, ← lintegral_indicator ms,
    ← zone_top.map_eq, lintegral_map (mg.indicator ms) zone_top.measurable,
    lintegral_prod_symm _ (by exact (m.comp polar.measurable).aemeasurable),
    lintegral_prod_symm _ (by exact ((mg.indicator ms).comp zone_top.measurable).aemeasurable)]
  refine lintegral_congr_ae (ae_unit.mono fun v hv ↦ (disk_slice hv g mg).trans ?_)
  change _ = ∫⁻ h in Ioo (-1) 1, (Ioi 0).indicator (fun t ↦ g ((cyc ∘ zoneMap) (t, v))) h
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioo, max_eq_left (by norm_num)]

public lemma integral_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V 3 → E} (hg : AEStronglyMeasurable g ((roundArea 3).restrict {x | 0 < x 2})) :
    (∫ x in {x | 0 < x 2}, g x ∂roundArea 3) =
      ∫ v : V 2, (√(1 - rad v ^ 2))⁻¹ • g (skyDir v) := by
  have h : MeasurePreserving skyDir (volume.withDensity weight)
      ((roundArea 3).restrict {x | 0 < x 2}) := graph
  rw [← h.map_eq, integral_map skyDir_meas.aemeasurable (by rwa [h.map_eq]),
    integral_withDensity_eq_integral_toReal_smul weight_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  change (weight v).toReal • g (skyDir v) = _
  rw [weight, z, ENNReal.toReal_ofReal (inv_nonneg.2 (sqrt_nonneg _))]

end Round

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
