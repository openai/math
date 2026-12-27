module
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Polar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Defs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

variable {P : ℂ → ℝ} {c z : ℂ} {R : ℝ}

lemma polar_const (hR : 0 < R) (b : ℝ) :
    (∫ _z in closedBall c R, b) = π * R^2 * b := by
  rw [(polar_closedBall (continuous_const.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _))).1]
  simp only [circleAverage_const]
  exact polar_area hR.le _

lemma local_dist_inv (u : ℂ) : LocallyIntegrable (fun z => ‖z-u‖⁻¹) := by
  have h : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) := by
    refine locallyIntegrable_of_norm_le_rpow (α := 1) (C := 1) (by simp)
      (by norm_num) (.of_forall fun z => ?_) (by fun_prop)
    simp [Real.rpow_neg (norm_nonneg z)]
  intro z
  obtain ⟨s,hs,hi⟩ := h (z-u)
  exact ⟨_, (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds hs,
    ((measurePreserving_sub_right volume u).integrableOn_comp_preimage
      (Homeomorph.subRight u).measurableEmbedding).mpr hi⟩

lemma dist_inv_area (hu : z ∈ closedBall c R) (hR : 0 < R) :
    (∫ w in closedBall c R, ‖w-z‖⁻¹) ≤ 4*π*R := by
  have hi := (local_dist_inv z).integrableOn_isCompact (isCompact_closedBall z (2*R))
  have sub : closedBall c R ⊆ closedBall z (2*R) :=
    closedBall_subset_closedBall' (by
      rw [dist_comm]
      linarith [mem_closedBall.mp hu])
  apply (setIntegral_mono_set hi (.of_forall fun w => by dsimp; positivity)
    (.of_forall fun _ hx => sub hx)).trans
  rw [(polar_closedBall hi).1]
  have vol : (∫ _ in Ioc 0 (2*R), 2*π) = 4*π*R := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul]
    ring
  rw [← vol]
  refine le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_)
  rw [circleAverage_congr_sphere (f₂ := fun _ => r⁻¹), circleAverage_const]
  · field_simp [hr.1.ne']
  · intro w hw
    dsimp
    rw [← dist_eq_norm, mem_sphere.mp hw, abs_of_pos hr.1]

/-- First jets of a finite log sum. -/
lemma poles_jet (z : ℂ) (s : Finset ℂ) (b : ℂ → ℝ) (hz : z ∉ s) :
    HarmonicAt (fun w => ∑ u ∈ s, b u * log ‖w-u‖) z ∧
    twPartial (fun w => ∑ u ∈ s, b u * log ‖w-u‖) z =
      ∑ u ∈ s, (b u : ℂ) / (z-u) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨harmonicAt_const _, twPartial_const ..⟩
  | @insert u s hu ih =>
      obtain ⟨hne,hz⟩ : z ≠ u ∧ z ∉ s := by simpa using hz
      obtain ⟨ht,e⟩ := ih hz
      simp only [Finset.sum_insert hu]
      have hl : HarmonicAt (fun w => log ‖w-u‖) z :=
        (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr hne)
      refine ⟨(hl.const_smul (c := b u)).add ht,
        (twPartial_add (hl.const_smul (c := b u)) ht).trans ?_⟩
      rw [twPartial_smul hl, twPartial_log_norm_sub hne, mul_one_div, e]

namespace FiniteGrowth

variable (h : FiniteGrowth P)

def diskAtoms (h : FiniteGrowth P) (c : ℂ) (R : ℝ) : Finset ℂ :=
  (h.cubic.finite_inter (isCompact_closedBall c R)).toFinset

lemma mem_diskAtoms : z ∈ h.diskAtoms c R ↔ z ∈ closedBall c R ∧ residue P z ≠ 0 := by
  simp [diskAtoms]

/-- Reduce a disk sum to its atoms. -/
lemma sum_disk {E : Type*} [AddCommMonoid E] {f : ℂ → E}
    (hf : ∀ z, residue P z = 0 → f z = 0) :
    ∑ᶠ z ∈ closedBall c R, f z = ∑ z ∈ h.diskAtoms c R, f z :=
  finsum_mem_eq_sum_of_subset _
    (fun w hz => h.mem_diskAtoms.mpr ⟨hz.1, mt (hf w) hz.2⟩)
    (fun _ hz => (h.mem_diskAtoms.mp hz).1)

def weight (h : FiniteGrowth P) (c : ℂ) (R : ℝ) := ∑ z ∈ h.diskAtoms c R, |residue P z|

lemma mass_eq_weight : ∑ᶠ z ∈ closedBall c R, |residue P z| = h.weight c R :=
  h.sum_disk fun z hz => by simp [hz]

abbrev atoms (h : FiniteGrowth P) := h.diskAtoms 0

lemma mem_atoms : z ∈ h.atoms R ↔ ‖z‖ ≤ R ∧ residue P z ≠ 0 := by
  simp [atoms, h.mem_diskAtoms]

lemma atoms_mono : Monotone h.atoms :=
  fun _ _ le _ hz =>
    let ⟨a,b⟩ := h.mem_atoms.mp hz
    h.mem_atoms.mpr ⟨a.trans le,b⟩

lemma card_growth : (fun R => ((h.atoms R).card : ℝ)) =O[atTop] fun R => R^3 := by
  refine h.cubic.count.congr (fun R => ?_) (fun _ => rfl)
  rw [atoms, diskAtoms,
    ← Set.ncard_eq_toFinset_card _ (h.cubic.finite_inter (isCompact_closedBall _ R))]

lemma weight_growth : (fun R => ∑ z ∈ h.atoms R, |residue P z|) =O[atTop] fun R => R^2 := by
  exact (h.residue_mass h.atomic).congr (fun _ => h.mass_eq_weight) (fun _ => rfl)

/-- Strip out log terms. Harmonic even at included atoms, by
use of the canonical representative in the potential. -/
def peel (P : ℂ → ℝ) (s : Finset ℂ) (z : ℂ) : ℝ :=
  regular P z - ∑ u ∈ s, residue P u * log ‖z-u‖

def tail (P : ℂ → ℝ) (s : Finset ℂ) : ℂ → ℂ := twPartial (peel P s)

lemma regular_eq (P : ℂ → ℝ) (s : Finset ℂ) : regular P =
    peel P s + fun z => ∑ u ∈ s, residue P u * log ‖z-u‖ := by ext; simp [peel]

def centered (P : ℂ → ℝ) (z w : ℂ) := regular P w - residue P z * log ‖w-z‖

lemma center_eq {s : Finset ℂ} (hz : residue P z ≠ 0 → z ∈ s) :
    centered P z = peel P s +
      fun w => ∑ u ∈ s.erase z, residue P u * log ‖w-u‖ := by
  funext w
  rw [centered, regular_eq P s, Pi.add_apply, Pi.add_apply]
  by_cases hm : z ∈ s
  · rw [← Finset.sum_erase_add _ _ hm]
    ring
  simp [Finset.erase_eq_of_notMem hm, not_not.mp (mt hz hm)]

lemma peel_harmonicAt (hp : Atomic P) {s : Finset ℂ} (hz : residue P z ≠ 0 → z ∈ s) :
    HarmonicAt (peel P s) z := by
  rw [eq_sub_iff_add_eq.mpr (center_eq hz).symm]
  exact HarmonicAt.sub (hp.at_point z).harmonic_regular_sub
    (poles_jet z _ _ (Finset.notMem_erase _ _)).1

lemma peel_harmonic (c R) : HarmonicOnNhd (peel P (h.diskAtoms c R)) (closedBall c R) :=
  fun _ hz => peel_harmonicAt h.atomic fun ne => h.mem_diskAtoms.mpr ⟨hz,ne⟩

lemma tail_analytic (c R) : AnalyticOnNhd ℂ (tail P (h.diskAtoms c R)) (closedBall c R) :=
  fun z hz => HarmonicAt.analyticAt_complex_partial (h.peel_harmonic c R z hz)

lemma partial_fraction (hz : z ∈ closedBall c R) (hzr : residue P z = 0) :
    Q P z = tail P (h.diskAtoms c R) z +
      ∑ u ∈ h.diskAtoms c R, (residue P u : ℂ)/(z-u) := by
  obtain ⟨ha,hb⟩ := poles_jet z (h.diskAtoms c R) (residue P) (by simp [h.mem_diskAtoms,hzr])
  rw [Q_of_zero hzr, regular_eq P (h.diskAtoms c R),
    twPartial_add (h.peel_harmonic c R z hz) ha, hb, tail]

def envelope (h : FiniteGrowth P) (c : ℂ) (R : ℝ) (z : ℂ) :=
  ∑ u ∈ h.diskAtoms c R, |residue P u| * ‖z-u‖⁻¹

lemma envelope_nonneg (c R z) : 0 ≤ h.envelope c R z := by unfold envelope; positivity

lemma pointwise (hz : z ∈ closedBall c R) :
    ‖Q P z‖ ≤ ‖tail P (h.diskAtoms c R) z‖ + h.envelope c R z := by
  by_cases hzr : residue P z = 0
  · rw [h.partial_fraction hz hzr]
    refine (norm_add_le ..).trans (add_le_add le_rfl ((norm_sum_le ..).trans ?_))
    simp [envelope, div_eq_mul_inv]
  rw [Q_of_ne hzr, norm_zero]
  exact add_nonneg (norm_nonneg _) (h.envelope_nonneg ..)

lemma envelope_local (c R) : LocallyIntegrable (h.envelope c R) :=
  locallyIntegrable_finsetSum _ fun u _ => (local_dist_inv u).smul |residue P u|

include h in
lemma Q_local : LocallyIntegrable (Q P) := by
  intro z
  obtain ⟨R,hR⟩ := exists_gt ‖z‖
  have hc := isCompact_closedBall (0 : ℂ) R
  have ht := (h.tail_analytic 0 R).continuousOn.norm.integrableOn_compact (μ := volume) hc
  refine ⟨_, closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hR),
    (ht.add ((h.envelope_local 0 R).integrableOn_isCompact hc)).mono'
      (Q_meromorphic h.atomic).measurable.aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem hc.measurableSet] with w hw using
    h.pointwise hw

variable {W : ℝ}

structure Control (h : FiniteGrowth P) (c : ℂ) (R W : ℝ) : Prop where
  pos : 0 < R
  bound : h.weight c R ≤ W * R
  area : (∫ z in closedBall c R, |P z|) ≤ W * R^3

variable {h}

lemma Control.nn (g : h.Control c R W) : 0 ≤ W :=
  nonneg_of_mul_nonneg_left ((by unfold weight; positivity : 0 ≤ h.weight c R).trans g.bound) g.pos

lemma Control.env (g : h.Control c R W) :
    (∫ z in closedBall c R, h.envelope c R z) ≤ 4*π*W*R^2 := by
  rw [show 4*π*W*R^2 = W*R * (4*π*R) by ring]
  have hR := g.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right g.bound (by positivity))
  unfold weight
  unfold envelope
  rw [integral_finsetSum, Finset.sum_mul]
  · refine Finset.sum_le_sum fun u hu => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (dist_inv_area
      (h.mem_diskAtoms.mp hu).1 hR) (abs_nonneg _)
  · exact fun u _ => ((local_dist_inv u).integrableOn_isCompact
      (isCompact_closedBall ..)).const_mul _

def shift (h : FiniteGrowth P) (c : ℂ) (R : ℝ) :=
  ∑ u ∈ h.diskAtoms c R, residue P u * log (2*R)

private lemma loggap (hR : 0 < R) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 2*R) :
    |log (2*R) - log x| ≤ 2*R*x⁻¹ := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx hx')),
      ← log_div (by positivity) hx.ne', ← div_eq_mul_inv]
  exact (log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)

variable (h) in
lemma peel_le (hR : 0 < R) : ∀ᵐ z ∂volume, z ∈ closedBall c R →
    |peel P (h.diskAtoms c R) z + h.shift c R| ≤ |P z| + 2*R * h.envelope c R z := by
  have ha : ∀ᵐ z ∂volume, z ∉ h.diskAtoms c R :=
    compl_mem_ae_iff.mpr ((h.diskAtoms c R).finite_toSet.measure_zero _)
  filter_upwards [h.atomic.ae_regular_univ, ha] with z he hz hz'
  rw [peel, sub_add, he]
  refine (abs_sub ..).trans (add_le_add le_rfl ?_)
  rw [abs_sub_comm, shift, ← Finset.sum_sub_distrib, envelope, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [← mul_sub, abs_mul, mul_left_comm (2*R)]
  refine mul_le_mul_of_nonneg_left (loggap hR ?_ ?_) (abs_nonneg _)
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hu hz).symm)
  · rw [← dist_eq_norm]
    linarith [mem_closedBall.mp (h.mem_diskAtoms.mp hu).1,
      mem_closedBall.mp hz', dist_triangle_right z u c]

lemma Control.peel_area (g : h.Control c R W) :
    (∫ z in closedBall c R, |peel P (h.diskAtoms c R) z + h.shift c R|) ≤
      (1+8*π)*W*R^3 := by
  have hR := g.pos
  rw [show (1+8*π)*W*R^3 = W*R^3 + 2*R*(4*π*W*R^2) by ring]
  refine le_trans ?_ (add_le_add g.area (mul_le_mul_of_nonneg_left g.env (by positivity)))
  have hc := isCompact_closedBall c R
  have h1 := (h.locallyIntegrable.integrableOn_isCompact hc).abs
  have h2 := ((h.envelope_local c R).integrableOn_isCompact hc).const_mul (2*R)
  rw [← integral_const_mul, ← integral_add h1 h2]
  refine integral_mono_ae ?_ (h1.add h2) ?_
  · exact (((h.peel_harmonic c R).continuousOn.add continuousOn_const).abs.integrableOn_compact hc)
  filter_upwards [ae_restrict_of_ae (h.peel_le (c := c) hR),
    ae_restrict_mem hc.measurableSet] with z he hz using he hz

def tailConst := 128*exists_fderiv_bound.choose*(1+8*π)

lemma tailConst_pos : 0 < tailConst := by
  have := exists_fderiv_bound.choose_spec.1
  unfold tailConst
  positivity

lemma Control.tail_le (g : h.Control c R W) (hz : z ∈ closedBall c (3*R/4)) :
    ‖tail P (h.diskAtoms c R) z‖ ≤ tailConst*W := by
  have hR := g.pos
  have := exists_fderiv_bound.choose_spec.1
  unfold tailConst
  have sub : closedBall z (R/4) ⊆ closedBall c R :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hz])
  let f := peel P (h.diskAtoms c R) + fun (_ : ℂ) => h.shift c R
  have hh : HarmonicOnNhd f (closedBall c R) :=
    fun w hw => (h.peel_harmonic c R w hw).add (harmonicAt_const _)
  have ha : (∫ w in closedBall z (R/4), |f w|) ≤ (1+8*π)*W*R^3 := by
    refine le_trans ?_ g.peel_area
    exact setIntegral_mono_set (hh.continuousOn.abs.integrableOn_compact
      (isCompact_closedBall ..)) (.of_forall fun _ => abs_nonneg _)
      (.of_forall fun _ hx => sub hx)
  refine (twPartial_bound _ _).trans ?_
  rw [← fderiv_add_const (c := h.shift c R)]
  refine (mul_le_mul_of_nonneg_left
    ((exists_fderiv_bound.choose_spec.2 (by positivity) (hh.mono sub)).trans
      (mul_le_mul_of_nonneg_left ha (by positivity))) (by norm_num)).trans ?_
  apply le_of_eq
  field_simp; ring

def areaConst := π*(tailConst+16)

lemma areaConst_pos : 0 < areaConst := by
  have := tailConst_pos
  unfold areaConst
  positivity

lemma Control.Q_area (g : h.Control c (2*R) W) :
    (∫ z in closedBall c R, ‖Q P z‖) ≤ areaConst*W*R^2 := by
  have hR : 0 < R := by linarith [g.pos]
  have hi := h.envelope_local c (2*R)
  calc
    _ ≤ ∫ z in closedBall c R, tailConst * W + h.envelope c (2*R) z := by
      have hk := isCompact_closedBall c R
      refine setIntegral_mono_on (h.Q_local.integrableOn_isCompact hk).norm
        ((continuousOn_const.integrableOn_compact hk).add (hi.integrableOn_isCompact hk))
        hk.measurableSet ?_
      intro z hz
      have hz' : z ∈ closedBall c (2*R) :=
        closedBall_subset_closedBall (by linarith) hz
      exact (h.pointwise hz').trans
        (add_le_add (g.tail_le (closedBall_subset_closedBall (by linarith) hz)) le_rfl)
    _ ≤ π*R^2*(tailConst * W) + 4*π*W*(2*R)^2 := by
      rw [integral_add (continuousOn_const.integrableOn_compact (isCompact_closedBall ..))
        (hi.integrableOn_isCompact (isCompact_closedBall ..)), polar_const hR]
      refine add_le_add le_rfl (le_trans ?_ g.env)
      exact setIntegral_mono_set (hi.integrableOn_isCompact (isCompact_closedBall ..))
        (.of_forall fun _ => h.envelope_nonneg ..)
        (.of_forall fun _ hx => closedBall_subset_closedBall (by linarith) hx)
    _ = _ := by unfold areaConst; ring

lemma bigO_bound {f : ℝ → ℝ} {n : ℕ} (hf : f =O[atTop] fun R => R^n) :
    ∃ C > 0, ∀ᶠ R in atTop, f R ≤ C*R^n := by
  obtain ⟨C,hc,hf⟩ := hf.exists_pos
  refine ⟨C,hc,?_⟩
  filter_upwards [hf.bound,eventually_ge_atTop 0] with R h hR
  rw [norm_of_nonneg (pow_nonneg hR n)] at h
  exact le_trans (le_abs_self _) h

lemma uniform_bound {f g : ℝ → ℝ} (hf : f =O[atTop] g)
    (hm : Monotone f) (hg : ∀ R, 1 ≤ R → 1 ≤ g R) :
    ∃ C > 0, ∀ R, 1 ≤ R → f R ≤ C*g R := by
  obtain ⟨A,ha,hA⟩ := hf.exists_pos
  obtain ⟨R₀,h₀⟩ := eventually_atTop.mp hA.bound
  refine ⟨max A (f R₀), lt_of_lt_of_le ha (le_max_left ..), fun R hR => ?_⟩
  rcases le_total R₀ R with ge|le
  · refine (le_abs_self _).trans ((h₀ R ge).trans ?_)
    have nn := zero_le_one.trans (hg R hR)
    rw [norm_of_nonneg nn]
    gcongr
    exact le_max_left ..
  exact (hm le).trans ((le_max_right ..).trans
    (le_mul_of_one_le_right (ha.le.trans (le_max_left ..)) (hg R hR)))

variable (h)

lemma weight_mono (c) : Monotone (h.weight c) := by
  intro R S le
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro z hz
  obtain ⟨a,b⟩ := h.mem_diskAtoms.mp hz
  exact h.mem_diskAtoms.mpr ⟨closedBall_subset_closedBall le a,b⟩

lemma control_zero : ∃ C > 0, ∀ R, 1 ≤ R → h.Control 0 R (C*R) := by
  obtain ⟨A,ha,hA⟩ := uniform_bound h.weight_growth (h.weight_mono _)
    (fun _ hx => one_le_pow₀ hx)
  have mono : Monotone (fun R => ∫ z in closedBall (0:ℂ) R, |P z|) :=
    fun _ _ le => setIntegral_mono_set
      (h.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall ..)).abs
      (.of_forall fun _ => abs_nonneg _)
      (.of_forall fun _ hx => closedBall_subset_closedBall le hx)
  obtain ⟨B,hb,hB⟩ := uniform_bound h.growth mono (fun _ hx => one_le_pow₀ hx)
  refine ⟨max A B, lt_of_lt_of_le ha (le_max_left ..), fun R hR => ?_⟩
  have rp : 0 < R := by positivity
  refine ⟨rp, (hA R hR).trans ?_, (hB R hR).trans ?_⟩
  · rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · rw [mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

lemma tail_growth : ∃ C > 0, ∀ᶠ R in atTop, ∀ z, ‖z‖ ≤ R/2 →
    ‖tail P (h.atoms R) z‖ ≤ C*R := by
  obtain ⟨C,hc,hC⟩ := h.control_zero
  refine ⟨tailConst*C, mul_pos tailConst_pos hc, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hR z hz
  rw [mul_assoc]
  exact (hC R hR).tail_le (mem_closedBall_zero_iff.mpr (by linarith))

include h in
lemma mean :
    (fun R => (∫ z in closedBall 0 R, ‖Q P z‖) / (π * R^2)) =O[atTop] fun R => R := by
  obtain ⟨C,hc,hC⟩ := h.control_zero
  refine isBigO_iff.mpr ⟨2*areaConst*C/π,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hR
  have rp : 0 < R := by positivity
  rw [norm_of_nonneg rp.le, norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  refine ((hC (2*R) (by linarith)).Q_area).trans (le_of_eq ?_)
  field_simp

end FiniteGrowth

end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
