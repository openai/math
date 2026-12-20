module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Lamp
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Loss
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Active

/-!
# Refracting the beam

Shift each of the finitely many parts of the band into a single dial.
Estimate the error to the ideal mesh dot.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays

open Witt Set MeasureTheory Fan Filter Topology

namespace Lamp
variable {I : Band} (L : Lamp I) (p : Nat.Primes) (j : ℤ)
open scoped Classical

abbrev zoom (p : Nat.Primes) (j : ℤ) : ℝ := (p.val : ℝ)^j

lemma zoom_pos : 0 < zoom p j := zpow_pos (prime_pos p) _

def panel (p : Nat.Primes) (j : ℤ) : Set ℝ :=
  {r | r / zoom p j ∈ dial p}

lemma covers_panel {r} (hr : r ∈ beam I) :
    ∃ j ∈ shifts p I, r ∈ panel p j := by
  have hv : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  obtain ⟨j,hj,hj'⟩ := exists_mem_Ico_zpow (beam_pos hr) hv
  have hz := zoom_pos p j
  have hx : r / zoom p j ∈ dial p := by
    rw [zpow_add₀ (prime_pos p).ne', zpow_one, mul_comm] at hj'
    exact ⟨(le_div_iff₀ hz).mpr (by rwa [one_mul]), (div_lt_iff₀ hz).mpr hj'⟩
  have h : Active p I (r / zoom p j) j := by
    refine (active_iff (dial_pos p hx)).mpr ?_
    rw [mul_div_cancel₀ _ hz.ne']
    exact Ioo_subset_Ico_self hr
  exact ⟨_, h.mem_shifts (Ico_subset_Icc_self hx), hx⟩

def slice (t : ℝ) (n : ℕ) :=
  (panel p j).indicator (L.depth t n)

def lens (n : ℕ) (r : ℝ) : ℝ :=
  L.ψ n (zoom p j * r) / zoom p j

def image (t : ℝ) (n : ℕ) : ℝ → ℝ :=
  (dial p).indicator fun r => Tape.n n * t * L.lens p j n r

lemma radial_slice {t} (ht : 0 ≤ t) (n) : Radial (L.slice p j t n) :=
  (L.radial ht n).indicator ((measurable_id'.div_const _)
    measurableSet_Ico)

lemma lens_meas (n) : Measurable (L.lens p j n) :=
  ((L.ψ n).measurable.comp (measurable_const.mul measurable_id')).div_const _

lemma lens_nn (n) (r) : 0 ≤ L.lens p j n r :=
  div_nonneg ((L.ψ n).nonneg _) (zoom_pos p j).le

lemma lens_le (n) {r} (hr : r ∈ dial p) : L.lens p j n r ≤ r := by
  apply (div_le_iff₀ (zoom_pos p j)).mpr
  refine (L.le_abs n _).trans ?_
  rw [abs_of_pos (mul_pos (zoom_pos p j) (dial_pos p hr)), mul_comm]

lemma ctl_image {t} (ht : 0 ≤ t) (n) :
    Control p (Tape.n n * (t * p.val)) (L.image p j t n) where
  meas := (measurable_const.mul (L.lens_meas p j n)).indicator measurableSet_Ico
  nonneg _ := indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (L.lens_nn ..)) _
  le r := by
    rw [image, ← mul_assoc]
    by_cases hr : r ∈ dial p
    · rw [indicator_of_mem hr]
      exact mul_le_mul_of_nonneg_left ((L.lens_le p j n hr).trans hr.2.le) (by positivity)
    rw [indicator_of_notMem hr]
    positivity
  zero _ hr := indicator_of_notMem hr _

lemma swing_slice (t) (n) (ι) :
    Dusk.swing p (-j) (up ι (L.slice p j t n)) = up ι (L.image p j t n) := by
  funext q
  simp only [Dusk.swing, Dusk.scale, up, Function.comp_apply, radius,
    neg_neg, zpow_neg, real_inner_smul_right]
  let r := radius ι q
  change (zoom p j)⁻¹ * L.slice p j t n (zoom p j * r) = L.image p j t n r
  have iff : zoom p j * r ∈ panel p j ↔ r ∈ dial p := by
    change zoom p j * r / _ ∈ dial p ↔ _
    rw [mul_div_cancel_left₀ _ (zoom_pos p j).ne']
  rw [slice, image]
  by_cases hr : r ∈ dial p
  · rw [indicator_of_mem hr, indicator_of_mem (iff.mpr hr), depth, lens]
    ring
  · rw [indicator_of_notMem hr, indicator_of_notMem (mt iff.mp hr), mul_zero]

def shadow (p : Nat.Primes) (j : ℤ) (I : Band) (n : ℕ) (r : ℝ) : ℝ :=
  if Active p I (Mesh.snap p n r).r j then r else 0

def blur (n : ℕ) (r : ℝ) : ℝ :=
  |L.lens p j n r - shadow p j I n r|

lemma blur_meas (n) : Measurable (L.blur p j n) := by
  have q : MeasurableSet {r | Active p I (Mesh.snap p n r).r j} :=
    (Mesh.measurable_snap ..) (MeasurableSet.of_discrete
      (s := {m : Mesh p n | Active p I m.r j}))
  exact ((L.lens_meas p j n).sub (measurable_id'.ite q measurable_const)).norm

lemma blur_le (n) {r} (hr : r ∈ dial p) : ‖L.blur p j n r‖ ≤ (p.val : ℝ) := by
  have lo := L.lens_nn p j n r
  have hi := L.lens_le p j n hr
  rw [blur, Real.norm_eq_abs, abs_abs, shadow]
  refine le_trans (abs_le.mpr ?_) hr.2.le
  split <;> constructor <;> linarith

lemma blur_ae :
    ∀ᵐ r ∂(dR.restrict (dial p)), Tendsto (fun n => L.blur p j n r) atTop (𝓝 0) := by
  have ac : dR ≪ volume := withDensity_absolutelyContinuous _ _
  have ne : ∀ᵐ r ∂(dR.restrict (dial p)), r ≠ I.nuHi⁻¹ / zoom p j := by
    rw [ae_iff]
    simp
  filter_upwards [ne, ae_restrict_mem measurableSet_Ico,
    (ae_active_snap p I).filter_mono (ac.restrict _).ae_le] with r ne hr agree
  have hz := (zoom_pos p j).ne'
  have ne' : zoom p j * r ≠ I.nuHi⁻¹ := fun e =>
    ne ((eq_div_iff hz).mpr (by rw [mul_comm, e]))
  by_cases a : Active p I r j
  · have h := (active_iff (dial_pos p hr)).mp a
    have lens_lim : Tendsto (fun n => L.lens p j n r) atTop (𝓝 r) := by
      have k : zoom p j * r ∈ beam I := ⟨h.1.lt_of_ne ne'.symm,h.2⟩
      have g := (L.tendsto k).div_const (zoom p j)
      rwa [mul_div_cancel_left₀ _ hz] at g
    have g := (lens_lim.sub_const r).abs
    rw [sub_self, abs_zero] at g
    apply g.congr'
    filter_upwards [agree] with n hn
    rw [blur, shadow, ite_eq_left ((hn j).mpr a)]
  · have h : zoom p j * r ∉ beam I := fun hh =>
      a ((active_iff (dial_pos p hr)).mpr (Ioo_subset_Ico_self hh))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [agree] with n hn
    rw [blur, shadow, ite_eq_right (mt (hn j).mp a), lens, (L.ψ n).zero h]
    simp

lemma blur_loss {t} (ht : 0 ≤ t) :
    Loss p (fun n r => Tape.n n * t * L.blur p j n r) := by
  have i : IntegrableOn (fun _ => (p.val : ℝ)) (dial p) dR :=
    integrableOn_const (dial_finite p).ne
  have dom (n) : ∀ᵐ r ∂(dR.restrict (dial p)), ‖L.blur p j n r‖ ≤ p.val :=
    (ae_restrict_mem measurableSet_Ico).mono (fun _ hr => L.blur_le p j n hr)
  constructor
  · refine .of_forall fun n => ⟨(i.mono' (L.blur_meas p j n).aestronglyMeasurable
      (dom n)).const_mul _,fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)⟩
  · have h := tendsto_integral_of_dominated_convergence _
      (fun n => (L.blur_meas p j n).aestronglyMeasurable) i dom (L.blur_ae p j)
    rw [integral_zero] at h
    have g := (h.mono_left Tape.limFilter_le).const_mul t
    rw [mul_zero] at g
    refine g.congr' (.of_forall fun n => ?_)
    dsimp only
    rw [integral_const_mul]
    have := Tape.n_pos_real n
    field_simp

def fog (t : ℝ) (n : ℕ) (r : ℝ) :=
  meshLoss p t n + ∑ k ∈ shifts p I, Tape.n n * t * L.blur p k n r

lemma fog_loss {t} (ht : 0 ≤ t) : Loss p (L.fog p t) :=
  (mesh_loss p ht).add (Loss.sum (fun k _ => L.blur_loss p k ht))

def dot (p : Nat.Primes) (j : ℤ) (I : Band) (t : ℝ) {n : ℕ} (m : Mesh p n) : ℝ :=
  if Active p I m.r j then m.depth t else 0

lemma image_error {t} (ht : 0 ≤ t) (n) (hj : j ∈ shifts p I) {r} (hr : r ∈ dial p) :
    |L.image p j t n r - dot p j I t (Mesh.snap p n r)| ≤ L.fog p t n r := by
  have hsum : Tape.n n * t * L.blur p j n r ≤
      ∑ k ∈ shifts p I, Tape.n n * t * L.blur p k n r :=
    Finset.single_le_sum (fun k _ => show 0 ≤ Tape.n n * t * L.blur p k n r from
      mul_nonneg (by positivity) (abs_nonneg _)) hj
  let x := Tape.n n * t * shadow p j I n r
  rw [image, indicator_of_mem hr, fog, add_comm]
  refine (abs_sub_le _ x _).trans (add_le_add ?_ ?_)
  · unfold x
    rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ Tape.n n * t by positivity)]
    exact hsum
  · simp only [x,shadow,dot]
    split
    · exact mesh_loss_spec ht n hr
    · rw [mul_zero, sub_self, abs_zero]
      unfold meshLoss
      positivity

end Lamp
end OAI.NumberTheory.BSD.RADCOM.Rays
