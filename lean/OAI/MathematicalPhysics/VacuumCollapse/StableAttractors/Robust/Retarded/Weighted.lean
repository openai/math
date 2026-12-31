module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Geometry.Manifold.SmoothApprox

-- internal

/-!
# Weighted space-time L² norms

Elementary estimates and density of smooth interior sources.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Retarded

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

/-! ## Weighted regions -/

abbrev Space := X 4

variable {W : Set Space} {w : Space → ℝ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : Space → E}

/-- Weighted L² norm. -/
def wn (w : Space → ℝ) (W : Set Space) (f : Space → E) :=
  norm2 (volume.restrict W) fun x => w x • f x

lemma wn_nn (w W) (f : Space → E) : 0 ≤ wn w W f := norm2_nonneg ..

lemma wn_sq (w W) (f : Space → E) :
    wn w W f ^ 2 = ∫ x in W, ‖w x • f x‖^2 :=
  norm2_sq ..

@[simp] lemma wn_zero (w W) : wn w W (0 : Space → E) = 0 := by simp [wn]

lemma wn_smul (w W) (r : ℝ) (f : Space → E) :
    wn w W (r • f) = |r| * wn w W f := by
  simp only [wn, Pi.smul_apply, smul_comm _ r, norm2_const_smul, Real.norm_eq_abs]

@[simp] lemma wn_neg (w W) (f : Space → E) : wn w W (-f) = wn w W f := by
  simpa using wn_smul w W (-1) f

structure Area (W : Set Space) : Prop where
  meas : MeasurableSet W
  compact : IsCompact (closure W)

structure Charge (w : Space → ℝ) (W : Set Space) : Prop extends Area W where
  cts : ContinuousOn w (closure W)
  pos : ∀ x ∈ closure W, 0 < w x

lemma Area.close (hw : Area W) : Area (closure W) :=
  ⟨isClosed_closure.measurableSet, by simpa using hw.compact⟩

omit [NormedSpace ℝ E] in
lemma Area.mem (hw : Area W) (hf : ContinuousOn f (closure W)) :
    MemLp f 2 (volume.restrict W) :=
  (memLp_compact hw.compact hf).mono_measure (Measure.restrict_mono subset_closure le_rfl)

lemma wn_congr (hm : MeasurableSet W) (he : EqOn f g W) :
    wn w W f = wn w W g :=
  norm2_congr_ae ((ae_restrict_mem hm).mono fun x hx => by simp [he hx])

namespace Charge

variable (hw : Charge w W)
include hw

lemma mem (hf : ContinuousOn f (closure W)) :
    MemLp (fun x => w x • f x) 2 (volume.restrict W) :=
  hw.toArea.mem (hw.cts.smul hf)

lemma add (hf : ContinuousOn f (closure W)) (hg : ContinuousOn g (closure W)) :
    wn w W (f + g) ≤ wn w W f + wn w W g := by
  simpa only [wn, Pi.add_apply, smul_add] using norm2_add_le' (hw.mem hf) (hw.mem hg)

lemma restrict {D : Set Space} (hf : ContinuousOn f (closure W)) (hs : D ⊆ W) :
    wn w D f ≤ wn w W f :=
  norm2_mono_measure (Measure.restrict_mono hs le_rfl) (hw.mem hf)

lemma scale {j : Space → F} (hf : ContinuousOn f (closure W)) {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ x ∈ W, ‖j x‖ ≤ M * ‖f x‖) :
    wn w W j ≤ M * wn w W f :=
  norm2_le_mul_ae hm (hw.mem hf) ((ae_restrict_mem hw.meas).mono fun x hx => by
    rw [norm_smul, norm_smul, mul_left_comm M]
    gcongr
    exact he x hx)

lemma close : Charge w (closure W) :=
  ⟨hw.toArea.close, by simpa using hw.cts, by simpa using hw.pos⟩

lemma bounds (hf : ContinuousOn f (closure W)) {a b : ℝ}
    (hb : 0 ≤ b) (ha : ∀ x ∈ W, a ≤ w x ∧ w x ≤ b) :
    a * norm2 (volume.restrict W) f ≤ wn w W f ∧
    wn w W f ≤ b * norm2 (volume.restrict W) f := by
  constructor
  · by_cases h : 0 ≤ a
    · rw [← abs_of_nonneg h, ← Real.norm_eq_abs, ← norm2_const_smul]
      exact norm2_mono_ae (hw.mem hf) ((ae_restrict_mem hw.meas).mono fun x hx => by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h]
        gcongr
        exact (ha x hx).1.trans (le_abs_self _))
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (norm2_nonneg ..))
        (wn_nn ..)
  · exact norm2_le_mul_ae hb (hw.toArea.mem hf) ((ae_restrict_mem hw.meas).mono fun x hx => by
      rw [norm_smul, Real.norm_of_nonneg (hw.pos x (subset_closure hx)).le]
      gcongr
      exact (ha x hx).2)

-- begin internal

private lemma trim (hf : ContinuousOn f (closure W))
    (hae : ∀ᵐ x ∂(volume.restrict W), x ∈ interior W)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g, Continuous g ∧ tsupport g ⊆ interior W ∧ wn w W (g - f) < ε := by
  have : LocallyCompactSpace (interior W) := isOpen_interior.locallyCompactSpace
  choose d hd _ hs hb using fun n =>
    exists_continuousMap_one_of_isCompact_subset_isOpen
      ((isCompact_compactCovering (interior W) n).image continuous_subtype_val)
      isOpen_interior (image_subset_iff.mpr fun x _ => x.property)
  let u n x := d n x • f x
  have sup n : tsupport (u n) ⊆ interior W := (tsupport_smul_subset_left ..).trans (hs n)
  have hu n : Continuous (u n) :=
    (((d n).continuous.continuousOn.smul hf).mono (interior_subset.trans subset_closure))
      |>.continuous_of_tsupport_subset isOpen_interior (sup n)
  have lim : Tendsto (fun n => wn w W (u n - f)^2) atTop (𝓝 0) := by
    simp only [wn_sq]
    rw [← show (∫ _x in W, (0 : ℝ)) = 0 by simp]
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (norm2_int_sq (hw.mem ((hu n).continuousOn.sub hf))).1)
      (norm2_int_sq (hw.mem hf)) (fun n => .of_forall fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, norm_smul]
      gcongr
      rw [show (u n - f) x = (d n x - 1) • f x by simp [u, sub_smul], norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ?_)
      constructor <;> linarith only [(hb n x).1, (hb n x).2]
    · filter_upwards [hae] with x hx
      apply tendsto_nhds_of_eventually_eq
      obtain ⟨m, hm⟩ := exists_mem_compactCovering (⟨x, hx⟩ : interior W)
      filter_upwards [eventually_ge_atTop m] with n hn
      have hone : d n x = 1 := hd n (mem_image_of_mem _ (compactCovering_subset _ hn hm))
      simp [u, hone]
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (sq_pos_of_pos he))).exists
  exact ⟨u n, hu n, sup n, lt_of_pow_lt_pow_left₀ 2 he.le hn⟩

-- end internal

lemma smooth (hf : ContinuousOn f (closure W)) (hae : ∀ᵐ x ∂(volume.restrict W), x ∈ interior W)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g, Cpt g ∧ tsupport g ⊆ interior W ∧ wn w W (g - f) < ε := /-impl-/ by
  obtain ⟨u, hu, hs, h⟩ := trim hw hf hae (half_pos he)
  obtain ⟨δ, hd, hδ⟩ := exists_pos_mul_lt (half_pos he) (wn w W fun _ => (1 : ℝ))
  obtain ⟨g, hg, ha, ht⟩ := hu.exists_contDiff_approx ⊤ continuous_const (fun _ => hd)
  replace hs := (closure_mono ht).trans hs
  refine ⟨g, ⟨hg, hw.compact.of_isClosed_subset (isClosed_tsupport _)
    ((hs.trans interior_subset).trans subset_closure)⟩, hs, ?_⟩
  rw [← sub_add_sub_cancel g u f, ← add_halves ε]
  refine (hw.add (hg.continuous.continuousOn.sub hu.continuousOn)
    (hu.continuousOn.sub hf)).trans_lt (add_lt_add ?_ h)
  rw [mul_comm] at hδ
  refine lt_of_le_of_lt (hw.scale continuousOn_const hd.le fun x _ => ?_) hδ
  simpa [dist_eq_norm] using (ha x).le

end Charge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Retarded
