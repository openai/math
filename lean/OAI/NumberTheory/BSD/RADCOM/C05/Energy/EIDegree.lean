module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIOpt
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIContinuity

/-!
# Degree bounds and directional convergence

For closed EI optimizer degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy

variable {B : Blocks} {v : Dims B} {L : Type*} [RankLat L]
  {d : Deg L (Form v)} {e : Euler v}
  {ι : Type*} [Fintype ι]
  {f : ι → F L} {a b c z : Side v ι} {k : ℝ}
  {X Y : Form v} {x y : F L}

namespace EIGood
variable (h : d.EIGood e)
include h

lemma fd_lower_matrix (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a) :
    Form.dotEquiv.symm (e a.1) + ∑ i, a.2 i • d.fd (f i) ≤ d.fd (d.side f a).opt := by
  refine le_of_pd_tests fun Y hY => ?_
  rw [map_add, map_sum, Form.dot_comm Y (Form.dotEquiv.symm _), Form.dot_dotEquiv_symm]
  simpa using h.fd_lower hf ha hY.nonneg

omit h in
private lemma norm_aux {c t : ℝ} {i M E : Form v} (ht : 0 ≤ t)
    (hm : M ≤ (c ^ 2 * t) • i) (hl : -(‖E‖ * t) ≤ M.dot 1) :
    ‖M‖ ≤ (c ^ 2 * (‖i‖ + i.dot 1) + ‖E‖) * t := by
  calc
    ‖M‖ ≤ ‖(c ^ 2 * t) • i‖ + ‖(c ^ 2 * t) • i - M‖ := by
      let z := (c^2*t) • i
      have he : z - (z-M) = M := by abel
      exact (congrArg norm he).symm.le.trans (norm_sub_le ..)
    _ ≤ ‖(c ^ 2 * t) • i‖ + ((c ^ 2 * t) • i - M).dot 1 :=
      add_le_add le_rfl (Form.norm_le_dot_one (sub_nonneg.mpr hm))
    _ ≤ (c ^ 2 * (‖i‖ + i.dot 1) + ‖E‖) * t := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith

lemma norm_fd_opt_test : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Form v, 0 ≤ X →
    ‖d.fd (d.test X).opt‖ ≤ C * X.dot 1 := by
  obtain ⟨c, hc⟩ := h.bound
  let E : Form v := Form.dotEquiv.symm (e 1)
  let i : Form v := 1
  have hi : 0 ≤ i.dot 1 := Form.dot_nonneg zero_le_one zero_le_one
  refine ⟨c ^ 2 * (‖i‖ + i.dot 1) + ‖E‖, by positivity, fun X hX => ?_⟩
  let M := d.fd (d.test X).opt
  let t := X.dot 1
  have ht : 0 ≤ t := Form.dot_nonneg hX zero_le_one
  have hs := (hc.test hX).sigma_le
  rw [← (h.test hX).size_opt] at hs
  have hm : M ≤ (c ^ 2 * t) • i := by
    rw [sq, mul_assoc]
    exact (hc.fd_le (h.adm_opt_test hX)).trans (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hc.nonneg) zero_le_one)
  have hl : -(‖E‖ * t) ≤ M.dot 1 := calc
    _ ≤ X.dot E := (abs_le.mp (Form.abs_dot_le_of_nonneg hX E)).1
    _ = e X 1 := by rw [Form.dot_comm, Form.dot_dotEquiv_symm, h.symm]; rfl
    _ ≤ _ := by rw [Form.dot_comm M]; exact h.fd_lower_test hX zero_le_one
  exact norm_aux ht hm hl

lemma tendsto_s_quot (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun t : ℝ => ((d.side f (a+t•b)).s - (d.side f a).s) / t)
      (𝓝[>] 0) (𝓝 ((d.side f b).fd (d.side f a).opt)) := by
  have hc (t : ℝ) (ht : 0 < t) : 0 ≤ a + t • b :=
    add_nonneg ha (smul_nonneg ht.le hb)
  have ht : Tendsto (fun t : ℝ => (d.side f (a+t•b)).opt)
      (𝓝[>] 0) (𝓝 (d.side f a).opt) := by
    refine h.tendsto_opt_side hf ha (eventually_mem_nhdsWithin.mono hc)
      tendsto_const_nhds ?_
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).smul
        (tendsto_const_nhds (x := b)))
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hr.trans_le ((le_div_iff₀' ht).mpr
      (le_sub_iff_add_le'.mpr (h.direction hf ha hb (le_of_lt ht))))
  · intro r hr
    filter_upwards [self_mem_nhdsWithin, ht.eventually
      (h.eventually_fd_side_lt hf hb (h.adm_opt hf ha) hr)] with t ht hu
    have hx := h.adm_opt hf (hc t ht)
    refine lt_of_le_of_lt ?_ (hu (hx.side ..))
    apply (div_le_iff₀' ht).mpr
    have hle := (h.side f ha).obj_le (hx.side ..)
    have he := h.fd_opt hf (hc t ht)
    rw [hx.fd_side_add, fd_side_smul] at he
    rw [obj, (h.side f (hc t ht)).size_sq_opt] at hle
    linarith

lemma stronglyMeasurable_fd_opt_test [MeasurableSpace (Form v)] [OpensMeasurableSpace (Form v)]
    {J : Type*} [MeasurableSpace J] {g : J → Form v}
    (hg : Measurable g) (hn : ∀ i, 0 ≤ g i) :
    StronglyMeasurable (fun i => d.fd (d.test (g i)).opt) := by
  borelize (F L)
  refine h.stronglyMeasurable_fd ?_ (fun i => h.adm_opt_test (hn i))
  let u : Ici (0 : Form v) → F L := fun X => (d.test X).opt
  have hu : Continuous u :=
    continuousOn_iff_continuous_domRestrict.mp h.continuousOn_opt_test
  have hg' : Measurable (fun i => (⟨g i, hn i⟩ : Ici (0 : Form v))) :=
    hg.subtype_mk
  change Measurable (u ∘ (fun i => (⟨g i, hn i⟩ : Ici (0 : Form v))))
  exact hu.measurable.comp hg'

end EIGood

end OAI.NumberTheory.BSD.RADCOM.Deg
