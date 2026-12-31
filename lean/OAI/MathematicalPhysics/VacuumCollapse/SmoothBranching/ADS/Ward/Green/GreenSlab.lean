module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Green.GreenWild
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereDivergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Green identities and the temporal pairing

We start with Stokes on a truncated time slab. There is no flux
contribution from the time boundary by periodicity.

Taking limits, if the divergence of a physical current is integrable,
the total boundary flux must tend to its slab integral. If the current
has at worst a pole, we can read off this limit
as the constant Laurent coefficient of the flux, integrated over
the wall. This doesn't require knowing pointwise behavior of the
more divergent terms.

We use this to prove the Green identities needed for the vertex,
and some properties of the temporal pairing. This file supplies
`GreenTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Green

set_option autoImplicit false

-- Internal lemmas under common assembly hypotheses.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open RSec hiding Free
open Filter MeasureTheory Ext Cal
open WAction hiding N
open Ext.EE.Spot
open Collar (z)
open FG hiding wall
open scoped Real ContDiff Topology Matrix Matrix.Norms.Elementwise

variable [Collar.Theory] [WAction.Theory] [FG.Theory]

open Set

variable {x : V 4}

abbrev I : Set ℝ := Ioc 0 (2*π)
abbrev Ic : Set ℝ := Icc 0 (2*π)
abbrev box (B : Set (V 3)) : Set (V 4) := {x | x 0 ∈ I ∧ sp x ∈ B}
abbrev tx4 (p : ℝ × V 3) : V 4 := tx p.1 p.2

variable {B : Set (V 3)} {r : ℝ}

lemma ms_box (h : MeasurableSet B) : MeasurableSet (box B) :=
  (measurable_pi_apply 0 measurableSet_Ioc).inter (continuous_sp.measurable h)

lemma tx_map (h : MeasurableSet B) :
    MeasurePreserving tx4 ((volume.restrict I).prod (volume.restrict B))
      (volume.restrict (box B)) ∧ MeasurableEmbedding tx4 := by
  have e : tx4 = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (3+1) => ℝ) 0).symm := by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact funext fun p => (Fin.insertNth_zero (α := fun _ => ℝ) p.1 p.2).symm
  have m : MeasurePreserving tx4 volume volume := by
    rw [e]
    exact (volume_preserving_piFinSuccAbove ..).symm _
  have s : tx4 ⁻¹' box B = I ×ˢ B := by ext; simp [tx4, box]
  rw [Measure.prod_restrict, ← s]
  exact ⟨m.restrict_preimage (ms_box h), e ▸ MeasurableEquiv.measurableEmbedding _⟩

lemma slab_box : Dia.slab = box (interior disk) := by
  ext; simp [Dia.slab, defZ_pos, box, I]

lemma ms_slab : MeasurableSet Dia.slab := slab_box ▸ ms_box isOpen_interior.measurableSet

section Geometry
open SmoothBranching.Extensions

variable {f : V 4 → ℂ}

lemma by_time (hB : MeasurableSet B) (hf : IntegrableOn f (box B)) :
    (∫ x in box B, f x) = ∫ t in I, ∫ y in B, f (tx t y) := by
  obtain ⟨a, b⟩ := tx_map hB
  exact (a.integral_comp b f).symm.trans (integral_prod _ (a.integrable_comp_of_integrable hf))

lemma by_space (hB : MeasurableSet B) (hf : IntegrableOn f (box B)) :
    (∫ x in box B, f x) = ∫ y in B, ∫ t in I, f (tx t y) := by
  obtain ⟨a, b⟩ := tx_map hB
  exact (a.integral_comp b f).symm.trans
    (integral_prod_symm _ (a.integrable_comp_of_integrable hf))

abbrev boxC (B : Set (V 3)) : Set (V 4) := {x | x 0 ∈ Ic ∧ sp x ∈ B}

lemma box_sub : box B ⊆ boxC B := fun _ hx => ⟨Ioc_subset_Icc_self hx.1, hx.2⟩

lemma box_compact (h : IsCompact B) : IsCompact (boxC B) := by
  exact (txCLE 3).symm.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod h)

lemma box_integrable (h : IsCompact B) (hf : ∀ x, sp x ∈ B → ContinuousAt f x) :
    IntegrableOn f (box B) :=
  (ContinuousOn.integrableOn_compact (box_compact h)
    (fun x hx => (hf x hx.2).continuousWithinAt)).mono_set box_sub

lemma slab_sub : Dia.slab ⊆ box disk :=
  slab_box ▸ fun _ h => ⟨h.1, interior_subset h.2⟩

lemma finite_slab : volume Dia.slab < ⊤ :=
  (measure_mono (slab_sub.trans box_sub)).trans_lt (box_compact isCompact_disk).measure_lt_top

lemma slab_integrable (h : ∀ x ∈ tube, ContinuousAt f x) : IntegrableOn f Dia.slab :=
  (box_integrable isCompact_disk h).mono_set slab_sub

lemma later_tx (s t) (y : V 3) : later s (tx t y) = tx (t+s) y := by
  simp [later]

lemma P0 : 0 ≤ 2*π := by positivity

lemma slab_shift (s : ℝ) {g : V 4 → ℂ}
    (hf : IntegrableOn f Dia.slab) (hg : IntegrableOn g Dia.slab)
    (hp : ∀ x, 0 < z x → f (later (2*π) x) = f x)
    (e : ∀ x, 0 < z x → g x = f (later s x)) :
    (∫ x in Dia.slab, g x) = ∫ x in Dia.slab, f x := by
  have m : MeasurableSet (interior disk) := isOpen_interior.measurableSet
  rw [slab_box] at hf hg ⊢
  rw [by_space m hg, by_space m hf]
  refine setIntegral_congr_fun m fun y hy => ?_
  have d t : 0 < z (tx t y) := defZ_pos.mpr (by rwa [sp_tx])
  have p : Function.Periodic (fun t => f (tx t y)) (2*π) :=
    fun t => by dsimp only; rw [← later_tx]; exact hp _ (d t)
  simp_rw [fun t => e _ (d t), later_tx]
  rw [← intervalIntegral.integral_of_le P0, ← intervalIntegral.integral_of_le P0,
    intervalIntegral.integral_comp_add_right (fun t => f (tx t y)) s, zero_add,
    add_comm _ s, p.intervalIntegral_add_eq s 0, zero_add]

def wallBox : Set cyl := Ic ×ˢ univ

lemma wall_compact : IsCompact wallBox := isCompact_Icc.prod isCompact_univ

lemma wallVol_eq : Dia.wallVol = (volume.prod area2).restrict wallBox := by
  rw [wallBox, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  rfl

lemma wall_integrable {g : cyl → ℂ} (h : Continuous g) : Integrable g Dia.wallVol := by
  rw [wallVol_eq]
  exact h.continuousOn.integrableOn_compact wall_compact

/-! ## Truncated Stokes -/

abbrev ball (r : ℝ) : Set (V 3) := rad ⁻¹' Iic r
abbrev cut (r : ℝ) := box (ball r)

lemma ball_compact (r) : IsCompact (ball r) := isCompact_rad_le r

abbrev Curr := V 4 → Fin 4 → ℂ

variable {j : Curr}

def spatial (j : Curr) (x : V 4) : ℂ :=
  ∑ i : Fin 3, pd i.succ j x i.succ

def normalJ (j : Curr) (r : ℝ) (p : cyl) : ℂ :=
  ∑ i : Fin 3, p.2.1 i • j (tx p.1 (r • p.2.1)) i.succ

section Stokes

variable (sm : ∀ x, sp x ∈ ball r → ContDiffAt ℝ 1 j x)

include sm

lemma pd_cts (a : sp x ∈ ball r) (i : Fin 4) :
    ContinuousAt (fun y => pd i j y i) x :=
  (continuous_apply _).continuousAt.comp
    (((sm x a).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)

lemma sm_tx (t) {y} (hy : y ∈ ball r) : ContDiffAt ℝ 1 j (tx t y) :=
  sm _ (by rwa [sp_tx])

lemma in_space (hr : 0 ≤ r) (t : ℝ) :
    (∫ y in ball r, spatial j (tx t y)) =
      r^2 • ∫ w, normalJ j r (t, w) ∂area2 := by
  let F (y : V 3) (i : Fin 3) := j (tx t y) i.succ
  have s y (hy : y ∈ ball r) : ContDiffAt ℝ 1 F y :=
    contDiffAt_pi.mpr fun _ =>
      (contDiffAt_pi.mp (sm_tx sm t hy) _).comp y (contDiffAt_const.tx contDiffAt_id)
  refine Eq.trans ?_ (sph.ball_div (n := 2) hr s)
  refine setIntegral_congr_fun (ball_compact r).measurableSet fun y hy =>
    Finset.sum_congr rfl fun i _ => ?_
  have d := sm_tx sm t hy
  calc
    _ = pd i.succ (fun x => j x i.succ) (tx t y) :=
         (pd_apply (d.differentiableAt one_ne_zero) _).symm
    _ = pd i (fun y => F y i) y :=
         (pd_tx_right ((contDiffAt_pi.mp d _).differentiableAt one_ne_zero) i).symm
    _ = _ := pd_apply ((s y hy).differentiableAt one_ne_zero) _

lemma in_side (hr : 0 ≤ r) : Integrable (normalJ j r) Dia.wallVol := by
  refine wall_integrable (continuous_iff_continuousAt.mpr fun p => ?_)
  have h : r • p.2.1 ∈ ball r := by
    change rad (r • sph.incl p.2) ≤ r
    rw [rad_smul, sph.rad_incl, abs_of_nonneg hr, mul_one]
  have c : ContinuousAt (fun q : cyl => q.2.1) p :=
    continuous_subtype_val.continuousAt.comp continuousAt_snd
  exact tendsto_finsetSum _ fun i _ =>
    ((continuous_apply _).continuousAt.comp c).smul
      ((contDiffAt_pi.mp (sm_tx sm p.1 h) _).continuousAt.comp_of_eq
        (continuousAt_fst.tx (c.const_smul r)) rfl)

lemma split_div (a : sp x ∈ ball r) :
    WAction.div j x = pd 0 j x 0 + spatial j x := by
  change ∑ i, dv j x i i = _
  have h (i : Fin 4) : dv j x i i = pd i j x i :=
    pd_apply ((sm _ a).differentiableAt one_ne_zero) i
  simp_rw [h]
  rw [Fin.sum_univ_succ]
  rfl

lemma in_time (lp : ∀ x, sp x ∈ ball r → j (later (2*π) x) = j x)
    {y} (hy : y ∈ ball r) : (∫ t in I, pd 0 j (tx t y) 0) = 0 := by
  have a t : sp (tx t y) ∈ ball r := by rwa [sp_tx]
  have d t : HasDerivAt (fun t => j (tx t y) 0) (pd 0 j (tx t y) 0) t := by
    rw [← pd_apply ((sm_tx sm t hy).differentiableAt one_ne_zero)]
    exact hasDerivAt_tx_left ((contDiffAt_pi.mp (sm_tx sm t hy) _).differentiableAt one_ne_zero)
  have h := lp _ (a 0)
  rw [later_tx, zero_add] at h
  rw [← intervalIntegral.integral_of_le P0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t), h, sub_self]
  exact ContinuousOn.intervalIntegrable fun t _ =>
    ((pd_cts sm (a t) 0).comp_of_eq (continuousAt_id.tx continuousAt_const) rfl).continuousWithinAt

lemma truncated (hr : 0 ≤ r)
    (lp : ∀ x, sp x ∈ ball r → j (later (2*π) x) = j x) :
    (∫ x in cut r, WAction.div j x) = r^2 • ∫ p, normalJ j r p ∂Dia.wallVol := by
  have ms := (ball_compact r).measurableSet
  have i := box_integrable (ball_compact r) (fun _ h => pd_cts sm h 0)
  have k : IntegrableOn (spatial j) (cut r) := box_integrable (ball_compact r)
    (fun _ h => tendsto_finsetSum _ fun _ _ => pd_cts sm h _)
  rw [setIntegral_congr_fun (ms_box ms) (fun x hx => split_div sm hx.2),
    integral_add i k, by_space ms i, by_time ms k,
    setIntegral_congr_fun ms (fun y hy => in_time sm lp hy), integral_zero, zero_add]
  simp_rw [in_space sm hr]
  rw [integral_smul]
  exact congrArg _ (integral_prod _ (in_side sm hr)).symm

end Stokes

lemma ball_in (hr : r < 1) (a : sp x ∈ ball r) : 0 < z x :=
  defZ_pos.mpr (mem_interior_disk.mpr (lt_of_le_of_lt a hr))

lemma cut_sub (hr : r < 1) : cut r ⊆ Dia.slab :=
  fun _ h => ⟨h.1, ball_in hr h.2⟩

lemma ms_cut (r) : MeasurableSet (cut r) := ms_box (ball_compact r).measurableSet

lemma cut_limit (h : IntegrableOn f Dia.slab) :
    Tendsto (fun r => ∫ x in cut r, f x) (𝓝[<] 1) (𝓝 (∫ x in Dia.slab, f x)) := by
  have e : Tendsto (fun r => ∫ x in Dia.slab, (cut r).indicator f x)
      (𝓝[<] 1) (𝓝 (∫ x in Dia.slab, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun r => h.aestronglyMeasurable.indicator (ms_cut r))
      (.of_forall fun _ => .of_forall fun x => norm_indicator_le_norm_self _ _)
      h.norm ((ae_restrict_mem ms_slab).mono fun x hx => ?_)
    have a := mem_interior_disk.mp (defZ_pos.mp hx.2)
    exact tendsto_const_nhds.congr' ((eventually_nhdsWithin_of_eventually_nhds
      (le_mem_nhds a)).mono fun r hr => (indicator_of_mem (show x ∈ cut r from ⟨hx.1, hr⟩) f).symm)
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [setIntegral_indicator (ms_cut r), inter_eq_self_of_subset_right (cut_sub hr)]

lemma ysmall : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ∧ |y| < 2 ∧ Collar.rad y < 1 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with y hy
  obtain ⟨a, b⟩ := hy
  exact ⟨a, by rwa [abs_of_pos a], (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma rad_tends : Tendsto Collar.rad (𝓝[>] (0 : ℝ)) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ysmall.mono fun _ h => h.2.2⟩
  rw [← FG.rad_zero]
  exact (niceAt_real.mp (nice_rad (by norm_num))).continuousAt.continuousWithinAt

/-! ## Integration of Laurent coefficients -/

section Laurent

variable {F : ℝ → V 4 → ℂ}

def peel (F : ℝ → V 4 → ℂ) (s : ℝ) (x : V 4) : ℂ :=
  if s = 0 then coeff 1 (fun t => F t x) 0 else s⁻¹ • (F s x - F 0 x)

lemma peel_eq (s : ℝ) (x : V 4) :
    F s x - F 0 x = s • peel F s x := by
  by_cases e : s = 0 <;> simp [peel, e]

lemma peel_calc (a : niceJoint F 0 x) {G} (b : niceJoint G 0 x)
    (e : ∀ᶠ t in hoodAt 0, F t x - F 0 x = t • G t x) (n : ℕ) :
    coeff (n+1) (fun t => F t x) 0 = coeff n (fun t => G t x) 0 := by
  have h := coeff_congr (g := fun t => t • G t x) (a.time.sub (.const _)) e (n+1)
  rwa [coeff_sub a.time (.const _), coeff_succ_const, sub_zero,
    coeff_succ_id_smul b.time, zero_smul, zero_add] at h

lemma nice_peel (a : niceJoint F 0 x) : niceJoint (peel F) 0 x := by
  obtain ⟨G, b, e⟩ := joint_factor_once (a.sub a.space.toJoint)
    (.of_forall fun _ => sub_self _)
  refine b.congr ?_
  filter_upwards [e, a.eventually, b.eventually, hoodJoint_hoodJoint e] with ⟨t,y⟩ h A B E
  dsimp only at *
  unfold peel
  split
  · subst t; simpa only [coeff_zero] using (peel_calc A B (hoodJoint_time.eventually E) 0).symm
  · rw [h, inv_smul_smul₀ ‹_›]

def wallAvg (F : ℝ → V 4 → ℂ) (t : ℝ) : ℂ :=
  ∫ p, F t (cylMap p) ∂Dia.wallVol

lemma cylC : Continuous cylMap :=
  continuous_fst.tx (continuous_subtype_val.comp continuous_snd)

lemma avg_info (h : ∀ p, niceJoint F 0 (cylMap p)) :
    ContinuousAt (wallAvg F) 0 ∧
    ∀ᶠ t in 𝓝 0, Integrable (fun p => F t (cylMap p)) Dia.wallVol := by
  have d : Continuous (fun z : ℝ × cyl => (z.1, cylMap z.2)) :=
    continuous_fst.prodMk (cylC.comp continuous_snd)
  have c t p (a : niceJoint F t (cylMap p)) :
      ContinuousAt (fun q => F t (cylMap q)) p :=
    a.space.smoothNear.continuousAt.comp cylC.continuousAt
  have cs t (a : ∀ p ∈ wallBox, niceJoint F t (cylMap p)) :
      ContinuousOn (fun p => F t (cylMap p)) wallBox :=
    fun _ hp => (c _ _ (a _ hp)).continuousWithinAt
  obtain ⟨C, hC⟩ := wall_compact.exists_bound_of_continuousOn (cs _ fun p _ => h p)
  have e : ∀ᶠ t in 𝓝 0, ∀ p ∈ wallBox,
      niceJoint F t (cylMap p) ∧ ‖F t (cylMap p)‖ ≤ C+1 := by
    refine wall_compact.eventually_forall_of_forall_eventually fun p hp => ?_
    have s := (h p).eventually
    rw [hoodJoint_real] at s
    exact (d.tendsto (0,p)).eventually (s.and ((niceJoint_real.mp (h p)).continuousAt.norm
      (ge_mem_nhds ((hC _ hp).trans_lt (lt_add_one C)))))
  unfold wallAvg
  rw [wallVol_eq]
  refine and_iff_right_of_imp ?_ |>.mpr (e.mono fun t ht =>
    (cs _ fun p hp => (ht p hp).1).integrableOn_compact wall_compact)
  intro i
  exact continuousAt_of_dominated (i.mono fun _ hi => hi.aestronglyMeasurable)
    (e.mono fun _ ht => (ae_restrict_mem wall_compact.measurableSet).mono
      fun p hp => (ht p hp).2)
    ((continuousOn_const (c := C+1)).integrableOn_compact wall_compact)
    (.of_forall fun p => (niceAt_real.mp (h p).time).continuousAt)

lemma avg_coeff (h : ∀ p, niceJoint F 0 (cylMap p)) {c : ℂ} {n : ℕ}
    (l : Tendsto (fun y => (y^n)⁻¹ • wallAvg F y) (𝓝[>] 0) (𝓝 c)) :
    c = ∫ p, coeff n (fun y => F y (cylMap p)) 0 ∂Dia.wallVol := by
  induction n generalizing F with
  | zero =>
    simp only [pow_zero, inv_one, one_smul] at l
    simp only [coeff_zero]
    exact tendsto_nhds_unique l (avg_info h).1.continuousWithinAt
  | succ n ih =>
    obtain ⟨a, i⟩ := avg_info h
    have z : wallAvg F 0 = 0 := by
      have m := ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow (n+1)).smul l
      rw [zero_pow n.succ_ne_zero, zero_smul] at m
      exact tendsto_nhds_unique a.continuousWithinAt (m.congr' (ysmall.mono fun y h =>
        smul_inv_smul₀ (pow_ne_zero _ h.1.ne') _))
    have b p := nice_peel (h p)
    simp_rw [fun p => peel_calc (h p) (b p) (.of_forall fun _ => peel_eq ..) n]
    refine ih b (l.congr' ?_)
    filter_upwards [ysmall, eventually_nhdsWithin_of_eventually_nhds i] with y hy hi
    have e : wallAvg F y - wallAvg F 0 = y • wallAvg (peel F) y := by
      rw [wallAvg, wallAvg, ← integral_sub hi i.self_of_nhds]
      simp_rw [peel_eq y]
      exact integral_smul _ _
    rw [z, sub_zero] at e
    rw [e, pow_succ', mul_inv_rev, mul_smul, inv_smul_smul₀ hy.1.ne']

end Laurent

/-! ## Currents with a pole -/

def pole (n : ℕ) (j : Curr) : Curr := fun x => ((z x)^n)⁻¹ • j x

def divPole (n : ℕ) (j : Curr) (x : V 4) : ℂ :=
  z x • WAction.div j x - n * (dz ℂ z x ⬝ᵥ j x)

lemma pole_div (n : ℕ) (a : z x ≠ 0) (h : niceV j x) :
    WAction.div (pole n j) x = ((z x)^(n+1))⁻¹ • divPole n j x := by
  unfold divPole WAction.div dotProduct
  rw [Finset.smul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change D i (fun y => ((z y)^n)⁻¹ • j y i) x =
    _ • (z x • D i (fun y => j y i) x - _)
  have b := zNice x
  rw [D_smul ((b.pow n).inv (pow_ne_zero _ a)) (h i),
    D_inv (b.pow n) (pow_ne_zero _ a), D_pow b]
  rw [dz, D_map b, Complex.coe_algebraMap]
  simp only [Complex.real_smul]
  push_cast
  have e : ((z x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast a
  cases n <;> simp only [pow_succ, Nat.add_sub_cancel] <;> field_simp <;> ring

def atY (y : ℝ) (x : V 4) := Collar.pt y (x 0) (sp x)

def out (n : ℕ) (j : Curr) (y : ℝ) (x : V 4) : ℂ :=
  (Collar.rad y ^ 2 * Collar.co y ^ n) • ∑ i : Fin 3, sp x i • j (atY y x) i.succ

lemma atY_zero (x : V 4) : atY 0 x = x := by rw [atY, pt_zero]; exact tx_sp _

lemma out_nice (n : ℕ) (h : niceV j x) : niceJoint (out n j) 0 x := by
  have a : |(0 : ℝ)| < 2 := by norm_num
  have b : niceJointV atY 0 x :=
    nice_pt (p := stamp 0 x) (nice_proj none) a (nice_proj (some 0))
      (fun i => nice_proj (some i.succ))
  rw [← atY_zero x] at h
  exact (((nice_rad a).pow _).mul (nice_co.pow _)).toJoint.smul
    (niceJoint_sum fun i => (nice_proj i.succ).toJoint.smul ((h _).compJoint b))

lemma sp_cyl (p : cyl) : sp (cylMap p) = p.2.1 := sp_tx ..

lemma atY_cyl (p : cyl) (y) : atY y (cylMap p) = Collar.pt y p.1 p.2.1 := by
  rw [atY, sp_cyl]; rfl

lemma out_coeff {n} (p : cyl) (h : OrderV (n+1) j (cylMap p)) :
    coeff n (fun y => out n j y (cylMap p)) 0 = 0 := by
  have a := ((nice_co.inv (Collar.co_pos (0:ℝ)).ne').pow (n+1)).smul
    (out_nice n h.strip).time
  refine (coeff_congr (out_nice n h.nice).time ?_ n).trans
    ((coeff_pow_smul a n (n+1)).trans (ite_eq_right (by omega)))
  filter_upwards [abs_eventually (by norm_num : |(0:ℝ)| < 2),
    (tendsto_pt (t := p.1) (w := p.2.1)).eventually h.eqn] with y hy he
  unfold out
  rw [atY_cyl, he, z_pt_eq hy (wall_unit p)]
  simp_rw [Pi.smul_apply, smul_comm (sp (cylMap p) _) ((y * _) ^ _), ← Finset.smul_sum]
  rw [smul_comm (_ * Collar.co y ^ n), mul_pow y, mul_smul]

lemma normal_pole {y : ℝ} (hy : |y| < 2) (n) (p : cyl) :
    Collar.rad y ^ 2 • normalJ (pole n j) (Collar.rad y) p =
      (y^n)⁻¹ • out n j y (cylMap p) := by
  unfold normalJ pole out
  rw [atY_cyl, sp_cyl,
    show tx p.1 (Collar.rad y • p.2.1) = Collar.pt y p.1 p.2.1 from rfl,
    z_pt_eq hy (wall_unit p)]
  simp_rw [Pi.smul_apply, smul_comm (p.2.1 _) (_ ^ _)⁻¹, ← Finset.smul_sum]
  rw [← mul_smul, ← mul_smul, mul_pow y, mul_inv, inv_pow, inv_inv, mul_left_comm]

def stays (j : Curr) : Prop := ∀ x ∈ tube, j (later (2*π) x) = j x

lemma stokes (n : ℕ) (h : ∀ x ∈ tube, niceV j x) (p : stays j)
    (e : ∀ x, 0 < z x → ((z x)^(n+1))⁻¹ • divPole n j x = f x)
    (i : IntegrableOn f Dia.slab) :
    (∫ x in Dia.slab, f x) =
      ∫ q, coeff n (fun y => out n j y (cylMap q)) 0 ∂Dia.wallVol := by
  refine avg_coeff (fun q => out_nice n (h _ (wall_in q)))
    (((cut_limit i).comp rad_tends).congr' ?_)
  filter_upwards [ysmall] with y hy
  dsimp only [Function.comp]
  have a := hy.2.1
  have b := hy.2.2
  have d : EqOn f (WAction.div (pole n j)) (cut (Collar.rad y)) := by
    intro x hx
    have c := ball_in b hx.2
    exact ((pole_div n c.ne' (h x (zin c))).trans (e x c)).symm
  rw [setIntegral_congr_fun (ms_cut _) d,
    truncated _ (Collar.rad_pos a).le, wallAvg, ← integral_smul, ← integral_smul]
  · simp_rw [normal_pole a]
  · intro x hx
    unfold pole
    rw [z_later, p x (zin (ball_in b hx))]
  · intro x hx
    have c := ball_in b hx
    exact (niceV_real.mp ((h x (zin c)).smul_base (((zNice x).pow n).inv
      (pow_ne_zero n c.ne')))).contDiffAt.of_le (by simp)

lemma stokes_zero (n : ℕ) (h : ∀ x ∈ tube, OrderV (n+1) j x) (p : stays j)
    (e : ∀ x, 0 < z x → ((z x)^(n+1))⁻¹ • divPole n j x = f x)
    (i : IntegrableOn f Dia.slab) :
    (∫ x in Dia.slab, f x) = 0 := by
  rw [stokes n (fun x hx => (h x hx).nice) p e i]
  simp_rw [fun q => out_coeff q (h _ (wall_in q)), integral_zero]

end Geometry

/-! ## Voting -/

def score (h f : TDisk) : ℂ := ∫ x in Dia.slab, vote h f x

def Pays (h f : TDisk) (u : ℂ) : Prop :=
  IntegrableOn (vote h f) Dia.slab ∧ score h f = u

variable {h k g f : TDisk} {u v : ℂ} {m n : ℕ}

lemma Wild.pays (a : Wild m h) (b : Wild n f) (l : 4 ≤ m+n) :
    Pays h f (score h f) := by
  have s := slab_integrable fun x hx =>
    (((a.order _ hx).pair (b.order _ hx)).mono l).strip.smoothNear.continuousAt
  refine ⟨s.congr_fun ?_ ms_slab, rfl⟩
  exact fun x hx => strip_of_ne hx.2.ne'

lemma vote_comm (h f : TDisk) : vote h f = vote f h := by
  ext; unfold vote; rw [EE.pair_comm]

namespace Pays

lemma unique (a : Pays h f u) (b : Pays h f v) : u = v := a.2.symm.trans b.2

lemma comm (a : Pays h f u) : Pays f h u := by
  unfold Pays score; rw [vote_comm]; exact a

lemma congr (a : Pays h f u) (e : ∀ x, 0 < z x → f x = g x) : Pays h g u := by
  have d : EqOn (vote h f) (vote h g) Dia.slab :=
    fun x hx => by unfold vote; rw [e _ hx.2]
  exact ⟨a.1.congr_fun d ms_slab, (setIntegral_congr_fun ms_slab d.symm).trans a.2⟩

lemma zero : Pays h 0 0 := by
  have e : vote h 0 = 0 := by funext x; simp [vote, EE.pair_zero]
  unfold Pays score; rw [e]
  exact ⟨integrable_zero .., integral_zero _ _⟩

lemma free (a : Free f) : Pays h (L f) 0 :=
  zero.congr fun _ hx => (a _ hx).symm

lemma smul (a : Pays h f u) (c : ℂ) : Pays h (c • f) (c*u) := by
  have e : vote h (c • f) = c • vote h f := by
    funext x; simp only [vote, Pi.smul_apply, EE.pair_smul]; exact smul_comm (_ : ℝ) c (_ : ℂ)
  unfold Pays score; rw [e, ← a.2]
  exact ⟨a.1.smul _, integral_smul c (vote h f)⟩

lemma neg (a : Pays h f u) : Pays h (-f) (-u) := by simpa using a.smul (-1)

lemma add (a : Pays h f u) (b : Pays h g v) : Pays h (f+g) (u+v) := by
  have e : vote h (f+g) = vote h f + vote h g := by
    funext x; simp [vote, EE.pair_add, smul_add]
  unfold Pays score; rw [e, ← a.2, ← b.2]
  exact ⟨a.1.add b.1, integral_add a.1 b.1⟩

end Pays

lemma divP (j : Curr) : divPole 3 j = divW z j := by
  funext x; unfold divPole divW; norm_num

/-! ## Green symmetry -/

abbrev J (h k : TDisk) : Curr := W z volB baseB h k

lemma J_high (a : Wild m h) (b : Wild n k) (x) (hx : x ∈ tube) :
    OrderV (m+n) (J h k) x :=
  graded_W nice_base det_base_ne (muVol x).1 (a.order _ hx) (b.order _ hx)

lemma J_lp (a : Good m h) (b : Good n k) : stays (J h k) := by
  intro x hx
  unfold J W
  rw [data_later, a.wjet_loop hx, b.wjet_loop hx]

lemma J_div (a : Wild m h) (b : Wild n k) (x) (hx : 0 < z x) :
    divW z (J h k) x = EE.pair (L k x) (h x) - EE.pair (L h x) (k x) :=
  (ward hx).div_W (a.sym _ (zin hx)) (b.sym _ (zin hx))

lemma swap_aux (a : Pays h f u) (b : Pays k g v) {j : Curr}
    (o : ∀ x ∈ tube, OrderV 4 j x) (p : stays j)
    (e : ∀ x, 0 < z x → divW z j x = EE.pair (f x) (h x) - EE.pair (g x) (k x)) :
    u = v := by
  rw [← a.2, ← b.2, score, score, ← sub_eq_zero, ← integral_sub a.1 b.1]
  refine stokes_zero 3 o p (fun x hx => ?_) (a.1.sub b.1)
  rw [divP, e x hx, smul_sub, EE.pair_comm (f _), EE.pair_comm (g _)]
  rfl

lemma Good.pays (a : Good m h) (b : Good n f) (l : 4 ≤ m+n) :
    Pays h f (score h f) := a.toWild.pays b.toWild l

lemma recip (a : Good m h) (b : Good n k) (l : 4 ≤ m+n) :
    score h (L k) = score k (L h) :=
  swap_aux (a.pays b.lin l) (b.pays a.lin (by omega))
    (fun _ hx => (J_high a.toWild b.toWild _ hx).mono l)
    (J_lp a b) (J_div a.toWild b.toWild)

lemma test_free (a : Good m h) (b : Good n k) (l : 4 ≤ m+n) (d : Free h) :
    Pays h (L k) 0 := by
  have e := a.pays b.lin l
  rwa [recip a b l, (Pays.free (h := k) d).2] at e

lemma recipM {s} (a : Good m h) (b : Good n k) (c : Good s g) (l : 4 ≤ m+n+s) :
    score h (M k g) = score k (M h g) := by
  rw [M_swap k g, M_swap h g]
  refine swap_aux (j := dW z volB baseB g h k)
    (a.pays (c.mix b) (by omega)) (b.pays (c.mix a) (by omega)) ?_ ?_ ?_
  · exact fun x hx => (graded_dW nice_base det_base_ne (muVol x).1
      (c.order _ hx) (a.order _ hx) (b.order _ hx)).mono (by omega)
  · intro x hx; unfold dW
    rw [data_later, c.wjet_loop hx, a.wjet_loop hx, b.wjet_loop hx]
  · intro x hx
    have i := zin hx
    exact (ward hx).div_dW (c.sym _ i) (a.sym _ i) (b.sym _ i)

lemma recipN {s t} (a : Good m h) (b : Good n k) (c : Good s g) (d : Good t f)
    (l : 4 ≤ m+n+s+t) :
    score f (N h k g) = score h (N k g f) := by
  rw [N_cycle h]
  refine swap_aux (j := d2W z volB baseB k g f h)
    (d.pays (b.cub c a) (by omega)) (a.pays (b.cub c d) (by omega)) ?_ ?_ ?_
  · exact fun x hx => (graded_d2W nice_base det_base_ne (muVol x).1
      (b.order _ hx) (c.order _ hx) (d.order _ hx) (a.order _ hx)).mono (by omega)
  · intro x hx; unfold d2W
    rw [data_later, b.wjet_loop hx, c.wjet_loop hx, d.wjet_loop hx, a.wjet_loop hx]
  · intro x hx
    have i := zin hx
    exact (ward hx).div_d2W (b.sym _ i) (c.sym _ i) (d.sym _ i) (a.sym _ i)

lemma cm_edge : Cm cyl ∞ edge := by
  rw [← show wall baseB = edge from funext wall_base]
  exact fun p => (cm_pos p).postcomp
    (niceJointM_real.mp (nice_wall (E := ℂ) nice_base)).contDiffAt

lemma cont_charge {a b : TWall} (ha : Continuous a) (hb : Continuous b) :
    Continuous (charge a b) :=
  (((ha.mul cm_edge.continuous).mul hb).mul cm_edge.continuous).matrix_trace

lemma ic (a : Gentle h) (b : Gentle k) :
    Integrable (charge (corner h) (wall k)) Dia.wallVol :=
  wall_integrable (cont_charge (corner_cont a) (wall_cont b))

def coins (h k : TDisk) : ℂ := ∫ p, charge (corner h) (wall k) p ∂Dia.wallVol

lemma sand_sym {a b : CM 3} (ha : a.IsSymm) (hb : b.IsSymm) :
    (a*b*a).IsSymm := by
  simp [Matrix.IsSymm, ha.eq, hb.eq, mul_assoc]

lemma stress_charge (a : Gentle h) (k : TDisk) (p : cyl) :
    EE.pair (stress (wall baseB p) (corner h p)) (wall k p) =
      charge (corner h) (wall k) p := by
  have d := edge_symm p
  rw [stress, wall_base, edge_inv, ← tr_pair d, corner_tf a p, zero_smul, sub_zero, EE.raise]
  rw [← tr_pair (sand_sym d (corner_symm a p)), charge,
    Matrix.trace_mul_comm _ (edge p)]
  simp only [mul_assoc]

lemma part (a : Gentle h) (b : Gentle k) (p : cyl) :
    coeff 3 (fun y => out 3 (J h k) y (cylMap p)) 0 =
      -3 * (charge (corner h) (wall k) p - charge (corner k) (wall h) p) := by
  have e : (fun y => out 3 (J h k) y (cylMap p)) = outW h k p.1 p.2.1 := by
    funext y
    unfold out outW J dotProduct
    rw [atY_cyl, sp_cyl, mu_eq]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [Collar.put_succ, Complex.real_smul]
  rw [e, ← stress_charge a, ← stress_charge b]
  exact (FG.Theory.finite_part (wall_unit p)
    (.of_sym ((mild a).sym _ (wall_in p)))
    (.of_sym ((mild b).sym _ (wall_in p)))
    (.of_forall fun t w hw => a.soft (wpt t w hw))
    (.of_forall fun t w hw => b.soft (wpt t w hw))).three

lemma green_full (a : Gentle h) (b : Gentle k) (A : Pays h (L k) u) (B : Pays k (L h) v) :
    u - v = -3 * (coins h k - coins k h) := by
  rw [← A.2, ← B.2, score, score, ← integral_sub A.1 B.1]
  have x := mild a
  have y := mild b
  rw [stokes (f := fun q => vote h (L k) q - vote k (L h) q) 3
    (fun _ hx => (J_high x.toWild y.toWild _ hx).nice)
    (J_lp x y) _ (A.1.sub B.1)]
  · simp_rw [part a b]
    rw [integral_const_mul, integral_sub (ic a b) (ic b a)]
    rfl
  · intro q hq
    rw [divP, J_div x.toWild y.toWild q hq, smul_sub]
    rw [EE.pair_comm (L k q), EE.pair_comm (L h q)]
    rfl

lemma Pays.pair (a : Pays h (M f g) u) (e : PairEq f g k) :
    Pays h (L k) (-u) :=
  a.neg.congr fun _ hx => (eq_neg_of_add_eq_zero_left (e _ hx)).symm

theorem greenTheory : GreenTheory where
  gentle_add := gentle_add
  gentle_sub := gentle_sub
  normal_gentle := mild_of_normal
  corner_deck := corner_deck
  corner_odd := corner_odd
  wall_deck _ := wall_deck
  corner_cont := corner_cont
  corner_symm := corner_symm
  corner_tf := corner_tf
  corner_add := corner_add
  corner_sub := corner_sub
  integrable_charge := ic
  integrableMv a b c := ((mild a).pays ((good b).mix (good c)) (by decide)).1
  integrableMv' a b c := ((good b).pays ((mild a).mix (good c)) (by decide)).1
  greenM a b c := recipM (mild a) (good b) (good c) (by decide)
  green {h k} a b c d := by
    change coins h k = coins k h
    linear_combination green_full a b (.free d) (.free c) / 3
  greenPair {h k f g} a b c d s t e := by
    have q := ((mild a).pays ((good s).mix (good t)) (by decide)).pair e
    have z : coins k h = 0 := by simp [coins, d, charge]
    have r := green_full a b q (.free c)
    rw [z, sub_zero, sub_zero] at r
    exact ⟨q.1, q.2.trans r⟩

/-! ## Secular insertions and flux -/

abbrev tilt (h : TDisk) := affine 0 h
def phase (x : V 4) : ℂ := ↑(x 0 / (2 * π) : ℝ)

lemma nice_phase (x : V 4) : nice phase x :=
  nice_map ((nice_proj 0).div (nice_const (2*π)) (by positivity))

lemma tilt_eq (h : TDisk) : tilt h = fun x => phase x • h x := by
  funext x
  simp [tilt, affine, phase, ← Complex.coe_smul]

lemma aff (h k : TDisk) : affine h k = h + tilt k := by
  funext x; simp [affine, tilt]

lemma Wild.tilted (a : Wild m h) : Wild m (tilt h) :=
  tilt_eq h ▸ a.weight (fun _ _ => nice_phase _)

lemma Wild.strong (a : Wild m h) (b : Leading h) : Wild 3 h := by
  refine ⟨a.sym, fun x hx => ?_⟩
  by_cases e : z x = 0
  · obtain ⟨p,rfl⟩ := mem_range_cylMap.mpr e
    exact (b p).order
  · exact .of_ne e (a.nice x hx) _

lemma Leading.tilted (a : Leading h) : Leading (tilt h) := by
  rw [tilt_eq]
  intro p
  obtain ⟨d, e⟩ := a p
  refine ⟨d.smul (.of_nice (nice_phase _)), ?_⟩
  filter_upwards [e, d.eventually] with x hx dx using fun z0 => by
    rw [stripM_factor (dx.strip.smul (nice_phase x)), Matrix.smul_mulVec,
      EE.pair_smul, (hx z0).1, (hx z0).2, smul_zero, mul_zero]
    · exact ⟨rfl,rfl⟩
    · exact dx.eqn.mono fun y hy => (congrArg (phase y • ·) hy).trans (smul_comm ..)

lemma Wild.strong_L (a : Wild m h) (b : Leading h) : Wild 4 (L h) := by
  refine ⟨a.lin.sym, fun x hx => ?_⟩
  by_cases e : z x = 0
  · obtain ⟨p,rfl⟩ := mem_range_cylMap.mpr e
    exact (FG.Theory.lead_order e side_base
      (.of_forall fun _ h => radial_base.unitNormal h det_base_ne)
      (.of_sym (a.sym _ hx)) (b p) .den (muVol _).1).1
  · exact .of_ne e (a.lin.nice x hx) _

lemma H (a : Homogeneous h) : Good 3 h := good a.1
lemma til (a : Homogeneous h) : Wild 3 (tilt h) := (H a).tilted

def Drift (g h : TDisk) := EqOn (shiftT (2*π) g) (g+h) tube

lemma Loop.tilted (a : Loop h) : Drift (tilt h) h := by
  intro x hx
  have e : h (later (2*π) x) = h x := a hx

  rw [shift_eval]
  simp [tilt, affine, e, show later (2*π) x 0 = x 0 + 2*π from rfl, add_div, add_smul]

lemma drift_aff (a : Loop h) (b : Loop k) : Drift (affine h k) k := by
  rw [aff]
  intro x hx
  exact (congrArg₂ (·+·) (a hx) (b.tilted hx)).trans (add_assoc ..).symm

lemma Wild.lin_eq (a : Wild m h) (b : Wild n k) (e : EqOn h k tube) :
    EqOn (L h) (L k) tube := by
  intro x hx
  unfold L dS dT
  rw [a.wjet b e hx]

lemma tiltedL (a : Homogeneous h) : Good 4 (L (tilt h)) := by
  have w := til a
  have b := H a
  refine ⟨w.strong_L (ld a.1).tilted, fun x hx => ?_⟩
  rw [← L_shift, (w.shift _).lin_eq (w.add b.toWild) b.loop.tilted hx,
    (L_slot _).add (w.nice _ hx) (b.nice _ hx), L_free a hx]
  exact add_zero _

lemma pf (a : Homogeneous h) (b : Homogeneous k) :
    Pays h (L (tilt k)) (flux h k) := (H a).pays (tiltedL b) (by decide)

lemma flux_aff1 (a : Homogeneous h) (b : Homogeneous k) (c : Wild 1 g)
    (d : Drift g k) :
    Pays h (L g) (flux h k) := by
  have t := til b
  have e : Good 1 (g - tilt k) := ⟨c.sub (t.mono (by decide)),
    fun _ hx => (congrArg₂ (·-·) (d hx) ((H b).loop.tilted hx)).trans
      (add_sub_add_right_eq_sub ..)⟩
  have p := (test_free (H a) e (by decide) a.2).add (pf a b)
  rw [zero_add] at p
  refine p.congr fun x hx => ?_
  rw [Pi.add_apply, (L_slot _).sub (c.nice _ (zin hx)) (t.nice _ (zin hx)), sub_add_cancel]

lemma flux_add (a : Homogeneous h) (b : Homogeneous k) (c : Homogeneous g) :
    flux (h+k) g = flux h g + flux k g :=
  ((pf a c).comm.add (pf b c).comm).comm.2

lemma flux_smul (c : ℂ) (a : Homogeneous h) (b : Homogeneous k) :
    flux (c • h) k = c * flux h k :=
  ((pf a b).comm.smul c).comm.2

lemma flux_add' (a : Homogeneous h) (b : Homogeneous k) (c : Homogeneous g) :
    flux h (k+g) = flux h k + flux h g := by
  have e : tilt (k+g) = tilt k + tilt g := by
    funext x; simp [tilt, affine]
  exact (((pf a b).add (pf a c)).congr (g := L (tilt (k+g))) fun x hx => by
    rw [e, (L_slot _).add ((til b).nice _ (zin hx)) ((til c).nice _ (zin hx)), Pi.add_apply]).2

lemma flux_self (a : Homogeneous h) : flux h h = 0 := by
  have b := H a
  have c := til a
  refine swap_aux (pf a a) (Pays.free (h := tilt h) a.2)
    (fun _ hx => (J_high b.toWild c _ hx).mono (by decide)) ?_ (J_div b.toWild c)
  intro x hx
  have t : J h h = 0 := self_eq_neg.mp (W_skew ..)
  calc
    _ = J h (tilt h + h) x := by
      unfold J W
      rw [data_later, b.wjet_loop hx, ← wjet_shift,
        (c.shift _).wjet (c.add b.toWild) b.loop.tilted hx]
    _ = J h (tilt h) x + J h h x := (W_slot2 ..).add (c.nice _ hx) (b.nice _ hx)
    _ = _ := by rw [t, Pi.zero_apply, add_zero]

lemma flux_swap (a : Homogeneous h) (b : Homogeneous k) : flux h k = -flux k h := by
  have e := hom_add a b
  have s := flux_self e
  rwa [flux_add a b e, flux_add' a a b, flux_add' b a b, flux_self a, flux_self b,
    zero_add, add_zero, ← eq_neg_iff_add_eq_zero] at s

lemma flux_dag (b : Homogeneous k) : flux (dag h) (dag k) = star (flux h k) := by
  have e : affine 0 (dag k) = dag (tilt k) := by
    ext; simp [tilt, affine, dag, map_ofNat]
  unfold flux
  rw [e]
  refine Eq.trans ?_ integral_conj
  refine setIntegral_congr_fun ms_slab fun x hx => ?_
  rw [vote, L_dag (til b) (zin hx.2)]
  simp [vote, EE.pair, dag]

lemma shift_tilt (s : ℝ) (h : TDisk) :
    shiftT s (tilt h) = tilt (shiftT s h) + (s / (2*π)) • shiftT s h := by
  funext x
  simp [shiftT, tilt, affine, add_div, add_smul]

lemma L_shift_tilt (s : ℝ) (a : Homogeneous h) (x) (hx : 0 < z x) :
    L (tilt (shiftT s h)) x = L (tilt h) (later s x) := by
  have b := hom_shift s a
  have d := (H b).nice x (zin hx)
  have d' : niceM ((s / (2*π)) • shiftT s h) x := d.smul_base (nice_const _)
  rw [← shift_eval s (L (tilt h)), ← L_shift, shift_tilt,
    (L_slot _).add ((til b).nice x (zin hx)) d',
    (L_slot _).smul_base _ d, b.2 x hx, smul_zero, add_zero]

lemma flux_shift (s : ℝ) (a : Homogeneous h) (b : Homogeneous k) :
    flux (shiftT s h) (shiftT s k) = flux h k := by
  refine slab_shift s (pf a b).1 (pf (hom_shift s a) (hom_shift s b)).1
    (fun x hx => ?_) (fun x hx => ?_)
  · have e := zin hx
    have ha : h (later (2*π) x) = h x := (H a).loop e
    have hb : L (tilt k) (later (2*π) x) = L (tilt k) x := (tiltedL b).loop e
    unfold vote
    rw [ha, hb, show defZ _ = _ from z_later _ x]
    rfl
  · unfold vote
    rw [shift_eval, L_shift_tilt s b _ hx, show defZ _ = _ from z_later _ x]
    rfl

lemma flux_affine (a : Homogeneous h) (b : Homogeneous k)
    (n : ∀ x ∈ tube, niceM g x)
    (s : ∀ x ∈ tube, ∀ᶠ y in 𝓝 x, (g y).IsSymm)
    (e : ∀ x, defZ x = 0 → g x = 0) (d : Drift g k) :
    Pays h (L g) (flux h k) :=
  flux_aff1 a b ⟨fun x hx => ⟨n x hx, s x hx⟩,
    fun x hx => orderM_one (n x hx) (.of_forall fun x => e x)⟩ d

/-! ## Transport under motions -/

namespace Act

variable {X : Vu} {ρ : Ru} (mtn : Motion X ρ)
include mtn

lemma transport (a : Good m h) (b : Good n f) (l : 5 ≤ n+m)
    (p : Pays (vary X ρ h) f u) (q : Pays h (denV X ρ f) v) : u + v = 0 := by
  let j : Curr := fun y => EE.pair (f y) (h y) • Xc X y
  rw [add_comm, ← q.2, ← p.2, score, score, ← integral_add q.1 p.1]
  refine stokes_zero (j := j) 4 ?_ ?_ ?_ (q.1.add p.1)
  · exact fun x hx => ((OrderV.of_nice (Xn mtn x)).smul
      ((b.order _ hx).pair (a.order _ hx))).mono (by omega)
  · intro x hx
    exact congrArg₂ (· • ·) (congrArg₂ EE.pair (b.loop hx) (a.loop hx))
      (congrFun (X_loop mtn) x)
  · intro x hx
    have e : EE.pair (denV X ρ f x) (h x) + EE.pair (f x) (vary X ρ h x)
        = WAction.div j x - 4 * rc ρ x * EE.pair (f x) (h x) :=
      (laws mtn hx).transport_pair (b.nice _ (zin hx)) (a.nice _ (zin hx))
    have d : divPole 4 j x = z x • (WAction.div j x - 4 * rc ρ x * EE.pair (f x) (h x)) := by
      have r : dz ℂ z x ⬝ᵥ j x = EE.pair (f x) (h x) • (z x • rc ρ x) := by
        unfold j
        rw [dotProduct_smul, dotProduct_comm, rate mtn]
      rw [divPole, r, smul_eq_mul]
      simp only [Complex.real_smul, Nat.cast_ofNat]
      ring
    rw [vote, vote, ← smul_add, EE.pair_comm (h x), EE.pair_comm _ (f x), e, d,
      pow_succ', mul_inv_rev, mul_smul, inv_smul_smul₀ hx.ne']
    rfl

lemma drift_vary (a : Wild m g) (b : Wild m k) (d : Drift g k) :
    Drift (vary X ρ g) (vary X ρ k) := by
  unfold Drift
  rw [shift_vary mtn]
  have s := a.shift (2*π)
  refine (wild_vary mtn s).eq ((wild_vary mtn a).add (wild_vary mtn b))
    fun x hx => ?_
  have i := zin hx
  exact ((slotV X ρ x).congr (s.nice _ i)
    ((near_inside hx).mono fun _ hy => d (zin hy))).trans
      ((slotV X ρ x).add (a.nice _ i) (b.nice _ i))

lemma flux_vary (a : Homogeneous h) (b : Homogeneous k) :
    flux (vary X ρ h) k + flux h (vary X ρ k) = 0 := by
  refine transport mtn (H a) (tiltedL b) (by decide) (pf (hom_vary mtn a) b) ?_
  have t := til b
  have s := (wild_vary mtn t).strong (ld_vary mtn t (ld b.1).tilted)
  exact (flux_aff1 a (hom_vary mtn b) (s.mono (by decide))
    (drift_vary mtn t (H b).toWild (H b).loop.tilted)).congr
      fun _ hx => (commuteL mtn t hx).symm

end Act

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.Green.greenTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Green
