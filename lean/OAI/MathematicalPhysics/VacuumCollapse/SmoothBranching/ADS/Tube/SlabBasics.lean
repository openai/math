module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Ply
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental cell and slab L² calculus

Part of tube continuation (ADS, `atube`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped DecArith RealArith

open MeasureTheory _root_.Filter Topology
open Ultra CEFE
open scoped _root_.ContDiff FastInstances FastInstances.Normed Fleet

open Micro (tvol)

variable {E F G : Type}

/-! ## Cell -/

lemma SpacePer.slice {f : Fld E} (hf : SpacePer f) (t : ℝ) :
    Micro.TPer (fun x => f (tx t x)) := by
  intro x k
  dsimp only
  rw [← hf (tx t x) k, lat, ← tx_add, add_zero]
  rfl

lemma measurePreserving_tx :
    MeasurePreserving (fun z : ℝ × V 3 => tx z.1 z.2) (volume.prod volume) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have he : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ => volume) 0
  have eq : (fun z : ℝ × V 3 => tx z.1 z.2) = e.symm := by
    funext z
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · rfl
    funext i
    change tx z.1 z.2 ((0 : Fin 4).succAbove i) = _
    rw [Fin.succAbove_zero, tx_succ]
  exact eq ▸ he.symm

section
variable [Setup] [UIdx]

abbrev times := Set.Icc firstTime topTime

lemma tx_cell {t : ℝ} {x : V 3} :
    tx t x ∈ cell ↔ t ∈ times ∧ x ∈ Set.Icc 0 1 := by
  simp only [cell, Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ, tx_zero, tx_succ]
  exact and_and_and_comm

lemma compact_cell : IsCompact cell := isCompact_Icc
lemma meas_cell : MeasurableSet cell := compact_cell.measurableSet
lemma cell_sub : cell ⊆ slab := fun _ hx => ⟨hx.1 0, hx.2 0⟩

lemma exists_cell {x} (hx : x ∈ slab) : ∃ k, x + lat k ∈ cell := by
  obtain ⟨k,hk⟩ := Micro.exists_grid_Icc 0 (sp x)
  refine ⟨k, ?_⟩
  rw [← tx_sp x, lat, ← tx_add, add_zero, tx_cell]
  rw [zero_add] at hk
  exact ⟨hx,hk⟩

instance : IsFiniteMeasure svol :=
  ⟨by rw [svol, Measure.restrict_apply_univ]; exact compact_cell.measure_lt_top⟩

lemma ae_cell : ∀ᵐ x ∂svol, x ∈ cell := ae_restrict_mem meas_cell
lemma ae_slab : ∀ᵐ x ∂svol, x ∈ slab := ae_cell.mono fun _ hx => cell_sub hx

lemma restrict_slab : svol.restrict slab = svol := by
  rw [svol, Measure.restrict_restrict' meas_cell, Set.inter_eq_self_of_subset_right cell_sub]

lemma svol_tx : MeasurePreserving (fun z : ℝ × V 3 => tx z.1 z.2)
    ((volume.restrict times).prod tvol) svol := by
  rw [Micro.tvol, Measure.prod_restrict, show times ×ˢ Set.Icc 0 1 =
    (fun z : ℝ × V 3 => tx z.1 z.2) ⁻¹' cell from Set.ext fun _ => tx_cell.symm]
  exact measurePreserving_tx.restrict_preimage meas_cell

lemma Span.length (h : Span) : topTime - firstTime < 0.30 := by
  unfold topTime
  darith [h.after]

lemma Span.volume_svol (h : Span) : svol.real Set.univ = topTime - firstTime := by
  rw [← svol_tx.measureReal_preimage MeasurableSet.univ.nullMeasurableSet]
  rw [Set.preimage_univ, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := tvol), mul_one,
    Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h.order.le)]

lemma Span.vol_le (h : Span) : svol.real Set.univ ≤ 1 := by
  rw [h.volume_svol]
  darith [h.length]

variable [NormedAddCommGroup E] {f : Fld E}

lemma Extensions.Continuous.integrable_svol (hf : Continuous f) : Integrable f svol :=
  hf.continuousOn.integrableOn_compact compact_cell

lemma integral_svol [NormedSpace ℝ E] (hf : Integrable f svol) :
    ∫ x, f x ∂svol = ∫ t in times, ∫ x, f (tx t x) ∂tvol := by
  rw [← svol_tx.integral_comp (txCLE 3).toHomeomorph.measurableEmbedding f]
  exact integral_prod _ ((svol_tx.integrable_comp hf.1).mpr hf)

end

variable [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

open Tube.Extensions

section
variable {f : Fld E}

lemma Extensions.Continuous.integrable_slice (hf : Continuous f) (t : ℝ) :
    Integrable (fun x => f (tx t x)) tvol :=
  Micro.integrable_tvol (hf.comp (continuous_const.tx continuous_id))

variable [NormedSpace ℝ E]

lemma Extensions.Continuous.integral_slice (hf : Continuous f) :
    Continuous (fun t => ∫ x, f (tx t x) ∂tvol) :=
  continuous_parametric_integral_of_continuous (f := fun t x => f (tx t x))
    (hf.comp (continuous_fst.tx continuous_snd)) isCompact_Icc

lemma Fine.cont (hf : Fine f) : Continuous f := hf.cd.continuous

lemma Fine.deriv_slice (hf : Fine f) (t : ℝ) :
    HasDerivAt (fun u => ∫ x, f (tx u x) ∂tvol) (∫ x, pd 0 f (tx t x) ∂tvol) t := by
  obtain ⟨s, hcp, ht⟩ := exists_compact_mem_nhds t
  have hd := (hf.pd 0).cont
  obtain ⟨C, hC⟩ := (hcp.prod (isCompact_Icc (a := (0 : V 3)) (b := 1))).exists_bound_of_continuousOn
    (hd.comp (continuous_fst.tx continuous_snd)).continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le ht
    (.of_forall fun u => (hf.cont.integrable_slice u).1) (hf.cont.integrable_slice t)
    (hd.integrable_slice t).1 ((ae_restrict_mem measurableSet_Icc).mono fun x hx u hu =>
      hC (u,x) ⟨hu,hx⟩) (integrable_const C)
    (.of_forall fun _ _ _ => hasDerivAt_tx_left (hf.diff _))).2

lemma Fine.slice_pd (hf : Fine f) (t : ℝ) (i : Fin 3) :
    ∫ x, pd i.succ f (tx t x) ∂tvol = 0 := by
  simp only [← pd_tx_right (hf.diff _)]
  exact (hf.periodic.slice t).integral_pd
    ((hf.cd.of_le (by simp)).comp (contDiff_const.tx contDiff_id)) i

end

variable [Setup] [UIdx] {Λ : ℝ}

/-! ## Integration by parts -/

lemma Fine.integral_pd [NormedSpace ℝ E] [CompleteSpace E]
    {f : Fld E} (hf : Fine f) (h : Span) (i : Fin 4) :
    ∫ x, pd i f x ∂svol =
    if i = 0 then (∫ x, f (tx topTime x) ∂tvol) - ∫ x, f (tx firstTime x) ∂tvol else 0 := by
  rw [integral_svol (hf.pd i).cont.integrable_svol]
  cases i using Fin.cases with
  | zero =>
    rw [ite_eq_left rfl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h.order.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => hf.deriv_slice _)
      ((hf.pd 0).cont.integral_slice.intervalIntegrable ..)
  | succ i =>
    simp only [hf.slice_pd, integral_zero, ite_eq_right (Fin.succ_ne_zero i)]

lemma integral_div [NormedSpace ℝ E] [CompleteSpace E] (h : Span)
    {f : Fin 4 → Fld E} (hf : ∀ i, Fine (f i)) :
    ∫ x, ∑ i, pd i (f i) x ∂svol =
      (∫ x, f 0 (tx topTime x) ∂tvol) - ∫ x, f 0 (tx firstTime x) ∂tvol := by
  rw [integral_finsetSum _ fun i _ => ((hf i).pd i).cont.integrable_svol]
  simp only [(hf _).integral_pd h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma wt_pos (Λ t : ℝ) : 0 < wt Λ t := Real.exp_pos _
lemma wt_first (Λ : ℝ) : wt Λ firstTime = 1 := by simp [wt]
lemma wt_zero (t : ℝ) : wt 0 t = 1 := by simp [wt]
lemma wt_mul (Λ Γ t : ℝ) : wt Λ t * wt Γ t = wt (Λ + Γ) t := by
  rw [wt,wt,wt, ← Real.exp_add, ← add_mul, neg_add]
lemma wt_sq (Λ t : ℝ) : (wt Λ t)^2 = wt (2*Λ) t := by rw [sq, wt_mul, two_mul]

lemma wt_anti (h : 0 ≤ Λ) : Antitone (wt Λ) := fun _ _ hle => Real.exp_le_exp.mpr
  (mul_le_mul_of_nonpos_left (sub_le_sub hle le_rfl) (neg_nonpos.mpr h))

lemma wt_le (h : 0 ≤ Λ) {t} (ht : firstTime ≤ t) : wt Λ t ≤ 1 :=
  (wt_anti h ht).trans (wt_first Λ).le

lemma fine_wt (Λ : ℝ) : Fine (fun x => wt Λ (x 0)) :=
  ⟨(contDiff_const.mul ((contDiff_apply ℝ ℝ 0).sub contDiff_const)).exp,
    fun x _ => by simp only [Pi.add_apply, lat, tx_zero, add_zero]⟩

lemma cont_wt (Λ : ℝ) : Continuous (fun x : V 4 => wt Λ (x 0)) :=
  (fine_wt Λ).cont

lemma pd_wt (Λ : ℝ) (i : Fin 4) (x : V 4) :
    pd i (fun x => wt Λ (x 0)) x = if i = 0 then -Λ * wt Λ (x 0) else 0 := by
  have h := ((((hasFDerivAt_apply 0 x).sub_const firstTime).const_mul (-Λ)).exp).pd (i := i)
  refine h.trans ?_
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul, eq_comm (a := (0 : Fin 4))]
  split
  · rw [mul_one,mul_comm]; rfl
  · rw [mul_zero,mul_zero]

lemma weighted_div (h : Span) (Λ : ℝ) {f : Fin 4 → Fld ℝ} (hf : ∀ i, Fine (f i)) :
    ∫ x, wt Λ (x 0) * ((∑ i, pd i (f i) x) - Λ * f 0 x) ∂svol =
      wt Λ topTime * (∫ x, f 0 (tx topTime x) ∂tvol) - ∫ x, f 0 (tx firstTime x) ∂tvol := by
  let g : Fin 4 → Fld ℝ := fun i => (fun x => wt Λ (x 0)) * f i
  have hg (i) : Fine (g i) := (fine_wt Λ).bilin (ContinuousLinearMap.mul ℝ ℝ) (hf i)
  have he (x) : ∑ i, pd i (g i) x = wt Λ (x 0) * ((∑ i, pd i (f i) x) - Λ * f 0 x) := by
    simp only [g, pd_mul ((fine_wt Λ).diff x) ((hf _).diff x), pd_wt, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
    rarith
  simp only [← he]
  rw [integral_div h hg]
  simp only [g,Pi.mul_apply, tx_zero, wt_first, one_mul, integral_const_mul]

lemma weighted_div_le (h : Span) (Λ : ℝ) {f : Fin 4 → Fld ℝ} (hf : ∀ i, Fine (f i))
    (hz : ∀ x, f 0 (tx firstTime x) = 0) (ht : ∀ x, 0 ≤ f 0 (tx topTime x)) :
    (2 * Λ) * (∫ x, wt Λ (x 0)^2 * f 0 x ∂svol) ≤
      ∫ x, wt Λ (x 0)^2 * ∑ i, pd i (f i) x ∂svol := by
  have c : Continuous (fun x => ∑ i, pd i (f i) x) :=
    continuous_finsetSum _ fun i _ => ((hf i).pd i).cont
  simp only [wt_sq]
  rw [← sub_nonneg, ← integral_const_mul, ← integral_sub]
  · simp only [mul_left_comm (2*Λ) (wt _ _), ← mul_sub, weighted_div h _ hf,
      hz, integral_zero, sub_zero]
    exact mul_nonneg (wt_pos ..).le (integral_nonneg ht)
  · exact ((cont_wt _).mul c).integrable_svol
  · exact (continuous_const.mul ((cont_wt _).mul (hf 0).cont)).integrable_svol

/-! ## Weighted mass -/

section

variable {s t : Set (V 4)} {f g : Fld E} {u : Fld F}

/-- Weight times norm density (before squaring). -/
def height (Λ : ℝ) (f : Fld E) : Fld ℝ := fun x => wt Λ (x 0) * ‖f x‖

lemma height_nonneg {x} : 0 ≤ height Λ f x :=
  mul_nonneg (wt_pos ..).le (norm_nonneg _)

lemma cont_height (Λ : ℝ) (hf : Continuous f) : Continuous (height Λ f) :=
  (cont_wt Λ).mul hf.norm

lemma Extensions.Continuous.localSq (hf : Continuous f) :
    Integrable (fun x => (height Λ f x)^2) (svol.restrict s) :=
  ((cont_height Λ hf).pow 2).integrable_svol.restrict

lemma localMass.nonneg : 0 ≤ localMass s Λ f := Real.sqrt_nonneg _
lemma mass_nonneg : 0 ≤ mass Λ f := localMass.nonneg

lemma localMass.sq' :
    (localMass s Λ f)^2 = ∫ x in s, height Λ f x ^ 2 ∂svol :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma mass_sq :
    (mass Λ f)^2 = ∫ x, (wt Λ (x 0) * ‖f x‖)^2 ∂svol := by
  rw [mass, localMass.sq', restrict_slab]
  rfl

lemma mass_sq_zero :
    (mass 0 f)^2 = ∫ x, ‖f x‖^2 ∂svol := by simp only [mass_sq, wt_zero, one_mul]

lemma localMass.zero : localMass s Λ (0 : Fld E) = 0 := by simp [localMass]
lemma mass_zero : mass Λ (0 : Fld E) = 0 := localMass.zero

lemma localMass.neg : localMass s Λ (-f) = localMass s Λ f := by
  simp only [localMass, Pi.neg_apply, norm_neg]
lemma localMass.norm : localMass s Λ (fun x => ‖f x‖) = localMass s Λ f := by
  simp only [localMass,norm_norm]

lemma localMass.shrink (hf : Continuous f) (h : s ⊆ t) :
    localMass s Λ f ≤ localMass t Λ f :=
  Real.sqrt_le_sqrt (integral_mono_measure (Measure.restrict_mono h le_rfl)
    (.of_forall fun _ => sq_nonneg _) hf.localSq)

lemma localMass.le_mass (hf : Continuous f) : localMass s Λ f ≤ mass Λ f :=
  Real.sqrt_le_sqrt (integral_mono_measure
    (by rw [restrict_slab]; exact Measure.restrict_le_self)
    (.of_forall fun _ => sq_nonneg _) hf.localSq)

lemma localMass.empty : localMass ∅ Λ f = 0 := by simp [localMass]

lemma localMass.union (hf : Continuous f) :
    localMass (s ∪ t) Λ f ≤ localMass s Λ f + localMass t Λ f := by
  have he : localMass (s ∪ t) Λ f ^ 2 ≤ localMass s Λ f ^ 2 + localMass t Λ f ^ 2 := by
    rw [sq', sq', sq', ← integral_add_measure hf.localSq hf.localSq]
    exact integral_mono_measure (Measure.restrict_union_le _ _) (.of_forall fun _ => sq_nonneg _)
      (hf.localSq.add_measure hf.localSq)
  apply le_of_sq_le_sq _ (add_nonneg nonneg nonneg)
  exact he.trans (by rw [add_sq]; exact add_le_add (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by rarith) nonneg) nonneg)) le_rfl)

lemma integral_local_mono {a b : Fld ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x ∈ s, x ∈ cell → a x ≤ b x) :
    ∫ x in s, a x ∂svol ≤ ∫ x in s, b x ∂svol :=
  integral_mono_ae ha.integrable_svol.restrict hb.integrable_svol.restrict
    ((ae_restrict_iff (measurableSet_le ha.measurable hb.measurable)).mpr
      (ae_cell.mono fun x hx hs => h x hs hx))

namespace localMass

lemma height_mul {Γ c : ℝ} (hf : Continuous f) (hu : Continuous u) (hc : 0 ≤ c)
    (h : ∀ x ∈ s, x ∈ cell → height Λ f x ≤ c * height Γ u x) :
    localMass s Λ f ≤ c * localMass s Γ u := by
  apply le_of_sq_le_sq _ (mul_nonneg hc nonneg)
  rw [mul_pow, sq', sq', ← integral_const_mul]
  refine integral_local_mono ((cont_height Λ hf).pow _) (continuous_const.mul
    ((cont_height Γ hu).pow _)) fun x hx hm => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ height_nonneg (h x hx hm) _

lemma le_mul {c : ℝ} (hf : Continuous f) (hu : Continuous u) (hc : 0 ≤ c)
    (h : ∀ x ∈ s, ‖f x‖ ≤ c * ‖u x‖) :
    localMass s Λ f ≤ c * localMass s Λ u :=
  height_mul hf hu hc fun x hx _ => by
    rw [height,height,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h x hx) (wt_pos ..).le

lemma mono (hf : Continuous f) (hu : Continuous u) (h : ∀ x ∈ s, ‖f x‖ ≤ ‖u x‖) :
    localMass s Λ f ≤ localMass s Λ u := by
  rw [← one_mul (localMass s Λ u)]
  exact le_mul hf hu zero_le_one fun x hx => (h x hx).trans (one_mul _).ge

lemma congr (hf : Continuous f) (hg : Continuous g) (h : Set.EqOn f g s) :
    localMass s Λ f = localMass s Λ g :=
  (mono hf hg (fun _ hx => by rw [h hx])).antisymm (mono hg hf (fun _ hx => by rw [h hx]))

lemma sup (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ s, x ∈ cell → height Λ f x ≤ c) :
    localMass s Λ f ≤ Real.sqrt (svol.real s) * c := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hc)
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg, sq', ← smul_eq_mul, ← setIntegral_const]
  exact integral_local_mono ((cont_height Λ hf).pow _) continuous_const fun x hx hm =>
    pow_le_pow_left₀ height_nonneg (h x hx hm) _

lemma of_le (hs : Span) (hf : Continuous f) (hΛ : 0 ≤ Λ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ s, ‖f x‖ ≤ c) : localMass s Λ f ≤ c :=
  (sup hf hc fun x hx hm => (mul_le_of_le_one_left (norm_nonneg _)
    (wt_le hΛ (cell_sub hm).1)).trans (h x hx)).trans (mul_le_of_le_one_left hc
      (Real.sqrt_le_one.mpr ((measureReal_mono (Set.subset_univ s)).trans hs.vol_le)))

lemma anti (hf : Continuous f) {Γ : ℝ} (h : Λ ≤ Γ) :
    localMass s Γ f ≤ localMass s Λ f := by
  rw [← one_mul (localMass s Λ f)]
  refine height_mul hf hf zero_le_one fun x _ hx => ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (sub_nonneg.mpr (cell_sub hx).1))) (norm_nonneg _)

lemma exp (hs : Span) (hf : Continuous f) (h : 0 ≤ Λ) :
    localMass s 0 f ≤ Real.exp Λ * localMass s Λ f := by
  refine height_mul hf hf (Real.exp_pos _).le fun x _ hx => ?_
  rw [height, height, wt_zero, wt, ← mul_assoc, ← Real.exp_add]
  have h₀ : x 0 - firstTime ≤ 1 := by darith [hs.length, (cell_sub hx).2]
  exact mul_le_mul_of_nonneg_right (Real.one_le_exp (by rarith [h * h₀])) (norm_nonneg _)

private lemma sq_mem (Λ : ℝ) (hf : Continuous f) :
    MemLp (height Λ f) (ENNReal.ofReal 2) (svol.restrict s) := by
  have c := cont_height Λ hf
  obtain ⟨C,hC⟩ := compact_cell.exists_bound_of_continuousOn c.continuousOn
  exact (MemLp.of_bound c.aestronglyMeasurable C (ae_cell.mono hC)).restrict s

lemma cauchy (hf : Continuous f) (hu : Continuous u) :
    ∫ x in s, height Λ f x * height Λ u x ∂svol ≤ localMass s Λ f * localMass s Λ u := by
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using!
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun _ => height_nonneg) (.of_forall fun _ => height_nonneg)
      (sq_mem (s := s) Λ hf) (sq_mem Λ hu)

lemma test {c : ℝ} (hf : Continuous f) (hc : 0 ≤ c)
    (h : ∀ u : Fld ℝ, Continuous u →
      ∫ x in s, height Λ u x * height Λ f x ∂svol ≤ localMass s Λ u * c) :
    localMass s Λ f ≤ c := by
  rcases le_or_gt (localMass s Λ f) 0 with h | hp
  · exact h.trans hc
  apply le_of_mul_le_mul_left _ hp
  simpa only [norm, height, norm_norm, ← sq, sq'] using h _ hf.norm

lemma le_add {v : Fld G} (hf : Continuous f) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x ∈ s, ‖f x‖ ≤ ‖u x‖ + ‖v x‖) :
    localMass s Λ f ≤ localMass s Λ u + localMass s Λ v := by
  refine test hf (add_nonneg nonneg nonneg) fun a ha => ?_
  have c := cont_height Λ ha
  refine (integral_local_mono (c.mul (cont_height Λ hf))
    (c.mul ((cont_height Λ hu).add (cont_height Λ hv))) (fun x hx _ =>
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (h x hx)
        (wt_pos ..).le).trans (mul_add ..).le) height_nonneg)).trans ?_
  simp only [mul_add, Pi.add_apply]
  rw [integral_add (c.mul (cont_height Λ hu)).integrable_svol.restrict
    (c.mul (cont_height Λ hv)).integrable_svol.restrict]
  exact add_le_add (cauchy ha hu) (cauchy ha hv)

lemma add (hf : Continuous f) (hg : Continuous g) :
    localMass s Λ (f+g) ≤ localMass s Λ f + localMass s Λ g :=
  le_add (hf.add hg) hf hg fun _ _ => norm_add_le _ _

lemma sub (hf : Continuous f) (hg : Continuous g) :
    localMass s Λ (f-g) ≤ localMass s Λ f + localMass s Λ g :=
  le_add (hf.sub hg) hf hg fun _ _ => norm_sub_le _ _

lemma pair (hf : Continuous f) (hu : Continuous u) :
    localMass s Λ (fun x => (f x, u x)) ≤ localMass s Λ f + localMass s Λ u :=
  le_add (hf.prodMk hu) hf hu fun _ _ =>
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

lemma lin [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hf : Continuous f) :
    localMass s Λ (fun x => L (f x)) ≤ ‖L‖ * localMass s Λ f :=
  le_mul (L.continuous.comp hf) hf (norm_nonneg _) fun _ _ => L.le_opNorm _

lemma smul [NormedSpace ℝ E] (a : ℝ) :
    localMass s Λ (a • f) = |a| * localMass s Λ f := by
  simp only [localMass, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_left_comm _ |a|,
    mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg |a|),
    Real.sqrt_sq (abs_nonneg _)]

lemma bilin [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (hf : Continuous f) (hu : Continuous u)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ s, ‖f x‖ ≤ c) :
    localMass s Λ (fun x => L (f x) (u x)) ≤ ‖L‖ * c * localMass s Λ u :=
  le_mul ((L.continuous.comp hf).clm_apply hu) hu (mul_nonneg (norm_nonneg _) hc) fun _ hx =>
    (L.le_opNorm₂ ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h _ hx) (norm_nonneg _)) (norm_nonneg _))

lemma sum {ι : Type*} (p : Finset ι) {u : ι → Fld E} (hu : ∀ i ∈ p, Continuous (u i)) :
    localMass s Λ (fun x => ∑ i ∈ p, u i x) ≤ ∑ i ∈ p, localMass s Λ (u i) := by
  classical
  induction p using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero.le
  | @insert i p hi ih =>
    have hp j (hj : j ∈ p) := hu j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (add (hu _ (Finset.mem_insert_self ..)) (continuous_finsetSum p hp)).trans
      (add_le_add le_rfl (ih hp))

lemma le_sum {ι : Type*} (p : Finset ι) {u : ι → Fld F}
    (hf : Continuous f) (hu : ∀ i ∈ p, Continuous (u i))
    (h : ∀ x ∈ s, ‖f x‖ ≤ ∑ i ∈ p, ‖u i x‖) :
    localMass s Λ f ≤ ∑ i ∈ p, localMass s Λ (u i) := by
  have c i hi := (hu i hi).norm
  refine (mono hf (continuous_finsetSum p c)
    (fun x hx => (h x hx).trans (le_abs_self _))).trans ?_
  simpa only [norm] using sum (s := s) (Λ := Λ) p c

lemma pi {ι : Type} [Fintype ι] {u : ι → Fld E} (hu : ∀ i, Continuous (u i)) :
    localMass s Λ (fun x i => u i x) ≤ ∑ i, localMass s Λ (u i) :=
  le_sum _ (continuous_pi hu) (fun i _ => hu i) fun x _ =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i =>
      Finset.single_le_sum (fun j _ => norm_nonneg (u j x)) (Finset.mem_univ i)

end localMass

lemma integral_cauchy (hf : Continuous f) (hu : Continuous u) :
    ∫ x, (wt Λ (x 0))^2 * (‖f x‖ * ‖u x‖) ∂svol ≤ mass Λ f * mass Λ u := by
  have h := localMass.cauchy (s := slab) (Λ := Λ) hf hu
  rw [restrict_slab] at h
  simp only [sq, mul_mul_mul_comm (wt _ _) (wt _ _)]
  exact h

end

lemma cell_regular (h : Span) : cell ⊆ closure (interior cell) := by
  have hc : Convex ℝ cell := convex_Icc ..
  rw [hc.closure_interior_eq_closure_of_nonempty_interior]
  · exact subset_closure
  · rw [cell, ← Set.pi_univ_Icc, interior_pi_set (Set.toFinite _)]
    obtain ⟨t, ht⟩ := exists_between h.order
    obtain ⟨u, hu⟩ := exists_between (zero_lt_one' ℝ)
    refine ⟨tx t (fun _ => u), fun i _ => ?_⟩
    simp only [interior_Icc]
    cases i using Fin.cases with
    | zero => exact ht
    | succ i => simp only [tx_succ]; exact hu

lemma mass_eq_zero_iff [NormedSpace ℝ E] (h : Span) {f : Fld E} (hf : Fine f) :
    mass Λ f = 0 ↔ Set.EqOn f 0 slab := by
  constructor
  · intro hz
    have ha : f =ᵐ[svol] 0 := by
      have hi := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        ((cont_height Λ hf.cont).pow 2).integrable_svol).mp (by
          change ∫ x, (wt _ _ * ‖_‖)^2 ∂svol = _
          rw [← mass_sq,hz]; exact zero_pow (by decide))
      exact hi.mono fun _ hx => norm_eq_zero.mp
        ((mul_eq_zero.mp (sq_eq_zero_iff.mp hx)).resolve_left (wt_pos ..).ne')
    intro x hx
    obtain ⟨k,hk⟩ := exists_cell hx
    rw [← hf.periodic x k]
    exact Measure.eqOn_of_ae_eq ha hf.cont.continuousOn continuousOn_const (cell_regular h) hk
  · intro hz
    exact (localMass.congr hf.cont continuous_const hz).trans localMass.zero

/-! ## Quiet fields -/

lemma first_rest : firstTime < rest := by unfold firstTime rest; darith [τpos]
lemma rest_mark : rest < mark := by unfold rest mark; darith [τpos]
lemma rest_top (h : Span) : rest < topTime := rest_mark.trans (mark_top h)
lemma Span.start_rest (h : Span) : Start (slabTo rest) :=
  start_slabTo first_rest (rest_top h).le

lemma unique_rest : UniqueDiffOn ℝ (slabTo rest) := by
  obtain ⟨a,ha,hb⟩ := exists_between first_rest
  exact uniqueDiffOn_convex convex_slabTo ⟨fun _ => a, mem_interior_iff_mem_nhds.mpr
    ((continuous_apply (A := fun _ : Fin 4 => ℝ) 0).continuousAt (Icc_mem_nhds ha hb))⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f g : Fld E} {u : Fld F}

section
omit [Setup] [UIdx]
variable {s : Set (V 4)}

lemma Fine.eq_pd (hf : Fine f) (hg : Fine g)
    (hs : UniqueDiffOn ℝ s) (h : Set.EqOn f g s) (i : Fin 4) :
    Set.EqOn (pd i f) (pd i g) s := fun _ hx => by
  rw [← pdWithin_eq_pd (hs _ hx) (hf.diff _), ← pdWithin_eq_pd (hs _ hx) (hg.diff _)]
  exact h.pdWithin i hx

lemma Fine.eq_pds (hf : Fine f) (hg : Fine g)
    (hs : UniqueDiffOn ℝ s) (h : Set.EqOn f g s) (l : Word) :
    Set.EqOn (pds l f) (pds l g) s := by
  induction l with
  | nil => exact h
  | cons i l ih => exact (hf.pds l).eq_pd (hg.pds l) hs ih i
end

namespace Quiet
open Size.Extensions

lemma zero : Quiet (0 : Fld E) := ⟨.zero, fun _ _ => rfl⟩

lemma add (hf : Quiet f) (hg : Quiet g) : Quiet (f+g) :=
  ⟨hf.toFine.add hg.toFine, fun _ hx => by rw [Pi.add_apply,hf.still _ hx,hg.still _ hx,add_zero]⟩

lemma neg (hf : Quiet f) : Quiet (-f) :=
  ⟨hf.toFine.neg, fun _ hx => by rw [Pi.neg_apply,hf.still _ hx,neg_zero]⟩

lemma sub (hf : Quiet f) (hg : Quiet g) : Quiet (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma pair (hf : Quiet f) (hu : Quiet u) : Quiet (fun x => (f x,u x)) :=
  ⟨hf.toFine.pair hu.toFine, fun _ hx => Prod.ext (hf.still _ hx) (hu.still _ hx)⟩

lemma lin (L : E →L[ℝ] F) (hf : Quiet f) : Quiet (fun x => L (f x)) :=
  ⟨hf.toFine.lin L, fun _ hx => by rw [hf.still _ hx, map_zero]⟩

lemma map [FiniteDimensional ℝ E] {L : E → F} (h : IsLinearMap ℝ L) (hf : Quiet f) :
    Quiet (fun x => L (f x)) :=
  hf.lin h.tubeCL

lemma bilin (L : E →L[ℝ] F →L[ℝ] G) (hf : Fine f) (hu : Quiet u) :
    Quiet (fun x => L (f x) (u x)) :=
  ⟨hf.bilin L hu.toFine, fun _ hx => by rw [hu.still _ hx,map_zero]⟩

lemma bilin' (L : E →L[ℝ] F →L[ℝ] G) (hf : Quiet f) (hu : Fine u) :
    Quiet (fun x => L (f x) (u x)) := hf.bilin L.flip hu

lemma pi {ι : Type} [Fintype ι] {u : ι → Fld E} (hu : ∀ i, Quiet (u i)) :
    Quiet (fun x i => u i x) :=
  ⟨.pi (fun i => (hu i).toFine), fun _ hx => funext fun i => (hu i).still _ hx⟩

lemma sum {ι : Type} {s : Finset ι} {u : ι → Fld E} (hu : ∀ i ∈ s, Quiet (u i)) :
    Quiet (∑ i ∈ s, u i) :=
  ⟨.sum (fun i hi => (hu i hi).toFine), fun _ hx => by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi => (hu i hi).still _ hx⟩

lemma first (hf : Quiet f) (x : V 3) : f (tx firstTime x) = 0 :=
  hf.still _ ⟨le_rfl, first_rest.le⟩

protected lemma pd (hf : Quiet f) (i : Fin 4) : Quiet (pd i f) :=
  ⟨hf.toFine.pd i, fun _ hx =>
    (hf.toFine.eq_pd .zero unique_rest (fun x => hf.still x) i hx).trans pd_zero⟩

protected lemma pds (hf : Quiet f) (l : Word) : Quiet (pds l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd i

lemma parts (hf : Quiet f) : Quiet (CEFE.parts f) := pi hf.pd

end Quiet

private lemma fine_cut : Fine (fun x =>
    Real.smoothTransition ((x 0 - firstTime)/(rest - firstTime))) :=
  ⟨Real.smoothTransition.contDiff.comp
    (((contDiff_apply ℝ ℝ 0).sub contDiff_const).div_const _),
    fun x _ => by simp only [Pi.add_apply, lat, tx_zero, add_zero]⟩

protected lemma Fine.trim (hf : Fine f) : Fine (trim f) :=
  fine_cut.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf

protected lemma Family.trim {f : Par → Fld E} (hf : Family f) :
    Family (fun p => trim (f p)) :=
  (Family.fixed fine_cut).bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf

protected lemma Quiet.trim (hf : Quiet f) : Quiet (trim f) :=
  hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ) fine_cut

lemma trim_le {x : V 4} (hx : x 0 ≤ firstTime) : trim f x = 0 := by
  rw [trim, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_nonneg.mpr first_rest.le)), zero_smul]

lemma Quiet.trim_ge (hf : Quiet f) {x : V 4} (hx : firstTime ≤ x 0) :
    trim f x = f x := by
  rcases le_total (x 0) rest with h | h
  · exact (hf.trim.still _ ⟨hx,h⟩).trans (hf.still _ ⟨hx,h⟩).symm
  rw [trim, Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr first_rest)).mpr (sub_le_sub h le_rfl)), one_smul]

lemma Quiet.trim_le_rest (hf : Quiet f) {x : V 4} (hx : x 0 ≤ rest) :
    trim f x = 0 :=
  (le_total ..).elim trim_le (fun h => hf.trim.still x ⟨h,hx⟩)

lemma Quiet.trim_pd (hf : Quiet f) (i : Fin 4) :
    trim (pd i f) = pd i (trim f) := by
  funext x
  rcases lt_or_ge (x 0) rest with h | h
  · have he : trim f =ᶠ[𝓝 x] 0 :=
      ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)).mono
        fun _ hy => hf.trim_le_rest hy.le
    rw [(hf.pd i).trim_le_rest h.le, he.pd_eq, pd_zero]
  · have hx := first_rest.trans_le h
    have he : trim f =ᶠ[𝓝 x] f :=
      ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds hx)).mono
        fun _ hy => hf.trim_ge hy.le
    rw [(hf.pd i).trim_ge hx.le, he.pd_eq]

/-! ## Through orders -/

omit [Setup] [UIdx] in
lemma mem_words {k : ℕ} {l : Word} : l ∈ words k ↔ l.length ≤ k := by
  induction k generalizing l with
  | zero => simp [words]
  | succ k ih => cases l <;> simp [words, ih]

namespace burden

variable {j k : ℕ}

lemma nonneg : 0 ≤ burden k f := Finset.sum_nonneg fun _ _ => mass_nonneg

lemma start : burden 0 f = mass 0 f := by simp [burden, words]

lemma mono (h : j ≤ k) : burden j f ≤ burden k f :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hm => mem_words.mpr ((mem_words.mp hm).trans h)) (fun _ _ _ => mass_nonneg)

lemma mass_le : mass 0 f ≤ burden k f := start.ge.trans (mono (Nat.zero_le _))

lemma term {l : Word} (h : l.length ≤ k) : mass 0 (pds l f) ≤ burden k f :=
  Finset.single_le_sum (f := fun l => mass 0 (pds l f)) (fun _ _ => mass_nonneg) (mem_words.mpr h)

lemma diff (l : Word) : burden k (pds l f) ≤ burden (k+l.length) f := by
  have hs : (words k).image (· ++ l) ⊆ words (k+l.length) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
    rw [mem_words,List.length_append]
    exact Nat.add_le_add_right (mem_words.mp hn) _
  unfold burden
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mass_nonneg))
  rw [Finset.sum_image (by intro _ _ _ _ he; exact List.append_cancel_right he)]
  simp only [pds_append, le_refl]

lemma deriv (i : Fin 4) : burden k (pd i f) ≤ burden (k+1) f := diff [i]

lemma congr (h : Span) (hf : Fine f) (hg : Fine g) (he : Set.EqOn f g slab) :
    burden k f = burden k g :=
  Finset.sum_congr rfl fun _ _ => localMass.congr (hf.pds _).cont (hg.pds _).cont
    (hf.eq_pds hg h.start.unique he _)

lemma add (hf : Fine f) (hg : Fine g) : burden k (f+g) ≤ burden k f + burden k g := by
  simp only [burden, hf.pdsAdd hg, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => localMass.add (hf.pds _).cont (hg.pds _).cont

lemma sub (hf : Fine f) (hg : Fine g) : burden k (f-g) ≤ burden k f + burden k g := by
  simp only [burden, hf.pdsSub hg, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => localMass.sub (hf.pds _).cont (hg.pds _).cont

end burden

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
