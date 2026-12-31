module

public import OAI.MathematicalPhysics.NewtonianGravity.Level
public import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Disintegration

/-!
# Lab base measure on centered joints

On every laboratory level the base measure projects absolutely continuously to
centered energy-angular parameters. Indeed this projection is submersive in center
variables alone, a.e., because the center variables are free and generically have
nonzero angular momentum.

We also give the more precise projection statement used for Paper IV.
The pushforward of lab volume to centered data on any prescribed lab level
is exactly ∞ times centered volume, restricted (when lab energy `E`
is prescribed) to centered energies `< E`: `Mass.Pos.map_central_lab`.
As in Paper I, fixing the projected parameters leaves a free coordinate
in the direction of the center velocity. Technically we work with this
coordinate already on the trunk, showing the corresponding fibers have
infinite volume via a shear, then use `Mass.Pos.vol_disintegrate`.
This also handles the unrestricted lab and the lab energy levels.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal FastNormed FastBox FastVolume

variable {d : ℕ}

lemma Mass.measurable_vol_joint {ι : Type} [Fintype ι] (m : Mass ι)
    {s : Set (Phase ι d)} (hs : MeasurableSet s) :
    Measurable (fun p : ℝ × Biv d => m.vol (.joint p.1 p.2) s) := by
  simp only [Mass.vol_apply]
  exact measurable_const.mul
    ((measurable_fiberVol_apply m.trunk (hs.inter isOpen_ordinary.measurableSet)).comp
      (measurable_const.prodMk measurable_id))

namespace LevelLab

private def W (a : Trunk d) := wedge a.1.1 a.1.2

/-- Project trunk data to centered joint parameters. -/
@[expose] def G (a : Trunk d) := (a.energy, a.angular)

private lemma smooth_W : ContDiff ℝ 1 (W (d := d)) :=
  (wedge.contDiff.comp (contDiff_fst.fst)).clm_apply (contDiff_fst.snd)

lemma smooth_G : ContDiff ℝ 1 (G (d := d)) :=
  (contDiff_snd.fst.sub ((contDiff_fst.snd.norm_sq (𝕜 := ℝ)).div_const 2)).prodMk
    (contDiff_snd.snd.sub smooth_W)

private lemma deriv_W (a b : Trunk d) :
    fderiv ℝ W a b = wedge a.1.1 b.1.2 + wedge b.1.1 a.1.2 := by
  have h : HasFDerivAt (fun x => x) (ContinuousLinearMap.id ℝ _) a := hasFDerivAt_id a
  exact congr($( ((wedge.hasFDerivAt.comp a h.fst.fst).clm_apply h.fst.snd).fderiv ) b)

private lemma deriv_G (a b : Trunk d) :
    fderiv ℝ G a b = (b.2.1 - ⟪a.1.2, b.1.2⟫,
      b.2.2 - (wedge a.1.1 b.1.2 + wedge b.1.1 a.1.2)) := by
  change fderiv ℝ (fun x => (x.2.1 - ‖x.1.2‖ ^ 2 / 2, x.2.2 - W x)) a b = _
  simp only [div_eq_inv_mul]
  have h : HasFDerivAt (fun x => x) (ContinuousLinearMap.id ℝ _) a := hasFDerivAt_id a
  have he := h.snd.fst.fun_sub (h.fst.snd.norm_sq.const_mul 2⁻¹)
  have hj := h.snd.snd.fun_sub ((smooth_W.differentiable one_ne_zero a).hasFDerivAt)
  rw [(he.prodMk hj).fderiv, ← deriv_W]
  refine Prod.ext ?_ rfl
  change b.2.1 - 2⁻¹ * (2 • ⟪a.1.2, b.1.2⟫) = _
  rw [two_smul]; ring

variable {l : Level d} (hd : d = 2 ∨ d = 3) (hl : l.isLab)

include hl

private lemma proj_lab (x y : V d) : l.proj ((x, y), 0) = 0 := by
  cases l <;> first | rfl | contradiction

include hd

private lemma ae_ne_zero : ∀ᵐ a ∂l.base, W a ≠ 0 := by
  -- If W vanishes then differentiating this equality twice (a.e.) in center
  -- variables would give a contradiction with `wedge x y ≠ 0`.
  obtain ⟨x, y, h⟩ : ∃ x y : V d, wedge x y ≠ 0 := by
    let k : Fin (bivDim d) := ⟨0, by rcases hd with rfl | rfl <;> decide⟩
    exact ⟨_, _, (wedge_single k).trans_ne (norm_ne_zero_iff.mp (by simp))⟩
  let L : Trunk d →L[ℝ] Biv d := (wedge x).comp
    ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.fst ..))
  filter_upwards [ae_fiberVol_deriv_eq_zero l.proj l.value W 0,
    ae_fiberVol_deriv_eq_zero l.proj l.value L 0] with a h₁ h₂
  intro ha
  have e := h₁ smooth_W.contDiffAt ha ((x, 0), 0)
    (by rw [l.proj.fderiv]; exact proj_lab hl ..)
  rw [deriv_W] at e
  change wedge _ 0 + L a = 0 at e
  rw [map_zero, zero_add] at e
  have e' := h₂ L.contDiff.contDiffAt e ((0, y), 0)
    (by rw [l.proj.fderiv]; exact proj_lab hl ..)
  rw [L.fderiv] at e'
  exact h e'

omit hl in
private lemma solve (x y : V d) (h : wedge x y ≠ 0) (E : ℝ) (J : Biv d) :
    ∃ u v, ⟪y, v⟫ = E ∧ wedge x v + wedge u y = J := by
  obtain ⟨u, v, huv⟩ := exists_dwedge_eq hd h J
  let t := (E - ⟪y, v⟫) / ⟪y, y⟫
  refine ⟨u - t • x, v + t • y, ?_, ?_⟩
  · have hy : y ≠ 0 := by rintro rfl; exact h (map_zero _)
    rw [inner_add_right, real_inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hy)]
    abel
  · rw [map_add, map_smul, wedge_swap (u - _), map_sub, map_smul, wedge_swap y,
      wedge_swap y, smul_neg, ← huv]
    abel

private lemma reg (a : Trunk d) (ha : W a ≠ 0) : a ∈ regularSet (fun x => (l.proj x, G x)) := by
  refine ⟨(l.proj.contDiff.prodMk smooth_G).contDiffAt, ?_⟩
  rintro ⟨p, E, J⟩
  obtain ⟨⟨⟨x, y⟩, e, j⟩, hp⟩ := l.surjective_proj p
  obtain ⟨u, v, he, hj⟩ := solve hd _ _ ha (e - E) (j - J)
  refine ⟨((u, v), e, j), ?_⟩
  rw [(l.proj.hasFDerivAt.prodMk
    ((smooth_G.differentiable one_ne_zero a).hasFDerivAt)).fderiv]
  apply Prod.ext
  · change l.proj _ = p
    rw [← hp, ← sub_eq_zero, ← map_sub, Prod.mk_sub_mk, sub_self]
    exact proj_lab hl ..
  · change fderiv ℝ G a _ = _
    rw [deriv_G]
    exact Prod.ext (by dsimp; rw [he, sub_sub_cancel]) (by dsimp; rw [hj, sub_sub_cancel])

end LevelLab

lemma exists_orth_wedgeMap (hd : d = 2 ∨ d = 3) {x y : Biv d}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ R : V d →L[ℝ] V d, (∀ v, ‖R v‖ = ‖v‖) ∧ wedgeMap R x = y := by
  rcases hd with rfl | rfl
  · have h := hy.trans hx.symm
    rw [norm_biv_two, norm_biv_two, abs_eq_abs] at h
    rcases h with h | h
    · exact ⟨1, fun _ => rfl, by rw [wedgeMap_one, biv_two y, h, ← biv_two]; rfl⟩
    · refine ⟨_, isOrth_flipAxis 2 0, ?_⟩
      rw [wedgeMap_two, det_flipAxis (by decide), biv_two y, h, neg_smul, ← biv_two]
      exact neg_one_smul ℝ x
  · obtain ⟨R, hR, h⟩ := exists_isRot_map (d := 3) (.inr rfl) hx hy
    exact ⟨R, hR.isOrth, by rw [hR.wedgeMap_three]; exact h⟩

/-- Admissible centered energies under a laboratory level. -/
@[expose] def Level.energyRange : Level d → Set ℝ
  | .labEnergy E | .labJoint E _ => Iio E
  | _ => univ

lemma Level.isOpen_energyRange (l : Level d) : IsOpen l.energyRange := by
  cases l <;> first | exact isOpen_univ | exact isOpen_Iio

namespace LevelLab

variable (hd : d = 2 ∨ d = 3) {l : Level d} (hl : l.isLab)

/-! ### The image in centered parameters -/

include hd

/-- Choose center variables realizing any positive kinetic energy and any angular momentum. -/
lemma realize (w : Biv d) {k : ℝ} (hk : 0 < k) :
    ∃ q v : V d, ‖v‖ ^ 2 / 2 = k ∧ wedge q v = w := by
  obtain ⟨y, hy, hyw⟩ : ∃ y : Biv d, ‖y‖ = 1 ∧ ‖w‖ • y = w := by
    by_cases h : w = 0
    · exact ⟨_, norm_north hd, by rw [h, norm_zero, zero_smul]⟩
    have h := norm_pos_iff.mpr h
    refine ⟨‖w‖⁻¹ • w, ?_, smul_inv_smul₀ h.ne' _⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']
  obtain ⟨R, hr, hw⟩ := exists_orth_wedgeMap hd (norm_north hd) hy
  let r := √(k * 2)
  have hp : 0 < k * 2 := mul_pos hk two_pos
  have hr' : 0 < r := Real.sqrt_pos.mpr hp
  refine ⟨(‖w‖ / r) • R (axis d 0), r • R (axis d 1), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hr'.le, hr, norm_axis (by omega), mul_one,
      Real.sq_sqrt hp.le, mul_div_cancel_right₀ _ two_ne_zero]
  · rw [map_smul, map_smul, smul_apply, ← wedgeMap_wedge, ← north, hw]
    rw [smul_smul, mul_div_cancel₀ _ hr'.ne', hyw]

include hl

private lemma ae_realize :
    ∀ᵐ p : ℝ × Biv d, p.1 ∈ l.energyRange →
      ∃ a, l.proj a = l.value ∧ G a = p ∧ W a ≠ 0 := by
  obtain ⟨J, hJ⟩ : ∃ J, ∀ x ∈ l.energyRange, ∃ E,
      x < E ∧ ∀ c, l.proj (c, E, J) = l.value := by
    cases l with
    | lab => exact ⟨0, fun x _ => ⟨_, lt_add_of_pos_right x one_pos, fun _ => rfl⟩⟩
    | labEnergy E => exact ⟨0, fun _ h => ⟨E, h, fun _ => rfl⟩⟩
    | labJoint E J => exact ⟨J, fun _ h => ⟨E, h, fun _ => rfl⟩⟩
    | _ => contradiction
  have : NeZero (bivDim d) := ⟨by rcases hd with rfl | rfl <;> decide⟩
  have hae : ∀ᵐ x : Biv d, x ≠ J := compl_mem_ae_iff.mpr (measure_singleton J)
  refine (Measure.quasiMeasurePreserving_snd.ae hae).mono fun p hp he => ?_
  obtain ⟨E, h, hl⟩ := hJ _ he
  have ne : J - p.2 ≠ 0 := sub_ne_zero.mpr hp.symm
  obtain ⟨q, v, hv, hq⟩ := realize hd (J - p.2) (sub_pos.mpr h)
  refine ⟨((q, v), E, J), hl _, Prod.ext ?_ ?_, by exact hq.trans_ne ne⟩
  · exact (congrArg (E - ·) hv).trans (sub_sub_cancel ..)
  · exact (congrArg (J - ·) hq).trans (sub_sub_cancel ..)

omit hd hl

private lemma vel_ne {a : Trunk d} (ha : W a ≠ 0) : a.1.2 ≠ 0 :=
  fun h => ha (by rw [W, h, map_zero])

include hd hl in
private lemma ae_range : ∀ᵐ a ∂l.base, (G a).1 ∈ l.energyRange := by
  filter_upwards [l.ae_proj_eq, ae_ne_zero hd hl] with a hp ha
  have h : (G a).1 < a.2.1 :=
    sub_lt_self _ (div_pos (sq_pos_of_pos (norm_pos_iff.mpr (vel_ne ha))) two_pos)
  cases l with
  | lab => trivial
  | labEnergy _ => exact h.trans_eq hp
  | labJoint _ _ => exact h.trans_eq (congrArg Prod.fst hp)
  | _ => contradiction

/-! ### Free coordinate on these fibers -/

open ContinuousLinearMap in
private def shear : Trunk d →L[ℝ] Trunk d :=
  .prodMap (.prod (fst .. + snd ..) (snd ..)) (.id ..)

private lemma jac_shear : jac (shear (d := d)) = 1 := by
  rw [shear, jac_prodMap, jac_id, mul_one,
    jac_upper_triangular rfl _ (.id ..) (.id ..), jac_id, one_mul]
  · exact fun x => add_zero x
  · exact fun _ => rfl

private def fiber (l : Level d) (p : ℝ × Biv d) : Measure (Trunk d) :=
  fiberVol (fun a => (l.proj a, G a)) (l.value, p)

include hl

private lemma shear_fiber (p : ℝ × Biv d) (s : Set (Trunk d)) :
    fiber l p (shear ⁻¹' s) = fiber l p s := by
  have hb : Function.Bijective (shear (d := d)) := jac_pos.mp (by rw [jac_shear]; exact one_pos)
  have hc : Carries (fiber l p) (fiber l p) shear univ := by
    refine carries_fiberVol_of_jac_one isOpen_univ shear.contDiff.contDiffOn hb.1.injOn
      (fun _ _ => by rw [shear.fderiv, jac_shear]) ?_ _
    intro a _
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · cases l <;> first | rfl | contradiction
    · change _ - wedge (a.1.1 + a.1.2) a.1.2 = _ - wedge a.1.1 a.1.2
      rw [map_add, add_apply, wedge_self, add_zero]; rfl
  simpa only [image_univ, hb.2.range_eq, univ_inter] using hc.measure_preimage s

include hd

private lemma ae_top :
    ∀ᵐ p : ℝ × Biv d, p.1 ∈ l.energyRange → fiber l p univ = ∞ := by
  filter_upwards [ae_realize hd hl] with p hp he
  obtain ⟨a, hp, hg, ha⟩ := hp he
  let f (a : Trunk d) := ⟪a.1.1, a.1.2⟫
  have eq (b : Trunk d) : f (shear b) = f b + ‖b.1.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact inner_add_left ..
  have hlt : f a < f (shear a) := (eq a).symm ▸
    lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr (vel_ne ha)))
  obtain ⟨r, hlo, hhi⟩ := exists_between hlt
  have cf : Continuous f := continuous_fst.fst.inner continuous_fst.snd
  let S := f ⁻¹' Ioi r
  have hm : MeasurableSet S := cf.measurable measurableSet_Ioi
  have sub : S ⊆ shear ⁻¹' S := fun b hb =>
    show r < f (shear b) from (show r < f b from hb).trans_le
      (by rw [eq b]; exact le_add_of_nonneg_right (sq_nonneg _))
  have pos : 0 < fiber l p (shear ⁻¹' S \ S) := by
    refine fiberVol_pos ⟨reg hd hl a ha, Prod.ext hp hg⟩ (Filter.inter_mem ?_ ?_)
    · exact (cf.comp shear.continuous).continuousAt (lt_mem_nhds hhi)
    · exact cf.continuousAt (show (Ioi r)ᶜ ∈ nhds (f a) by rw [compl_Ioi]; exact ge_mem_nhds hlo)
  by_contra fin
  rw [measure_sdiff sub hm.nullMeasurableSet
      (ne_top_of_le_ne_top fin (measure_mono (subset_univ _))),
    shear_fiber hl, tsub_self] at pos
  exact (lt_irrefl _ pos)

private lemma map_G :
    l.base.map G = (∞ : ℝ≥0∞) • volume.restrict (Prod.fst ⁻¹' l.energyRange) := by
  ext s hs
  rw [Measure.map_apply smooth_G.continuous.measurable hs, Measure.smul_apply,
    Measure.restrict_apply hs, smul_eq_mul, ← setLIntegral_const]
  have ht := hs.inter (measurable_fst l.isOpen_energyRange.measurableSet)
  refine Eq.trans ?_ ((setLIntegral_fiberVol_prod_apply l.proj G l.value
    MeasurableSet.univ ht).symm.trans ?_)
  · change _ = l.base _
    rw [univ_inter, preimage_inter, inter_assoc]
    symm
    exact measure_inter_conull ((ae_range hd hl).and ((ae_ne_zero hd hl).mono (reg hd hl)))
  · exact lintegral_congr_ae ((ae_restrict_iff' ht).mpr
      ((ae_top hd hl).mono fun _ h hp => h hp.2))

end LevelLab

open LevelLab

lemma Trunk.measurable_energy : Measurable (Trunk.energy (d := d)) :=
  smooth_G.fst.continuous.measurable

lemma Trunk.measurable_angular : Measurable (Trunk.angular (d := d)) :=
  smooth_G.snd.continuous.measurable

lemma Level.map_base_absolutelyContinuous (l : Level d) (hd : d = 2 ∨ d = 3)
    (hl : l.isLab) :
    l.base.map (fun a => (a.energy, a.angular)) ≪ volume := by
  change l.base.map G ≪ volume
  rw [map_G hd hl]
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

/-! ### Projected volumes -/

namespace Mass

variable {ι : Type} [Fintype ι]

lemma measurable_H (m : Mass ι) : Measurable (m.H (d := d)) := by
  unfold H
  apply Measurable.sub
  · exact (m.contDiff_K (n := 1)).continuous.measurable.comp measurable_snd
  · unfold U; fun_prop

namespace Pos

variable [Nontrivial ι] {m : Mass ι} (hm : m.Pos) (hd : d = 2 ∨ d = 3)
    {s : Set (Phase ι d)}
include hm hd

private lemma vol_base_dirac {l : Level d} {μ : Measure (ℝ × Biv d)} [SFinite μ]
    (e : l.base = (Measure.dirac 0).prod μ) (hs : MeasurableSet s) :
    m.vol l s = ∫⁻ p, m.vol (.joint p.1 p.2) s ∂μ := by
  have emb : MeasurableEmbedding (Prod.mk 0 : ℝ × Biv d → Trunk d) := .prodMk_left _ .id
  rw [hm.vol_disintegrate hd l hs, e, Measure.dirac_prod, emb.lintegral_map]
  exact lintegral_congr fun p => by
    simp [Trunk.energy, Trunk.angular, show (galilean 0 : Phase ι d → _) = id from
      funext galilean_zero]

lemma vol_centered_eq_joint (hs : MeasurableSet s) :
    m.vol .centered s = ∫⁻ p : ℝ × Biv d, m.vol (.joint p.1 p.2) s := by
  refine hm.vol_base_dirac hd ?_ hs
  rw [← fiberVol_id, ← fiberVol_comp_fst]; rfl

lemma vol_energy_eq_joint (E : ℝ) (hs : MeasurableSet s) :
    m.vol (.energy E) s = ∫⁻ J, m.vol (.joint E J) s := by
  have h : (Level.energy E : Level d).base =
      (Measure.dirac 0).prod ((Measure.dirac E).prod volume) := by
    rw [← fiberVol_id, ← fiberVol_id, ← fiberVol_comp_fst, ← fiberVol_prodMap]; rfl
  have emb : MeasurableEmbedding (Prod.mk E : Biv d → _) := .prodMk_left _ .id
  rw [hm.vol_base_dirac hd h hs, Measure.dirac_prod, emb.lintegral_map]

variable {A : Set ℝ}

private lemma vol_centered_inter_eq_joint (hs : MeasurableSet s) (hA : MeasurableSet A) :
    m.vol .centered (s ∩ m.H ⁻¹' A) =
      ∫⁻ p : ℝ × Biv d in Prod.fst ⁻¹' A, m.vol (.joint p.1 p.2) s := by
  rw [hm.vol_centered_eq_joint hd (hs.inter (m.measurable_H hA)),
    ← lintegral_indicator (measurable_fst hA)]
  apply lintegral_congr
  intro p
  have e := m.ae_mem_locus (.joint p.1 p.2)
  by_cases hp : p ∈ Prod.fst ⁻¹' A
  · rw [indicator_of_mem hp]
    exact measure_inter_conull (e.mono fun z hz => show m.H z ∈ A by
      rw [(m.mem_locus_joint.mp hz).2.2.1]
      exact hp)
  · rw [indicator_of_notMem hp]
    apply compl_mem_ae_iff.mp
    exact e.mono fun z hz h => hp (show p.1 ∈ A by
      rw [← (m.mem_locus_joint.mp hz).2.2.1]; exact h.2)

lemma vol_centered_inter_eq_energy (hs : MeasurableSet s) (hA : MeasurableSet A) :
    m.vol .centered (s ∩ m.H ⁻¹' A) = ∫⁻ E in A, m.vol (.energy E) s := by
  have e : Prod.fst ⁻¹' A = A ×ˢ (univ : Set (Biv d)) := by ext; simp
  rw [hm.vol_centered_inter_eq_joint hd hs hA, e, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (m.measurable_vol_joint hs).aemeasurable]
  exact lintegral_congr fun _ => (hm.vol_energy_eq_joint hd _ hs).symm

/-- Pushing any laboratory volume to centered data yields ∞ times
the centered volume in the allowed energy range. -/
lemma map_central_lab (l : Level d) (hl : l.isLab) :
    (m.vol l).map m.centralPhase =
      (∞ : ℝ≥0∞) • (m.vol .centered).restrict (m.H ⁻¹' l.energyRange) := by
  ext s hs
  have h := m.centralPhase (d := d) |>.continuous.measurable
  rw [Measure.map_apply h hs, hm.vol_disintegrate hd l (h hs), Measure.smul_apply,
    Measure.restrict_apply hs,
    hm.vol_centered_inter_eq_joint hd hs l.isOpen_energyRange.measurableSet,
    ← lintegral_smul_measure, ← map_G hd hl,
    lintegral_map (m.measurable_vol_joint hs) smooth_G.continuous.measurable]
  refine lintegral_congr fun a => measure_congr
    ((m.ae_mem_locus _).mono fun z hz => propext ?_)
  change m.centralPhase (galilean _ z) ∈ s ↔ z ∈ s
  rw [hm.centralPhase_galilean,
    hm.centralPhase_of_com_zero (m.mem_locus_joint.mp hz).2.1]

end Pos
end Mass

end OAI.MathematicalPhysics.NewtonianGravity
