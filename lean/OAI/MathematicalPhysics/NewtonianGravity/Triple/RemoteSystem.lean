module

public import OAI.MathematicalPhysics.NewtonianGravity.Remote
public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Canonical
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMap
import OAI.MathematicalPhysics.NewtonianGravity.NC.Symplectic
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic

/-!
# Remote triple: equations and passage

* Equations of motion, with exact scaling factors in `remote_vec`, using
  `outerGrad` and `outerRemGrad` for the configuration gradients.
* Regularization and NC properties, extending to σ = 0.
* Return to unscaled variables via `morphism_unshrink`.
* Rotations and changes of units at fixed remote scale.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple

open scoped FastNormed FastBox FastBoxCLM FastCoord

open NC
open scoped RealInnerProductSpace

variable {d : ℕ} {σ : ℝ}

/-! ### Scaling and the form -/

lemma shrink_apply (σ : ℝ) (z : Pt d) :
    shrink σ z = ((σ • z.1.1, z.1.2), z.2) := rfl

lemma outerScale_apply (σ : ℝ) (z : Pt d) :
    outerScale σ z = ((σ • z.1.1, z.1.2), (σ • z.2.1, z.2.2)) := rfl

lemma remoteForm_apply (σ : ℝ) (z w : Pt d) :
    remoteForm σ d z w =
      σ⁻¹ * Symp.canon (V d) (outer d z) (outer d w) +
        Symp.canon (V d) (binary d z) (binary d w) := by
  rw [remoteForm, Symp.pull_apply, form_outer_binary]
  simp only [Symp.canon_apply, outer_apply, binary_apply, shrink_apply]
  vector

lemma shrink_inv_shrink (hσ : σ ≠ 0) (z : Pt d) : shrink σ⁻¹ (shrink σ z) = z := by
  simp only [shrink_apply, inv_smul_smul₀ hσ]

lemma shrink_shrink_inv (hσ : σ ≠ 0) (z : Pt d) : shrink σ (shrink σ⁻¹ z) = z := by
  simp only [shrink_apply, smul_inv_smul₀ hσ]

lemma ncAt_shrink (σ : ℝ) (d : ℕ) : NCAt (shrink (d := d)) σ := by
  unfold shrink
  nc

lemma ncAt_outerScale (σ : ℝ) (d : ℕ) : NCAt (outerScale (d := d)) σ := by
  unfold outerScale
  nc

open ContinuousLinearMap

lemma pairing_invertible (d : ℕ) : (pairing d).IsInvertible :=
  Symp.isInvertible_of_injective (fun _ _ h => ext_of_pairing (DFunLike.congr_fun h))
    (Symp.finrank_dual _).symm

/-- The operation taking gradient in the third argument. -/
private lemma ncAt_grad {f : M → ℝ → Q d → ℝ} {u}
    (hf : NCAt (fun p : M × ℝ × Q d => f p.1 p.2.1 p.2.2) u) :
    NCAt (fun p : M × ℝ × Q d =>
      (pairing d).inverse (fderiv ℝ (f p.1 p.2.1) p.2.2)) u := by
  apply NCAt.clm_apply (NCAt.const (ncConst_pairing d).inverse)
  let j : Q d →L[ℝ] M × ℝ × Q d := (inr ℝ _ _).comp (inr ℝ _ _)
  refine (hf.fderiv.clm_comp (NCAt.const (c := j) (by unfold j; nc))).congr ?_
  apply hf.eventually.mono
  intro p hp
  have hi : HasFDerivAt (fun q => (p.1, p.2.1, q)) j p.2.2 := by cd; exact fun _ => rfl
  exact (hp.analyticAt.differentiableAt.hasFDerivAt.comp p.2.2 hi).fderiv.symm

lemma isSymp_remoteForm (hσ : σ ≠ 0) (d : ℕ) : Symp.IsSymp (remoteForm σ d) :=
  (isSymp_form d).pull
    ⟨Function.LeftInverse.injective (shrink_shrink_inv hσ),
      fun z => ⟨_, shrink_inv_shrink hσ z⟩⟩

lemma remoteForm_outerScale (hσ : σ ≠ 0) (z w : Pt d) :
    remoteForm σ d (outerScale σ z) w = form d z w := by
  rw [remoteForm_apply, form_outer_binary]
  simp only [outer_apply, binary_apply, outerScale_apply, Symp.canon_apply]
  vector [hσ]

lemma form_outerScale (σ : ℝ) (z w : Pt d) :
    form d (outerScale σ z) w = form d z (outerScale σ w) := by
  simp only [form_apply, pairing_apply, outerScale_apply]
  vector

lemma outerScale_binaryInj (σ : ℝ) (x : V d × V d) :
    outerScale σ (binaryInj d x) = binaryInj d x := by
  simp only [outerScale_apply, binaryInj_apply, smul_zero]

/-! ### Remote data -/

namespace Split

variable (s : Split)

section
variable (m : M) (σ : ℝ)

/-- Configuration gradient of the exterior potential function. -/
def outerGrad (q : Q d) : Q d :=
  (pairing d).inverse (fderiv ℝ (s.outerU m σ) q)

/-- Same for the remainder. -/
def outerRemGrad (q : Q d) : Q d :=
  (pairing d).inverse (fderiv ℝ (s.outerRem m σ) q)

lemma remote_proj (i) : (s.remote m σ d).proj i = binary d := rfl

lemma remote_inj (i) : (s.remote m σ d).inj i = binaryInj d := rfl

lemma remote_k (i) : (s.remote m σ d).k i = s.k m := rfl

lemma remote_h0 (z : Pt d) :
    (s.remote m σ d).h0 z = K z.2 - σ * s.outerU m σ z.1 := rfl

lemma remote_dom :
    (s.remote m σ d).dom = {z | z.1 ∈ s.outerDom m σ} := rfl

lemma remote_pois :
    (s.remote m σ d).pois = (outerScale σ).comp (form d).inverse := rfl

lemma remote_ordinary {z : Pt d} :
    z ∈ (s.remote m σ d).ordinary ↔ z.1 ∈ s.outerDom m σ ∧ z.1.2 ≠ 0 := by
  simp only [RegSys.ordinary, RegSys.q, remote_proj, binary_apply, remote_dom,
    Set.mem_ofPred_eq, forall_const]

lemma remote_H (z : Pt d) :
    (s.remote m σ d).H z = K z.2 - σ * s.outerU m σ z.1 - s.k m / ‖z.1.2‖ := by
  simp only [RegSys.H, remote_h0, remote_k, RegSys.q, remote_proj, binary_apply]
  simp

lemma remote_compatible (hσ : σ ≠ 0) (d : ℕ) :
    (s.remote m σ d).Compatible (remoteForm σ d) := by
  refine ⟨isSymp_remoteForm hσ d, ContinuousLinearMap.ext fun a => ?_⟩
  symm
  rw [(isSymp_remoteForm hσ d).inverse_eq_iff, remote_pois, comp_apply]
  apply ContinuousLinearMap.ext; intro z
  rw [remoteForm_outerScale hσ, (isSymp_form d).apply_inverse]

end

section
variable {m : M} (hm : m.Pos) {q : Q d} {z : Pt d}
include hm

/-! ### Potential gradients -/

omit hm in
private lemma hasFDerivAt_grad {f : M → ℝ → Q d → ℝ}
    (hf : AnalyticAt ℝ (fun p : M × ℝ × Q d => f p.1 p.2.1 p.2.2) (m, σ, q)) :
    HasFDerivAt (f m σ) (pairing d ((pairing d).inverse (fderiv ℝ (f m σ) q))) q := by
  rw [(pairing_invertible d).self_apply_inverse]
  have hi : AnalyticAt ℝ (fun q => (m, σ, q)) q :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact (hf.comp_of_eq hi rfl).differentiableAt.hasFDerivAt

lemma hasFDerivAt_outerU (hq : q ∈ s.outerDom m σ) :
    HasFDerivAt (s.outerU m σ) (pairing d (s.outerGrad m σ q)) q :=
  hasFDerivAt_grad (s.ncAt_outerU hm hq).analyticAt

lemma hasFDerivAt_outerRem (hx : q.1 ≠ 0) (hq : q ∈ s.outerDom m σ) :
    HasFDerivAt (s.outerRem m σ) (pairing d (s.outerRemGrad m σ q)) q :=
  hasFDerivAt_grad (s.ncAt_outerRem hm hx hq).analyticAt

lemma outerGrad_expansion (hx : q.1 ≠ 0) (hq : q ∈ s.outerDom m σ) :
    s.outerGrad m σ q =
      (Kepler.force (s.kappa m) q.1, 0) + σ ^ 2 • s.outerRemGrad m σ q := by
  apply ext_of_pairing
  intro v
  have he : Filter.EventuallyEq (nhds q) (s.outerU m σ)
      (fun q => s.kappa m / ‖q.1‖ + σ ^ 2 * s.outerRem m σ q) := by
    filter_upwards [(s.isOpen_outerDom m σ d).mem_nhds hq,
      continuousAt_fst.eventually_ne hx] with q hq hx
    exact s.outerU_expansion hm hx hq
  have h := AutoDiff.diffEq ℝ he v
  fd [s.hasFDerivAt_outerU hm hq, s.hasFDerivAt_outerRem hm hx hq] at h
  · rw [h, map_add, add_apply, pairing_apply (Kepler.force _ _, 0), Kepler.force]
    vector
  · exact hx
  · exact norm_ne_zero_iff.mpr hx

lemma outerGrad_zero (hx : q.1 ≠ 0) :
    s.outerGrad m 0 q = (Kepler.force (s.kappa m) q.1, 0) := by
  rw [outerGrad_expansion _ hm hx ((s.mem_outerDom_zero hm).mpr hx), sq, zero_mul,
    zero_smul, add_zero]

lemma ncAt_outerGrad (hq : q ∈ s.outerDom m σ) :
    NCAt (fun p : M × ℝ × Q d => s.outerGrad p.1 p.2.1 p.2.2) (m, σ, q) :=
  ncAt_grad (s.ncAt_outerU hm hq)

lemma ncAt_outerRemGrad (hx : q.1 ≠ 0) (hq : q ∈ s.outerDom m σ) :
    NCAt (fun p : M × ℝ × Q d => s.outerRemGrad p.1 p.2.1 p.2.2) (m, σ, q) :=
  ncAt_grad (s.ncAt_outerRem hm hx hq)

/-! ### Validity and equations -/

omit hm in
private lemma fst_add_binaryInj (z : Pt d) (v : V d) :
    (z + binaryInj d (0, v)).1 = z.1 := by
  simp only [binaryInj_apply, Prod.fst_add, Prod.mk_zero_zero, add_zero]

private lemma ncAt_remote_h0 (hz : z ∈ (s.remote m σ d).dom) :
    NCAt (fun p : (M × ℝ) × Pt d => (s.remote p.1.1 p.1.2 d).h0 p.2) ((m, σ), z) := by
  simp only [remote_h0]
  apply NCAt.sub
  · nc [ncAt_K z.2]
  · apply NCAt.mul
    · nc
    · exact (s.ncAt_outerU hm hz).fun_comp (x := ((m, σ), z))
        (f := fun p => (p.1.1, p.1.2, p.2.1)) (by nc)

lemma remote_valid (σ : ℝ) (d : ℕ) : (s.remote m σ d).Valid := by
  have h := isSymp_form d
  constructor
  · intro a b
    obtain ⟨z, rfl⟩ := h.surjective a
    obtain ⟨w, rfl⟩ := h.surjective b
    simp only [remote_pois, comp_apply, h.inverse_apply]
    rw [← form_outerScale, h.skew]
  · intro i x
    rw [remote_proj, remote_inj, binary_binaryInj]
  · intro i x
    have he : ((Symp.canon (V d)) x).comp (binary d) = form d (binaryInj d x) :=
      ContinuousLinearMap.ext fun z => (form_binaryInj x z).symm
    rw [remote_pois, remote_proj, remote_inj, he, comp_apply,
        h.inverse_apply, outerScale_binaryInj]
  · intro i j v
    rw [RegSys.q, remote_proj, remote_inj, binary_binaryInj]
  · exact fun _ => s.k_pos hm
  · exact (s.isOpen_outerDom m σ d).preimage continuous_fst
  · simp only [remote_dom, Set.mem_ofPred_eq, remote_inj, fst_add_binaryInj]
    exact fun _ _ _ => id
  · intro z hz
    exact (s.ncAt_remote_h0 hm hz).analyticAt.comp (analyticAt_const.prod analyticAt_id)
  · intro i z v hz
    rw [RegSys.p, remote_proj, remote_h0, remote_h0, remote_inj, fst_add_binaryInj,
        K_add_binaryInj]
    vector

lemma remote_vec (hz : z ∈ (s.remote m σ d).ordinary) :
    (s.remote m σ d).vec z =
      ((σ • z.2.1, z.2.2),
       (σ ^ 2 • (s.outerGrad m σ z.1).1,
        Kepler.force (s.k m) z.1.2 + σ • (s.outerGrad m σ z.1).2)) := by
  obtain ⟨hx, hy⟩ := (s.remote_ordinary m σ).mp hz
  let F := Kepler.force (s.k m) z.1.2
  have hd : HasFDerivAt (s.remote m σ d).H
      (form d (z.2, σ • s.outerGrad m σ z.1 + ((0:V d), F))) z := by
    rw [funext (s.remote_H m σ)]
    cd [hasFDerivAt_K z.2, s.hasFDerivAt_outerU hm hx]
    · exact hy
    · exact norm_ne_zero_iff.mpr hy
    · intro v
      simp only [form_apply, pairing_apply, F, Kepler.force]
      vector
  rw [RegSys.vec, remote_pois, comp_apply, hd.fderiv, (isSymp_form d).inverse_apply,
      outerScale_apply]
  unfold F
  vector

end

lemma remote_ncFamilyOn (d : ℕ) :
    RegSys.NCFamilyOn (fun p : M × ℝ => s.remote p.1 p.2 d) {p | p.1.Pos} := by
  constructor
  · exact Mass.isOpen_pos.preimage continuous_fst
  · exact fun _ hm => s.remote_valid hm _ d
  · simp only [remote_proj]
    exact fun _ _ _ => NCAt.const (ncConst_binary d)
  · simp only [remote_inj]
    exact fun _ _ _ => NCAt.const (ncConst_binaryInj d)
  · intro p hm _
    simp only [remote_k]
    nc [s.ncAt_k hm]
  · intro p _
    simp only [remote_pois]
    nc [ncAt_outerScale p.2 d, (ncConst_form d).inverse]
  · simp only [remote_dom, Set.mem_ofPred_eq]
    exact (s.isOpen_outerDom_joint d).preimage
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd.fst))
  · exact fun p hm z hz => s.ncAt_remote_h0 hm hz

lemma remote_familyOn (d : ℕ) :
    RegSys.FamilyOn (fun p : M × ℝ => s.remote p.1 p.2 d) {p | p.1.Pos} :=
  (s.remote_ncFamilyOn d).familyOn

/-! ### Comparison at σ > 0 -/

variable {m : M} (hm : m.Pos) (hσ : 0 < σ) {z w : Pt d}
include hm hσ

lemma H_unshrink (z : Pt d) :
    s.H m (shrink σ⁻¹ z) = (s.remote m σ d).H z := by
  rw [H, remote_H, shrink_apply, s.U_eq_outerU hm hσ]
  simp only [smul_inv_smul₀ hσ.ne']
  change K z.2 - (_ + σ * s.outerU m σ z.1) = _
  vector

private lemma clearFor_unshrink (z : Pt d) :
    (s.reg m d).ClearFor (fun _ : Unit => s) (shrink σ⁻¹ z) ↔ z ∈ (s.remote m σ d).dom := by
  have hr (t) : t ∉ Set.range (fun _ : Unit => s) ↔ t ≠ s := by simp
  simp only [RegSys.ClearFor, reg_dom, Set.mem_univ, hr, RegSys.q, reg_proj, remote_dom,
    comp_apply, binary_apply, change_apply, shrink_apply, Set.mem_ofPred_eq, true_and]
  rw [← s.scaled_mem_outerDom hm hσ.ne']
  simp only [smul_inv_smul₀ hσ.ne']

lemma canonical_unshrink (d : ℕ) :
    (s.remote m σ d).CanonicalMap (s.reg m d) (fun _ => s) 1 1 (shrink σ⁻¹) where
  source := s.remote_valid hm σ d
  target := s.valid hm d
  inj := fun _ _ _ => Subsingleton.elim _ _
  pos := one_pos
  ne := one_ne_zero
  tensor := by
    rw [(s.remote_compatible m σ hσ.ne' d).pois_eq, reg_pois, mul_one]
    apply RegSys.TensorMap.of_forms (isSymp_remoteForm hσ.ne' d) (isSymp_form d) one_ne_zero
    intro z w
    rw [one_mul, remoteForm, Symp.pull_apply]
  proj i := by
    refine ⟨1, fun _ => rfl, fun z => ?_⟩
    rw [reg_proj, comp_apply, s.change_self hm]
    simp only [RegSys.q, RegSys.p, remote_proj, one_smul, one_apply_eq_self, binary_apply,
      shrink_apply]
  k i := by rw [reg_k, remote_k, one_pow, mul_one, one_mul]
  dom := s.clearFor_unshrink hm hσ
  energy z := by rw [reg_H, s.H_unshrink hm hσ, one_pow, one_mul]

lemma unshrink_mem_dom :
    shrink σ⁻¹ z ∈ s.dom m ↔ z ∈ (s.remote m σ d).ordinary := by
  rw [← reg_ordinary]
  exact (s.canonical_unshrink hm hσ d).ordinary

lemma vec_unshrink (hz : z ∈ (s.remote m σ d).ordinary) :
    s.vec m (shrink σ⁻¹ z) = shrink σ⁻¹ ((s.remote m σ d).vec z) := by
  rw [(s.canonical_unshrink hm hσ d).vec hz, s.reg_vec hm
    ((s.unshrink_mem_dom hm hσ).mpr hz), div_one, one_smul]

lemma morphism_unshrink (d : ℕ) :
    (s.remote m σ d).Morphism (s.reg m d) (fun _ => s) 1 1 (shrink σ⁻¹) :=
  (s.canonical_unshrink hm hσ d).morphism

lemma pass_unshrink {t : ℝ} (hp : (s.remote m σ d).PassOrd z w t) :
    s.Pass m t (shrink σ⁻¹ z) (shrink σ⁻¹ w) := by
  have hp' := (s.morphism_unshrink hm hσ d).passOrd hp
  rw [div_one, one_mul] at hp'
  exact hp'

lemma morphism_toSys (d : ℕ) :
    (s.remote m σ d).Morphism (sys m d) (fun _ => s) 1 1
      ((s.change A m).comp (shrink σ⁻¹)) := by
  have h := ((s.canonical_unshrink hm hσ d).then_comp (s.canonical_change A hm d)).morphism
  rw [mul_one] at h
  exact h

end Split
end OAI.MathematicalPhysics.NewtonianGravity.Triple

/-! ### Symmetries and scaling -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple

open scoped FastNormed FastBox FastBoxCLM FastCoord

variable {d d' : ℕ}

lemma shrink_mapPt (σ : ℝ) (R : V d →L[ℝ] V d') (z : Pt d) :
    shrink σ (mapPt R z) = mapPt R (shrink σ z) := by
  simp only [shrink_apply, mapPt_apply, mapQ_apply, map_smul]

lemma shrink_scale (σ a b : ℝ) (z : Pt d) :
    shrink σ (scale a b z) = scale a b (shrink σ z) := by
  simp only [shrink_apply, scale_apply]
  vector

lemma shrink_pt (σ : ℝ) (u : Scale) (z : Pt d) :
    shrink σ (u.pt z) = u.pt (shrink σ z) := shrink_scale ..

namespace Split

variable (s : Split) {m : M} (hm : m.Pos) {σ t : ℝ} {z w : Pt d}
include hm

/-! ### Orthogonal symmetry -/

section

variable {R : V d →L[ℝ] V d} (hR : ∀ v, ‖R v‖ = ‖v‖)
include hR

omit hm in
lemma remote_H_mapPt (σ : ℝ) (z : Pt d) :
    (s.remote m σ d).H (mapPt R z) = (s.remote m σ d).H z := by
  simp only [remote_H, mapPt_apply, K_mapQ hR, outerU_mapQ _ _ hR]
  simp only [mapQ_apply, hR]

omit hm in
lemma remote_ordinary_mapPt :
    mapPt R z ∈ (s.remote m σ d).ordinary ↔ z ∈ (s.remote m σ d).ordinary := by
  simp only [remote_ordinary, mapPt_apply, mapQ_mem_outerDom _ _ hR]
  rw [mapQ_apply]
  apply and_congr_right'; rw [← norm_ne_zero_iff]
  dsimp only
  rw [hR, norm_ne_zero_iff]

lemma remote_canonical_mapPt (σ : ℝ) :
    (s.remote m σ d).CanonicalMap (s.remote m σ d) id 1 1 (mapPt R) where
  source := s.remote_valid hm σ d
  target := s.remote_valid hm σ d
  inj := Function.injective_id
  pos := one_pos
  ne := one_ne_zero
  tensor := by
    rw [remote_pois, mul_one]
    apply (tensorMap_mapPt hR).left
    intro z
    simp only [mapPt_apply, outerScale_apply, mapQ_apply, map_smul]
  proj _ := by
    refine ⟨R, hR, fun z => ?_⟩
    simp only [remote_proj, RegSys.q, RegSys.p, binary_apply, mapPt_apply, mapQ_apply, one_smul]
  k _ := by simp
  dom z := by
    rw [RegSys.clearFor_of_surjective Function.surjective_id, remote_dom]
    exact s.mapQ_mem_outerDom m hR
  energy z := by rw [one_pow, one_mul, remote_H_mapPt _ hR]

lemma remote_morphism_mapPt (σ : ℝ) :
    (s.remote m σ d).Morphism (s.remote m σ d) id 1 1 (mapPt R) :=
  (s.remote_canonical_mapPt hm hR σ).morphism

lemma remote_passOrd_mapPt :
    (s.remote m σ d).PassOrd (mapPt R z) (mapPt R w) t ↔
      (s.remote m σ d).PassOrd z w t := by
  simpa only [div_one, one_mul] using
    (s.remote_canonical_mapPt hm hR σ).passOrd_iff Function.surjective_id
      (z := z) (w := w) (t := t)

end

/-! ### Units -/

variable {u : Scale} (hu : u.Pos)
include hu

-- As in related formulas we assume positive masses here (not needed).
set_option linter.unusedSectionVars false in
lemma gap_units (σ : ℝ) (q : Q d) (i) :
    s.gap (u.mass • m) σ (u.pos • q) i = u.length • s.gap m σ q i := by
  simp only [gap, outerDelta, offset, Mode.write_smul_mass _ _ hu.mass, Mode.red_smul_mass,
    Real.sqrt_mul hu.mass.le, Prod.smul_fst, Prod.smul_snd, smul_apply, map_smul, Pi.smul_apply]
  unfold Scale.pos
  vector [Real.sqrt_pos_of_pos hu.mass]

lemma outerU_units (σ : ℝ) (q : Q d) :
    s.outerU (u.mass • m) σ (u.pos • q) = u.energy * s.outerU m σ q := by
  simp only [outerU, Pi.smul_apply, smul_eq_mul, gap_units _ hm hu,
    norm_smul, Real.norm_of_nonneg hu.length.le]
  unfold Scale.energy Scale.length
  vector [hu.mass]

lemma remote_H_pt (σ : ℝ) (z : Pt d) :
    (s.remote (u.mass • m) σ d).H (u.pt z) = u.energy * (s.remote m σ d).H z := by
  simp only [remote_H, Scale.pt_apply, Scale.K_units hu, k_units _ _ hu,
    outerU_units _ hm hu, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hu.pos.le]
  vector [hu.pos]

lemma remote_canonical_pt (σ : ℝ) (d : ℕ) :
    (s.remote m σ d).CanonicalMap (s.remote (u.mass • m) σ d) id u.pos u.vel u.pt where
  source := s.remote_valid hm σ d
  target := s.remote_valid (hu.mass_smul hm) σ d
  inj := Function.injective_id
  pos := hu.pos
  ne := hu.vel.ne'
  tensor := by
    rw [remote_pois, remote_pois]
    apply (Scale.tensorMap_pt hu d).left
    intro z
    simp only [Scale.pt_apply, outerScale_apply]
    vector
  proj _ := by
    refine ⟨1, fun _ => rfl, fun z => ?_⟩
    simp only [RegSys.q, RegSys.p, remote_proj, one_apply_eq_self, binary_apply,
      Scale.pt_apply, Prod.smul_snd]
  k i := by rw [remote_k, remote_k, k_units _ _ hu, hu.vel_sq]
  dom z := by
    rw [RegSys.clearFor_of_surjective Function.surjective_id, remote_dom, remote_dom]
    simp only [Set.mem_ofPred_eq, mem_outerDom, Scale.pt_apply, gap_units _ hm hu,
      smul_ne_zero_iff, and_iff_right hu.length.ne']
  energy z := by rw [remote_H_pt _ hm hu, hu.vel_sq]

lemma remote_ordinary_pt :
    u.pt z ∈ (s.remote (u.mass • m) σ d).ordinary ↔ z ∈ (s.remote m σ d).ordinary :=
  (s.remote_canonical_pt hm hu σ d).ordinary

lemma remote_morphism_pt (σ : ℝ) (d : ℕ) :
    (s.remote m σ d).Morphism (s.remote (u.mass • m) σ d) id u.pos u.vel u.pt :=
  (s.remote_canonical_pt hm hu σ d).morphism

lemma remote_passOrd_pt :
    (s.remote (u.mass • m) σ d).PassOrd (u.pt z) (u.pt w) (u.time * t) ↔
      (s.remote m σ d).PassOrd z w t := by
  rw [← hu.pos_div_vel]
  exact (s.remote_canonical_pt hm hu σ d).passOrd_iff Function.surjective_id

end Split
end OAI.MathematicalPhysics.NewtonianGravity.Triple
