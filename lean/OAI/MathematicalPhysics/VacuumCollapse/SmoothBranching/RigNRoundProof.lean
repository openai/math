module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNRound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky

/-!
# Round skies: existence and openness

Also constructs a smooth orthonormalization operation `lorOrtho` on
frames with timelike first column.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
sb_fix_matrix

variable {n : ℕ}

/-! ## Lorentz orthonormalization -/

section Ortho
variable {g E : Mat (n+1) (n+1)}

namespace LorOrtho

def e : V (n+1) := Pi.single 0 1

/-- Spatial columns projected off e₀. -/
def side (g : Mat (n+1) (n+1)) : Mat (n+1) n :=
  of fun i j => bilOrth g e (Pi.single j.succ 1) i

def correction (g : Mat (n+1) (n+1)) : Mat (n+1) (n+1) :=
  prependCol (timeUnit g e) (side g * (cholesky (pull g (side g)))⁻¹)

lemma correction_col : (correction g).col 0 = timeUnit g e := rfl

lemma side_succ (i j : Fin n) : side g i.succ j = if i = j then 1 else 0 := by
  simp [side, bilOrth, e, Pi.single_apply]

lemma correction_eta : correction (eta (n+1)) = 1 := by
  have h : side (eta (n+1)) = sliceIncl n := by
    ext i j
    change bilOrth .. = (sliceIncl n).col j i
    rw [sliceIncl_col, bilOrth, e, bil_single, eta_apply,
        ite_eq_right (Ne.symm j.succ_ne_zero), zero_div, zero_smul, sub_zero]
  rw [correction, h, pull_sliceIncl, sliceMetric_eta, cholesky_one, inv_one,
      Matrix.mul_one, timeUnit, e, bil_single, eta_zero, neg_neg, Real.sqrt_one,
      inv_one, one_smul]
  ext i j
  cases j using Fin.cases with
  | zero => rw [prependCol_apply_zero, Pi.single_apply, one_apply]
  | succ j =>
    rw [prependCol_apply_succ]
    change (sliceIncl n).col j i = _
    rw [sliceIncl_col, Pi.single_apply, one_apply]

variable (hg : Lorentz g) (ht : bil g e e < 0)
include hg ht

lemma side_perp (v : V n) : bil g e (side g *ᵥ v) = 0 := by
  rw [hg.bil_comm]
  exact perp_iff_col.mpr (fun i => (hg.bil_comm ..).trans (bil_bilOrth ht.ne _)) v

lemma side_pos : (pull g (side g)).PosDef := by
  refine hg.posDef_pull ?_ ht (side_perp hg ht)
  intro x y h
  ext i
  simpa [mulVec, dotProduct, side_succ] using congrFun h i.succ

lemma correction_pull : pull g (correction g) = eta (n+1) := by
  refine pull_prepend_eta hg.isSymm (bil_timeUnit ht) ?_ ?_
  · intro v
    rw [timeUnit, bil_smul_left, ← mulVec_mulVec, side_perp hg ht, mul_zero]
  · have hc := side_pos hg ht
    have h : pull 1 (cholesky (pull g (side g))) = pull g (side g) := by
      simpa only [pull, Matrix.mul_one, Matrix.one_mul] using cholesky_spec hc
    rw [pull_mul]
    nth_rw 1 [← h]
    rw [← pull_mul, mat_mul_inv (det_cholesky_pos hc).ne', pull_one]

lemma correction_det : 0 < (correction g).det := by
  have hs : (correction g).submatrix Fin.succ Fin.succ = (cholesky (pull g (side g)))⁻¹ := by
    ext i j
    simp [correction, prependCol_apply_succ, Matrix.mul_apply, side_succ]
  have h : (correction g) 0 0 = (√(-bil g e e))⁻¹ := by
    change timeUnit g e 0 = _
    rw [timeUnit, Pi.smul_apply, show (e : V (n+1)) 0 = 1 from Pi.single_eq_same ..,
        smul_eq_mul, mul_one]
  have hz (i : Fin n) : correction g i.succ 0 = 0 := by
    simp [correction, prependCol_apply_zero, timeUnit, e]
  have hp := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr ht)))
    (inv_pos.mpr (det_cholesky_pos (side_pos hg ht)))
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simpa [h, hz, hs, det_nonsing_inv] using hp

lemma smooth_correction {k : ℕ∞ω} : ContDiffAt ℝ k correction g := by
  have he : ContDiffAt ℝ k side g := contDiffAt_matrix.mpr fun i j =>
    contDiffAt_pi.mp (contDiffAt_id.bilOrth contDiffAt_const contDiffAt_const ht.ne) i
  have hc := side_pos hg ht
  exact (contDiffAt_id.timeUnit contDiffAt_const ht).prependCol (he.matrix_mul
    (((contDiffAt_cholesky hc).comp (f := fun x => pull x (side x)) g (contDiffAt_id.pull he)).matrix_inv
      (det_cholesky_pos hc).ne'))

end LorOrtho

open LorOrtho

/-- Smooth Lorentz orthonormalization, preserving time axis and orientation,
and making no change at orthonormal frames. -/
public def lorOrtho (g E : Mat (n+1) (n+1)) : Mat (n+1) (n+1) :=
  E * correction (pull g E)

lemma energy_pull : bil (pull g E) e e = bil g (E.col 0) (E.col 0) := by
  rw [e, bil_single, pull_apply]

public lemma lorOrtho_col_zero (g E : Mat (n+1) (n+1)) :
    (lorOrtho g E).col 0 = timeUnit g (E.col 0) := by
  rw [lorOrtho, mat_prod_col, correction_col, timeUnit, timeUnit,
      energy_pull, mulVec_smul, e, mulVec_single_one]

public lemma lorOrtho_eq (h : pull g E = eta (n+1)) : lorOrtho g E = E := by
  rw [lorOrtho, h, correction_eta, Matrix.mul_one]

public lemma pull_lorOrtho (hg : Lorentz g) (hd : E.det ≠ 0)
    (ht : bil g (E.col 0) (E.col 0) < 0) :
    pull g (lorOrtho g E) = eta (n+1) := by
  rw [lorOrtho, pull_mul]
  exact correction_pull (hg.pull hd) (energy_pull.trans_lt ht)

public lemma det_lorOrtho_pos (hg : Lorentz g) (hd : 0 < E.det)
    (ht : bil g (E.col 0) (E.col 0) < 0) :
    0 < (lorOrtho g E).det := by
  rw [lorOrtho, det_mul]
  exact mul_pos hd (correction_det (hg.pull hd.ne') (energy_pull.trans_lt ht))

lemma smoothComp {k : ℕ∞ω} {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {F : Y → Z} {x : X}
    (hf : ContDiffAt ℝ k f x) (hF : ContDiffAt ℝ k F (f x)) :
    ContDiffAt ℝ k (fun x => F (f x)) x :=
  hF.comp x hf

public lemma contDiffAt_lorOrtho {k : ℕ∞ω} (hg : Lorentz g) (hd : E.det ≠ 0)
    (ht : bil g (E.col 0) (E.col 0) < 0) :
    ContDiffAt ℝ k (fun x => lorOrtho x.1 x.2) (g,E) := by
  unfold lorOrtho
  refine contDiffAt_snd.matrix_mul ?_
  exact smoothComp (contDiffAt_fst.pull contDiffAt_snd)
    (smooth_correction (hg.pull hd) (energy_pull.trans_lt ht))

lemma tendstoComp {X Y Z : Type*} {l : Filter X} {m : Filter Y} {p : Filter Z}
    {f : X → Y} {F : Y → Z} (hf : Tendsto f l m) (hF : Tendsto F m p) :
    Tendsto (fun x => F (f x)) l p :=
  hF.comp hf

public protected lemma Extensions.Filter.Tendsto.lorOrtho {X : Type*} {l : Filter X}
    {g' E' : X → Mat (n+1) (n+1)} (h : Tendsto g' l (𝓝 g)) (h' : Tendsto E' l (𝓝 E))
    (hg : Lorentz g) (hd : E.det ≠ 0) (ht : bil g (E.col 0) (E.col 0) < 0) :
    Tendsto (fun x => lorOrtho (g' x) (E' x)) l (𝓝 (lorOrtho g E)) :=
  tendstoComp (h.prodMk_nhds h')
    (contDiffAt_lorOrtho (k := 0) hg hd ht).continuousAt.tendsto

end Ortho

/-! ## Isotropic diagonal metrics -/

lemma vert (t : ℝ) : tx (n := n) t 0 = t • Pi.single 0 (1 : ℝ) := by
  rw [← tx_single_zero, ← tx_smul, mul_one, smul_zero]

lemma invSqrt_sandwich {x : ℝ} (hx : 0 < x) : (√x)⁻¹ * x * (√x)⁻¹ = 1 := by
  rw [mul_comm _ x, mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hx.le, mul_inv_cancel₀ hx.ne']

public theorem isRound_diagonal {a b t δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hδ : 0 < δ) :
    IsRound (diagonal (fun i => if i = 0 then -a else b)) (tx t 0) δ := by
  let g : Mat 4 4 := diagonal (fun i => if i = 0 then -a else b)
  let E : Mat 4 4 := diagonal (fun i => if i = 0 then (√a)⁻¹ else (√b)⁻¹)
  change IsRound g _ δ
  have ha' := inv_pos.mpr (Real.sqrt_pos.mpr ha)
  have hb' := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have hv : g 0 0 < 0 := by simpa [g] using ha
  have hu : bil g (tx t 0) (tx t 0) < 0 := by
    rw [vert, bil_smul_smul, bil_single]
    exact mul_neg_of_pos_of_neg (pow_pos ht _) hv
  have hsp (v : V 3) : sp (E *ᵥ tx 1 v) = (√b)⁻¹ • v := by
    ext i
    simp [sp, E, mulVec_diagonal]
  refine ⟨E, ?_, hv, ⟨hu, ht⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine sliced_of_sliceMetric (isSymm_diagonal _) ?_ hu
    have hs : sliceMetric (m := 3) g = diagonal (fun _ => b) := by
      ext i j
      simp [sliceMetric_apply, g, diagonal_apply]
    rw [hs]
    exact PosDef.diagonal (fun _ => hb)
  · unfold g E pull
    rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j
    rw [diagonal_apply, eta_apply]
    split
    · split
      · rw [mul_neg, neg_mul, invSqrt_sandwich ha]
      · exact invSqrt_sandwich hb
    · rfl
  · refine ⟨_, div_pos ha' ht, ?_⟩
    rw [vert, smul_smul, div_mul_cancel₀ _ ht.ne']
    ext i
    simp only [E, col_apply, diagonal_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs
    · simp
    · rw [mul_zero]
  · unfold E
    rw [det_diagonal]
    exact Finset.prod_pos (fun _ _ => by split <;> assumption)
  · intro v h
    rwa [hsp, dir_smul hb', dir_eq h, sub_self, rad_zero]
  · have hs (w : V 4) : sp (g *ᵥ w) = b • sp w := by
      ext
      simp [sp, g, mulVec_diagonal]
    intro v h
    rwa [hs, dir_smul hb, hsp, dir_smul hb', dir_eq h, sub_self, rad_zero]

/-! ## Openness -/

public lemma sp_ne_zero_of_null {g : Mat (n+1) (n+1)} (hv : g 0 0 < 0) {k : V (n+1)}
    (h : bil g k k = 0) (hk : k ≠ 0) : sp k ≠ 0 := by
  intro e
  have he := (tx_sp k).symm
  rw [e, vert] at he
  rw [he, bil_smul_smul, bil_single] at h
  have h0 := sq_eq_zero_iff.mp (eq_zero_of_ne_zero_of_mul_right_eq_zero hv.ne h)
  exact hk (he.trans (by rw [h0, zero_smul]))

public lemma Sliced.sp_lower_ne_zero_of_null {g : Mat (n+1) (n+1)} (hg : Sliced g)
    {k : V (n+1)} (h : bil g k k = 0) (hk : k ≠ 0) : sp (g *ᵥ k) ≠ 0 := by
  apply sp_ne_zero_of_null hg.inv_neg
  · rw [bil, inv_mulVec_mulVec₀ hg.det_ne, dotProduct_comm]
    exact h
  · exact mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr hg.det_ne) hk

section Round
variable {g E : Mat 4 4} {T : V 4} {δ : ℝ}
namespace RoundFrame

variable (h : RoundFrame g T δ E) {v : V 3}
include h

public lemma null (hv : rad v = 1) :
    bil g (E *ᵥ tx 1 v) (E *ᵥ tx 1 v) = 0 := by
  rw [← bil_pull, h.ortho, bil_eta_tx, rad_eq_one.mp hv, one_mul, neg_add_cancel]

public lemma ray_ne : E *ᵥ tx 1 v ≠ 0 :=
  mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr h.det_pos.ne')
    (fun e => one_ne_zero (congrFun e 0))

public lemma spatial_ne (hv : rad v = 1) : sp (E *ᵥ tx 1 v) ≠ 0 :=
  sp_ne_zero_of_null h.vertical (h.null hv) h.ray_ne

public lemma dual_ne (hv : rad v = 1) : sp (g *ᵥ (E *ᵥ tx 1 v)) ≠ 0 :=
  h.sliced.sp_lower_ne_zero_of_null (h.null hv) h.ray_ne

omit h in
lemma eventually_angles {A : Mat 4 4}
    (hn : ∀ v : V 3, rad v = 1 → sp (A *ᵥ tx 1 v) ≠ 0)
    (ha : ∀ v : V 3, rad v = 1 → rad (dir (sp (A *ᵥ tx 1 v)) - v) < δ) :
    ∀ᶠ B in 𝓝 A, ∀ v : V 3, rad v = 1 → rad (dir (sp (B *ᵥ tx 1 v)) - v) < δ := by
  apply (isCompact_rad_eq 1).eventually_forall_of_forall_eventually
  intro v hv
  have hs : Tendsto (fun x => sp (x.1 *ᵥ tx 1 x.2)) (𝓝 (A,v)) (𝓝 (sp (A *ᵥ tx 1 v))) :=
    (continuous_fst.matrix_mulVec (continuous_const.tx continuous_snd)).sp.continuousAt
  have hd := tendstoComp hs (differentiableAt_dir (hn v hv)).continuousAt.tendsto
  exact (tendstoComp (hd.sub (continuous_snd.tendsto _))
    (continuous_rad.tendsto _)).eventually (gt_mem_nhds (ha v hv))

lemma eventually_dual :
    ∀ᶠ A in 𝓝 (g * E), ∀ v : V 3, rad v = 1 → rad (dir (sp (A *ᵥ tx 1 v)) - v) < δ :=
  eventually_angles (fun _ hv => by rw [← mulVec_mulVec]; exact h.dual_ne hv)
    (fun _ hv => by rw [← mulVec_mulVec]; exact h.dual _ hv)

end RoundFrame

lemma continuous_prepend (r : ℝ) (A : Mat 4 3) :
    Continuous (fun T => prependCol (r • T) A) :=
  (((contDiff_const (c := r)).smul contDiff_id).prependCol (k := 0) contDiff_const).continuous

public theorem IsRound.eventually (H : IsRound g T δ) :
    ∀ᶠ x : Mat 4 4 × V 4 in 𝓝 (g,T), x.1.IsSymm → IsRound x.1 x.2 δ := by
  obtain ⟨E, h⟩ := H
  obtain ⟨r, hr, ha⟩ := h.axis
  let A (x : Mat 4 4 × V 4) := prependCol (r • x.2) (E * sliceIncl 3)
  let B (x : Mat 4 4 × V 4) := lorOrtho x.1 (A x)
  have hg := continuous_fst.tendsto (g,T)
  have ht := continuous_snd.tendsto (g,T)
  have hA : Tendsto A (𝓝 (g,T)) (𝓝 E) := by
    have ha' := tendstoComp ht ((continuous_prepend r (E * sliceIncl 3)).tendsto _)
    change Tendsto A _ (𝓝 (prependCol (r • T) _)) at ha'
    rwa [← ha, prependCol_mul_sliceIncl_self] at ha'
  have ht₀ : bil g (E.col 0) (E.col 0) < 0 := by
    rw [← pull_apply, h.ortho, eta_zero]
    exact neg_lt_zero.mpr one_pos
  have hB : Tendsto B (𝓝 (g,T)) (𝓝 E) := by
    have hB := hg.lorOrtho hA h.sliced.toLorentz h.det_pos.ne' ht₀
    rwa [lorOrtho_eq h.ortho] at hB
  filter_upwards [hg.eventually h.sliced.eventually_symm,
    (hg.matrix_elem 0 0).eventually (gt_mem_nhds h.vertical),
    (hg.bil ht ht).eventually (gt_mem_nhds h.target.1),
    ((tendsto_pi_nhds.mp ht) 0).eventually (lt_mem_nhds h.target.2),
    hA.matrix_det.eventually (lt_mem_nhds h.det_pos),
    hB.eventually (RoundFrame.eventually_angles (fun _ hv => h.spatial_ne hv) h.spatial),
    (hg.matrix_mul hB).eventually h.eventually_dual] with x hs hv he hp hd hsp hdu hx
  have hl := (hs hx).toLorentz
  have hu : bil x.1 ((A x).col 0) ((A x).col 0) < 0 := by
    rw [show (A x).col 0 = r • x.2 from rfl, bil_smul_smul]
    exact mul_neg_of_pos_of_neg (pow_pos hr _) he
  refine ⟨B x, hs hx, hv, ⟨he, hp⟩, pull_lorOrtho hl (ne_of_gt hd) hu, ?_,
    det_lorOrtho_pos hl hd hu, hsp, fun _ hw => ?_⟩
  · exact ⟨_, mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hu))) hr,
      (lorOrtho_col_zero ..).trans (smul_smul ..)⟩
  · rw [mulVec_mulVec]; exact hdu _ hw

/-! ## Comparing spatial and dual angles -/

public lemma RoundFrame.pull_cone (h : RoundFrame g T δ E) :
    (Cone.ofSlice g).pull E = Cone.minkowski 4 := by
  obtain ⟨r, hr, he⟩ := h.axis
  exact h.sliced.good.pull_minkowski h.ortho
    (he.symm ▸ h.sliced.good.time_smul hr h.target)

public lemma RoundFrame.exists_direction (h : RoundFrame g T δ E)
    {k : V 4} (hn : bil g k k = 0) (hk : 0 < k 0) :
    ∃ (c : ℝ) (v : V 3), 0 < c ∧ rad v = 1 ∧ k = c • (E *ᵥ tx 1 v) := by
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_det_ne.mpr h.det_pos.ne' k
  have hw : (Cone.minkowski 4).causal w := by
    rw [← h.pull_cone]
    exact Cone.causal_pull_of (h.sliced.causal_iff.mpr ⟨hn.le, hk.le⟩)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [mulVec_zero] at hk
    exact lt_irrefl _ hk
  have ht : 0 < w 0 := (sliced_eta 4).causal_pos hw hw0
  have hr : rad (sp w) = w 0 := by
    rw [← bil_pull, h.ortho, bil_eta, ← rad_sq, ← pow_two] at hn
    exact (sq_eq_sq₀ (rad_nonneg _) ht.le).mp (neg_add_eq_zero.mp hn).symm
  refine ⟨w 0, dir (sp w), ht, rad_dir (rad_pos_iff.mp (hr.symm ▸ ht)), ?_⟩
  rw [← mulVec_smul, ← tx_smul, mul_one]
  nth_rw 2 [← hr]
  rw [rad_smul_dir, tx_sp]

public theorem IsRound.spatial_dual (h : IsRound g T δ)
    {k : V 4} (hn : bil g k k = 0) (hk : 0 < k 0) :
    rad (dir (sp k) - dir (sp (g *ᵥ k))) < 2*δ := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨c, v, hc, hv, rfl⟩ := hE.exists_direction hn hk
  rw [sp_smul, mulVec_smul, sp_smul, dir_smul hc, dir_smul hc, two_mul,
      ← sub_sub_sub_cancel_right _ _ v]
  exact (rad_sub_le ..).trans_lt (add_lt_add (hE.spatial v hv) (hE.dual v hv))

end Round

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
