module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Double null geometry

`dn_iff_shape` proves equivalence of the global gauge with the metric
form in local coordinates. We also provide time orientation and generator lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Matrix

variable {m : Mat 4 4} {x : V 4}

namespace DN

variable (h : DN m x)
include h

theorem lapse_pos : 0 < lapse m x := div_pos (Real.exp_pos _) h.pos

theorem dt_ne_zero : dt x ≠ 0 := fun e =>
  h.pos.ne' (by rw [e, bil_zero_left])

theorem dy_ne_zero : dy x ≠ 0 := fun e =>
  h.pos.ne' (by rw [e, bil_zero_right])

theorem neg : bil m⁻¹ (dt x - dy x) (dt x - dy x) < 0 := by
  rw [bil_sub_left, bil_sub_right, bil_sub_right, h.null_t, h.null_y,
    h.toLorentz.inv.bil_comm (dy x)]
  exact sub_neg.mpr (lt_trans (sub_neg.mpr h.pos) (sub_pos.mpr h.pos))

theorem good : (cone m x).Good := h.toLorentz.good_ofTemporal h.neg

theorem temporal : (cone m x).temporal (dt x - dy x) :=
  Cone.ofTemporal_self h.toLorentz h.neg

theorem causal_iff {v : V 4} :
    (cone m x).causal v ↔ bil m v v ≤ 0 ∧ 0 ≤ (dt x - dy x) ⬝ᵥ v :=
  Cone.ofTemporal_causal h.toLorentz h.neg

theorem mono_dt : (cone m x).mono (dt x) := by
  apply h.good.mono_iff.mpr
  apply h.causal_iff.mpr
  constructor
  · change bil m (-(m⁻¹ *ᵥ _)) (-(m⁻¹ *ᵥ _)) ≤ _
    rw [bil_neg_neg, h.toLorentz.bil_raise]
    exact h.null_t.le
  · rw [dotProduct_neg]
    change 0 ≤ -bil m⁻¹ (dt x - dy x) (dt x)
    rw [bil_sub_left, h.null_t, h.toLorentz.inv.bil_comm, zero_sub, neg_neg]
    exact h.pos.le

theorem mono_neg_dy : (cone m x).mono (-dy x) := by
  apply h.good.mono_neg_iff.mpr
  apply h.causal_iff.mpr
  constructor
  · change bil m (m⁻¹ *ᵥ _) (m⁻¹ *ᵥ _) ≤ _
    rw [h.toLorentz.bil_raise]
    exact h.null_y.le
  · change 0 ≤ bil m⁻¹ (dt x - dy x) (dy x)
    rw [bil_sub_left, h.null_y, sub_zero]
    exact h.pos.le

theorem temporal_neg_Y (hp : 0 < x 0) :
    (cone m x).temporal (-Pi.single 0 1) := by
  intro v hv hv0
  have ht := h.mono_dt v hv
  have hy := h.mono_neg_dy v hv
  have he := h.temporal v hv hv0
  rw [sub_dotProduct] at he
  rw [neg_dotProduct] at hy
  rw [neg_dotProduct, single_one_dotProduct, neg_pos]
  by_contra! hn
  have hy' : 0 ≤ dy x ⬝ᵥ v := by
    rw [dy_dot h.sp_ne]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg hn (mul_nonneg hp.le ht))
  have ht' := hy'.trans_lt (sub_pos.mp he)
  rw [dy_dot h.sp_ne, neg_nonneg] at hy
  exact hy.not_gt (mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos hn (mul_pos hp ht')))

theorem dt_N : dt x ⬝ᵥ N m x = 1 := by
  rw [N, dotProduct_smul]
  exact inv_mul_cancel₀ h.pos.ne'

theorem dy_N : dy x ⬝ᵥ N m x = 0 := by
  rw [N, dotProduct_smul]
  change _ * bil m⁻¹ (dy x) (dy x) = _
  rw [h.null_y, mul_zero]

theorem N_zero : N m x 0 = -x 0 := by
  have e := h.dy_N
  rwa [dy_dot h.sp_ne, h.dt_N, mul_one,
    mul_eq_zero_iff_left (Real.exp_ne_zero _), ← eq_neg_iff_add_eq_zero] at e

theorem causal_N : (cone m x).causal (N m x) :=
  (h.good.mono_neg_iff.mp h.mono_neg_dy).smul (inv_nonneg.mpr h.pos.le)

theorem causal_neg_Y : (cone m x).causal (-Pi.single 0 1) := by
  apply h.causal_iff.mpr
  constructor
  · rw [bil_neg_neg, bil_single]
    exact h.null_Y.le
  · rw [dotProduct_neg, dotProduct_single_one, Pi.sub_apply, dt_zero h.sp_ne,
      dy_zero h.sp_ne, zero_sub, neg_neg]
    exact (Real.exp_pos _).le

theorem bil_N (v : V 4) :
    bil m (N m x) v = lapse m x * (v 0 + x 0 * (dt x ⬝ᵥ v)) := by
  rw [N, bil_smul_left, h.toLorentz.bil_raise_left, dy_dot h.sp_ne, lapse,
    ← mul_assoc, div_eq_inv_mul]

theorem single_eq : Pi.single 0 1 = lapse m x • (m⁻¹ *ᵥ dt x) := by
  obtain ⟨r, hr⟩ := h.toLorentz.collinear
    (v := m⁻¹ *ᵥ dt x) (w := Pi.single 0 1)
    (by rw [h.toLorentz.bil_raise]; exact h.null_t.le)
    (h.good.raise_ne_zero h.dt_ne_zero)
    (by rw [bil_single]; exact h.null_Y.le)
    (by rw [h.toLorentz.bil_raise_left, dotProduct_single_one, dt_zero h.sp_ne])
  have e : dy x ⬝ᵥ Pi.single 0 1 = _ := (dotProduct_single_one ..).trans (dy_zero h.sp_ne)
  rw [hr, dotProduct_smul] at e
  change r * bil m⁻¹ (dy x) (dt x) = _ at e
  rw [h.toLorentz.inv.bil_comm] at e
  have : r = lapse m x := (eq_div_iff h.pos.ne').mpr e
  rwa [this] at hr

theorem bil_Y (v : V 4) : bil m (Pi.single 0 1) v = lapse m x * (dt x ⬝ᵥ v) := by
  rw [h.single_eq, bil_smul_left, h.toLorentz.bil_raise_left]

end DN

/-- To construct a DN shape it suffices to display covariant pairings. -/
theorem dn_of_pair (hx : sp x ≠ 0) (hl : Lorentz m)
    {F : ℝ} {n : V 4} (hp : 0 < F) (ht : dt x ⬝ᵥ n = 1) (h0 : n 0 = -x 0)
    (he : ∀ v, bil m (Pi.single 0 1) v = F * (dt x ⬝ᵥ v))
    (hn : ∀ v, bil m n v = F * (v 0 + x 0 * (dt x ⬝ᵥ v))) :
    DN m x := by
  have a : m⁻¹ *ᵥ dt x = F⁻¹ • Pi.single 0 1 := by
    refine ext_bil_left hl.det_ne fun v => ?_
    rw [hl.bil_raise_left, bil_smul_left, he, inv_mul_cancel_left₀ hp.ne']
  have b : m⁻¹ *ᵥ dy x = (Real.exp (t x) / F) • n := by
    refine ext_bil_left hl.det_ne fun v => ?_
    rw [hl.bil_raise_left, dy_dot hx, bil_smul_left, hn,
      ← mul_assoc, div_mul_cancel₀ _ hp.ne']
  refine ⟨hl, hx, ?_, ?_, ?_, ?_⟩
  · rw [bil, a, dotProduct_smul, dotProduct_single_one, dt_zero hx, smul_zero]
  · rw [bil, b, dotProduct_smul, dy_dot hx, h0, ht, mul_one, neg_add_cancel, mul_zero, smul_zero]
  · rw [bil, b, dotProduct_smul, ht, smul_eq_mul, mul_one]
    exact div_pos (Real.exp_pos _) hp
  · rw [← bil_single m, he, dotProduct_single_one, dt_zero hx, mul_zero]

/-- Normalized null vector in local coordinates. -/
def nvec (Y : ℝ) (b : V 2) : V 4 := tx (-Y) (tx 1 b)

theorem nvec_zero (Y : ℝ) (b : V 2) : nvec Y b 0 = -Y := rfl
theorem nvec_one (Y : ℝ) (b : V 2) : nvec Y b 1 = 1 := rfl

section

variable (Y F : ℝ) (s : Mat 2 2) (b : V 2) (v : V 4)

theorem form_Y : form Y F s b (Pi.single 0 1) v = F * v 1 := by
  simp [form, sp_single_zero, bil_zero_left]

theorem form_nvec : form Y F s b (nvec Y b) v = F * (v 0 + Y * v 1) := by
  rw [form, nvec_zero, nvec_one, nvec, sp_tx, sp_tx]
  simp [bil_zero_left]

theorem tx_one (a : ℝ) (v : V 3) : tx a v 1 = v 0 := rfl

theorem form_screen (u w : V 2) :
    form Y F s b (tx 0 (tx 0 u)) (tx 0 (tx 0 w)) = bil s u w := by
  simp [form, tx_one]

private theorem form_entry (hs : s.IsSymm) (i : Fin 2) :
    form Y F s b (Pi.single 1 1) (Pi.single i.succ.succ 1) = - (s *ᵥ b) i := by
  have h : Pi.single 1 1 = (tx 0 (tx 1 0) : V 4) := by
    rw [tx_single_zero, tx_single_succ]; rfl
  rw [← tx_single_succ, ← tx_single_succ, h]
  simp only [form, tx_one, tx_zero, sp_tx, zero_smul, one_smul]
  simp [mulVec_neg, bil_single_right, hs.eq]

end

variable {Y F : ℝ} {s : Mat 2 2} {b : V 2}

private theorem bil_tx (m : Mat 4 4) (u w : V 2) :
    bil m (tx 0 (tx 0 u)) (tx 0 (tx 0 w)) = bil (σ m) u w := by
  simp [bil, dotProduct, mulVec, Fin.sum_univ_succ, σ]

theorem shape_of_form (hp : 0 < F) (hs : s.PosDef)
    (h : ∀ v w, bil m v w = form Y F s b v w) :
    Shape m Y ∧ f m = F ∧ σ m = s ∧ bsh m = b := by
  have hf : f m = F := by
    rw [f, ← bil_single m, h, form_Y, Pi.single_eq_same, mul_one]
  have hσ : σ m = s := by
    refine bil_ext fun v w => ?_
    rw [← bil_tx, h, form_screen]
  have he : sp (sp (m 1)) = -(s *ᵥ b) := by
    funext i
    change m 1 i.succ.succ = -_
    rw [← bil_single m, h, form_entry _ _ _ _ hs.isSymm]
  have hb : bsh m = b := by
    rw [bsh, hσ, he, mulVec_neg, inv_mulVec_mulVec₀ hs.det_ne, neg_neg]
  subst F s b
  exact ⟨⟨hp, hs, h⟩, rfl, rfl, rfl⟩

namespace Shape

variable (h : Shape m Y)
include h

theorem isSymm : m.IsSymm := by
  refine isSymm_iff_bil.mpr fun v w => ?_
  rw [h.bil_eq, h.bil_eq, form, form, bil_comm h.posDef.isSymm]
  ring

theorem bil_Y (v : V 4) : bil m (Pi.single 0 1) v = f m * v 1 := by
  rw [h.bil_eq, form_Y]

theorem bil_nvec (v : V 4) :
    bil m (nvec Y (bsh m)) v = f m * (v 0 + Y * v 1) := by rw [h.bil_eq, form_nvec]

theorem lorentz : Lorentz m := by
  refine Lorentz.of_perp_pos (v := nvec Y (bsh m) - Pi.single 0 1) h.isSymm ?_ ?_
  · rw [bil_sub_left, h.bil_nvec, h.bil_Y, Pi.sub_apply, Pi.sub_apply,
        nvec_zero, nvec_one]
    simpa using (show f m * ((-Y - 1) + Y) - f m < 0 by linarith [h.f_pos])
  · intro w he hw
    rw [bil_sub_left, h.bil_nvec, h.bil_Y, sub_eq_zero] at he
    rw [h.bil_eq, form, mul_left_cancel₀ h.f_pos.ne' he]
    by_cases hn : w 1 = 0
    · have h0 : w 0 = 0 := by simpa [hn] using mul_left_cancel₀ h.f_pos.ne' he
      have ha : sp (sp w) ≠ 0 := by
        intro e
        apply hw
        rw [← tx_sp w, ← tx_sp (sp w)]
        change tx (w 0) (tx (w 1) (sp (sp w))) = _
        rw [h0, hn, e, tx_zero_zero, tx_zero_zero]
      simpa [hn] using h.posDef.bil_pos ha
    · exact add_pos_of_pos_of_nonneg (mul_pos h.f_pos
        (add_pos (mul_self_pos.mpr hn) (mul_self_pos.mpr hn))) (h.posDef.bil_nonneg _)

end Shape

private theorem decomp (Y : ℝ) (b : V 2) (v : V 4) :
    v - v 1 • nvec Y b - (v 0 + Y * v 1) • Pi.single 0 1 =
      tx 0 (tx 0 (sp (sp v) - v 1 • b)) := by
  rw [← tx_sp v, ← tx_sp (sp v)]
  rw [← tx_single_zero, nvec, ← tx_smul, ← tx_smul, ← tx_smul,
    ← tx_sub, ← tx_sub, ← tx_sub]
  simp only [smul_zero, sub_zero, tx_zero, tx_one, sp_tx]
  change tx (v 0 - v 1 * -Y - (v 0 + Y * v 1) * 1)
    (tx (v 1 - v 1 * 1) _) = _
  rw [mul_one, mul_one, sub_self]
  rw [show v 0 - v 1 * -Y - (v 0 + Y * v 1) = 0 by ring]

theorem shape_of_pair (hl : Lorentz m) (hp : 0 < F)
    (he : ∀ v, bil m (Pi.single 0 1) v = F * v 1)
    (hn : ∀ v, bil m (nvec Y b) v = F * (v 0 + Y * v 1)) :
    Shape m Y ∧ f m = F ∧ bsh m = b := by
  have perp (u : V 2) (w : V 4) :
      bil m (w - w 1 • nvec Y b - (w 0 + Y * w 1) • Pi.single 0 1)
        (tx 0 (tx 0 u)) = bil m w (tx 0 (tx 0 u)) := by
    simp [bil_sub_left, bil_smul_left, hn, he, tx_one]
  have hs : (σ m).PosDef := by
    refine posDef_iff_bil.mpr ⟨isSymm_iff_bil.mpr fun u v => ?_, ?_⟩
    · rw [← bil_tx, ← bil_tx, hl.bil_comm]
    · intro u hu
      rw [← bil_tx]
      refine hl.perp_pos (v := nvec Y b - Pi.single 0 1) ?_ ?_ ?_
      · rw [bil_sub_left, hn, he, Pi.sub_apply, Pi.sub_apply, nvec_zero, nvec_one]
        simpa using (show F * ((-Y - 1) + Y) - F < 0 by linarith)
      · simp [bil_sub_left, hn, he, tx_one]
      · intro e
        exact hu (by simpa using congrArg (fun w : V 4 => sp (sp w)) e)
  have eq (v w : V 4) : bil m v w = form Y F (σ m) b v w := by
    rw [form, ← bil_tx, ← decomp Y b v, perp, hl.bil_comm v (tx _ _),
      ← decomp Y b w, bil_sub_left, bil_sub_left, bil_smul_left,
      bil_smul_left, he, hn, hl.bil_comm v w]
    ring
  obtain ⟨hs', hf, -, hb⟩ := shape_of_form hp hs eq
  exact ⟨hs', hf, hb⟩

section
variable (b : Bool) (z : V 4)

theorem differentiableAt_stereo : DifferentiableAt ℝ (stereo b) z :=
  (contDiff_stereo b).differentiable one_ne_zero _

theorem det_stereo_ne : (jacmat (stereo b) z).det ≠ 0 := by
  have h := jacmat_comp
    ((contDiffAt_toStereo (stereo_mem b z)).differentiableAt one_ne_zero)
    (differentiableAt_stereo b z)
  rw [show toStereo b ∘ stereo b = id by ext; simp, jacmat_id] at h
  have hd := congrArg Matrix.det h
  intro e
  rw [Matrix.det_one, Matrix.det_mul, e, mul_zero] at hd
  exact one_ne_zero hd

theorem zero_jac_stereo (v : V 4) : (jacmat (stereo b) z *ᵥ v) 0 = v 0 := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) 0 (stereo b z)).comp z
    (differentiableAt_stereo b z).hasFDerivAt)
  change HasFDerivAt (fun x : V 4 => x 0) _ z at h
  rw [jacmat_mulVec]
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_apply 0 z)) v

theorem dt_jac_stereo (v : V 4) :
    dt (stereo b z) ⬝ᵥ (jacmat (stereo b) z *ᵥ v) = v 1 := by
  have h := ((differentiableAt_t (sp_stereo_ne_zero b z)).hasFDerivAt.comp z
    (differentiableAt_stereo b z).hasFDerivAt)
  rw [show t ∘ stereo b = fun x => x 1 by funext; simp] at h
  rw [← fderiv_t, jacmat_mulVec]
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_apply 1 z)) v

theorem jac_stereo_single :
    jacmat (stereo b) z *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  obtain ⟨s, w, rfl⟩ : ∃ s w, z = tx s w := ⟨_, _, (tx_sp z).symm⟩
  rw [jacmat_mulVec]
  change pd 0 (stereo b) (tx s w) = _
  have h := hasDerivAt_tx_left (differentiableAt_stereo b (tx s w))
  simp only [stereo, tx_zero, tx_one, sp_tx] at h
  exact h.unique (hasDerivAt_tx_left' ..)

variable {b z}

/-- Pull to local coordinates. -/
theorem DN.pull_shape (h : DN m (stereo b z)) :
    let J := jacmat (stereo b) z
    Shape (pull m J) (z 0) ∧
    lapse m (stereo b z) = f (pull m J) ∧
    N m (stereo b z) = J *ᵥ nvec (z 0) (bsh (pull m J)) := by
  intro J
  obtain ⟨n, hn⟩ := (mulVec_surjective_iff_det_ne.mpr (det_stereo_ne b z))
    (N m (stereo b z))
  let β := sp (sp n)
  have en : nvec (z 0) β = n := by
    have hn₀ : n 0 = -z 0 := by rw [← zero_jac_stereo b z n, hn, h.N_zero, stereo_zero]
    have hn₁ : sp n 0 = 1 := by
      change n 1 = _
      rw [← dt_jac_stereo b z n, hn, h.dt_N]
    unfold β nvec
    rw [← hn₀, ← hn₁, tx_sp, tx_sp]
  have he (v : V 4) :
      bil (pull m J) (Pi.single 0 1) v = lapse m (stereo b z) * v 1 := by
    rw [bil_pull]
    unfold J
    rw [jac_stereo_single, h.bil_Y, dt_jac_stereo]
  have hn' (v : V 4) : bil (pull m J) (nvec (z 0) β) v =
      lapse m (stereo b z) * (v 0 + z 0 * v 1) := by
    unfold J
    rw [bil_pull, en, hn, h.bil_N, dt_jac_stereo, stereo_zero, zero_jac_stereo]
  obtain ⟨hs, hf, hb⟩ := shape_of_pair (h.toLorentz.pull (det_stereo_ne b z)) h.lapse_pos he hn'
  refine ⟨hs, hf.symm, ?_⟩
  unfold J
  rw [hb, en, hn]

theorem dn_iff_pull_shape :
    DN m (stereo b z) ↔ Shape (pull m (jacmat (stereo b) z)) (z 0) := by
  refine ⟨fun h => h.pull_shape.1, fun h => ?_⟩
  have hj := mulVec_surjective_iff_det_ne.mpr (det_stereo_ne b z)
  have hl := (lorentz_pull_iff.mp h.lorentz).1
  refine dn_of_pair (sp_stereo_ne_zero b z) hl h.f_pos
    (n := jacmat (stereo b) z *ᵥ nvec (z 0) (bsh (pull m (jacmat (stereo b) z)))) ?_ ?_ ?_ ?_
  · rw [dt_jac_stereo, nvec_one]
  · rw [zero_jac_stereo, nvec_zero, stereo_zero]
  · intro v
    obtain ⟨w, rfl⟩ := hj v
    rw [dt_jac_stereo, ← jac_stereo_single b z, ← bil_pull, h.bil_Y]
  · intro v
    obtain ⟨w, rfl⟩ := hj v
    rw [dt_jac_stereo, stereo_zero, zero_jac_stereo, ← bil_pull, h.bil_nvec]

variable {h : V 4 → Mat 4 4}

theorem dn_iff_shape :
    DN (h (stereo b z)) (stereo b z) ↔ Shape (localMetric b h z) (z 0) :=
  dn_iff_pull_shape

theorem DN.lapse_stereo (hh : DN (h (stereo b z)) (stereo b z)) :
    lapse (h (stereo b z)) (stereo b z) = f (localMetric b h z) :=
  hh.pull_shape.2.1

theorem DN.N_stereo (hh : DN (h (stereo b z)) (stereo b z)) :
    N (h (stereo b z)) (stereo b z) =
    jacmat (stereo b) z *ᵥ nvec (z 0) (bsh (localMetric b h z)) :=
  hh.pull_shape.2.2

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
