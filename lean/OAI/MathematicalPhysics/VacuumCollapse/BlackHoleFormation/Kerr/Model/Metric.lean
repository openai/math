module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs

/-!
# Properties of the stationary metric
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
noncomputable section

open SmoothBranching

open scoped Matrix Matrix.Norms.Elementwise ContDiff

lemma one_le_q (p z : V 4) : 1 ≤ q p z := le_add_of_nonneg_right (sq_nonneg _)

lemma q_pos (p z : V 4) : 0 < q p z := zero_lt_one.trans_le (one_le_q ..)

section
variable (z u : V 4)
@[simp] lemma μ_zero : μ 0 z = 0 := by simp [μ]
@[simp] lemma v_zero : v 0 z = 0 := by simp [v]
@[simp] lemma c_zero : c 0 z = 0 := by simp [c]
@[simp] lemma q_zero : q 0 z = 1 := by simp [q]
@[simp] lemma θ_zero : θ 0 z u = u 0 := by simp [θ]
@[simp] lemma δ_zero : δ 0 z u = fderiv ℝ ang z u := by simp [δ]
end

/-! ## Bilinear formula -/

section
variable (p z : V 4)

lemma θ_add (u w : V 4) : θ p z (u+w) = θ p z u + θ p z w := by
  simp only [θ, Pi.add_apply, map_add, dotProduct_add]
  ring

lemma θ_smul (r : ℝ) (u : V 4) : θ p z (r • u) = r * θ p z u := by
  simp [θ, dotProduct_smul, mul_sub]

lemma δ_add (u w : V 4) : δ p z (u+w) = δ p z u + δ p z w := by
  simp only [δ, map_add, θ_add, mul_add, add_smul]; abel

lemma δ_smul (r : ℝ) (u : V 4) : δ p z (r • u) = r • δ p z u := by
  simp only [δ, map_smul, θ_smul, smul_sub, smul_smul, mul_left_comm]

lemma gForm_comm (σ B : ℝ) (u w : V 4) :
    gForm p z σ B u w = gForm p z σ B w u := by
  unfold gForm
  rw [dotProduct_comm]
  ring

lemma symm_gShift (σ B : ℝ) : (gShift p z σ B).IsSymm :=
  Matrix.ext fun _ _ => gForm_comm ..

lemma symm_g : (g p z).IsSymm := symm_gShift ..

lemma expand {W : Type*} [AddCommGroup W] [Module ℝ W] (f : V 4 → W)
    (ha : ∀ u v, f (u + v) = f u + f v)
    (hs : ∀ (r : ℝ) u, f (r • u) = r • f u)
    (u : V 4) : f u = ∑ i, u i • f (Pi.single i 1) := by
  let F : V 4 →ₗ[ℝ] W := ⟨⟨f, ha⟩, hs⟩
  change F u = ∑ i, u i • F (Pi.single i 1)
  simp only [← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma expand_gForm (σ B : ℝ) (u w : V 4) :
    gForm p z σ B u w = ∑ i, w i * gForm p z σ B u (Pi.single i 1) := by
  refine expand (gForm p z σ B u) (fun a b => ?_) (fun r a => ?_) w
  · simp only [gForm, θ_add, δ_add, map_add, dotProduct_add]
    ring
  · simp only [gForm, θ_smul, δ_smul, map_smul, dotProduct_smul, smul_eq_mul]
    ring

lemma bil_gShift (σ B : ℝ) (u w : V 4) :
    bil (gShift p z σ B) u w = gForm p z σ B u w := by
  rw [gForm_comm, expand_gForm]
  simp only [bil, gShift, Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (u i * ·) ?_
  rw [gForm_comm, expand_gForm]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ (w j)

lemma bil_g (u w : V 4) :
    bil (g p z) u w = gForm p z (s p (x z)) (b p (x z)) u w := bil_gShift ..

lemma bil_g_zero (u w : V 4) :
    bil (g 0 z) u w =
      -P 0 (x z) * u 0 * w 0 +
      s 0 (x z) * (u 0 * fderiv ℝ x z w + w 0 * fderiv ℝ x z u) +
      b 0 (x z) * fderiv ℝ x z u * fderiv ℝ x z w +
      fderiv ℝ ang z u ⬝ᵥ fderiv ℝ ang z w := by
  simp [bil_g, gForm]

end

/-! ## Stationarity -/

section
variable {z w : V 4}

lemma fderiv_eq_of_sp_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V 4 → W} (hf : ∀ {z w : V 4}, sp z = sp w → f z = f w)
    (h : sp z = sp w) : fderiv ℝ f z = fderiv ℝ f w := by
  have hu : (fun u => f (u + (z-w))) = f := by
    funext u
    apply hf
    rw [sp_add, sp_sub, h, sub_self, add_zero]
  simpa only [hu, add_sub_cancel] using
    (fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := w) (z-w)).symm

lemma x_eq (h : sp z = sp w) : x z = x w := by rw [x, x, h]
lemma ang_eq (h : sp z = sp w) : ang z = ang w := by rw [ang, ang, h]

lemma gShift_eq_of_sp_eq (p : V 4) (h : sp z = sp w) :
    gShift p z = gShift p w := by
  funext σ B
  simp only [gShift, gForm, θ, δ, q, c, v, μ, x_eq h, ang_eq h,
    fderiv_eq_of_sp_eq x_eq h, fderiv_eq_of_sp_eq ang_eq h]

lemma g_eq_of_sp_eq (p : V 4) (h : sp z = sp w) :
    g p z = g p w := by rw [g, g, gShift_eq_of_sp_eq p h, x_eq h]

end

/-! ## Smoothness -/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {y : F}

lemma cd_dot {u w : F → V 3} (hu : ContDiffAt ℝ ∞ u y) (hw : ContDiffAt ℝ ∞ w y) :
    ContDiffAt ℝ ∞ (fun i => u i ⬝ᵥ w i) y := by
  unfold dotProduct
  exact ContDiffAt.sum fun j _ =>
    (contDiffAt_pi.mp hu j).mul (contDiffAt_pi.mp hw j)

lemma cd_cross {u w : F → V 3} (hu : ContDiffAt ℝ ∞ u y) (hw : ContDiffAt ℝ ∞ w y) :
    ContDiffAt ℝ ∞ (fun i => u i ⨯₃ w i) y := by
  let cr := (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (crossProduct (R := ℝ))).toContinuousLinearMap
  exact ((cr.contDiff.comp_contDiffAt y hu).clm_apply hw)

/-- Smooth families of parameters and points (no size hypothesis). -/
structure Family (p z : F → V 4) (y : F) : Prop where
  cp : ContDiffAt ℝ ∞ p y
  cz : ContDiffAt ℝ ∞ z y
  hz : x (z y) < 2

namespace Family
variable {p z : F → V 4} (H : Family p z y)
include H

lemma cx : ContDiffAt ℝ ∞ (fun i => x (z i)) y :=
  (contDiffAt_x H.hz).comp y H.cz

lemma cn : ContDiffAt ℝ ∞ (fun i => ang (z i)) y :=
  (contDiffAt_ang H.hz).comp y H.cz

lemma cdx : ContDiffAt ℝ ∞ (fun i => fderiv ℝ x (z i)) y :=
  ((contDiffAt_x (k := ∞) H.hz).fderiv_right (by simp)).comp y H.cz

lemma cdn : ContDiffAt ℝ ∞ (fun i => fderiv ℝ ang (z i)) y :=
  ((contDiffAt_ang (k := ∞) H.hz).fderiv_right (by simp)).comp y H.cz

lemma cmass : ContDiffAt ℝ ∞ (fun i => mass (p i)) y :=
  contDiff_mass.comp_contDiffAt y H.cp

lemma cspin : ContDiffAt ℝ ∞ (fun i => spin (p i)) y :=
  contDiff_spin.comp_contDiffAt y H.cp

lemma cD : ContDiffAt ℝ ∞ (fun i => D (p i) (x (z i))) y :=
  contDiff_D_joint.comp_contDiffAt y (H.cp.prodMk H.cx)

lemma cP : ContDiffAt ℝ ∞ (fun i => P (p i) (x (z i))) y :=
  contDiff_P_joint.comp_contDiffAt y (H.cp.prodMk H.cx)

lemma cμ : ContDiffAt ℝ ∞ (fun i => μ (p i) (z i)) y :=
  cd_dot H.cspin H.cn

lemma cv : ContDiffAt ℝ ∞ (fun i => v (p i) (z i)) y :=
  cd_cross H.cspin H.cn

lemma cc : ContDiffAt ℝ ∞ (fun i => c (p i) (z i)) y :=
  H.cx.mul H.cμ

lemma cq : ContDiffAt ℝ ∞ (fun i => q (p i) (z i)) y :=
  contDiffAt_const.add (H.cc.pow 2)

lemma cθ (u : V 4) : ContDiffAt ℝ ∞ (fun i => θ (p i) (z i) u) y :=
  contDiffAt_const.sub (cd_dot H.cv (H.cdn.clm_apply contDiffAt_const))

lemma cδ (u : V 4) : ContDiffAt ℝ ∞ (fun i => δ (p i) (z i) u) y :=
  (H.cdn.clm_apply contDiffAt_const).sub
    ((((H.cx.pow 2).div H.cq (q_pos ..).ne').mul (H.cθ u)).smul H.cv)

lemma cgShift {σ B : F → ℝ} (hs : ContDiffAt ℝ ∞ σ y) (hb : ContDiffAt ℝ ∞ B y) :
    ContDiffAt ℝ ∞ (fun i => gShift (p i) (z i) (σ i) (B i)) y := by
  have hf (u w : V 4) : ContDiffAt ℝ ∞
      (fun i => gForm (p i) (z i) (σ i) (B i) u w) y := by
    have hx (v : V 4) := H.cdx.clm_apply (contDiffAt_const (c := v))
    exact (((((H.cP.div H.cq (q_pos ..).ne').neg.mul (H.cθ u)).mul (H.cθ w)).add
      (hs.mul (((H.cθ u).mul (hx w)).add ((H.cθ w).mul (hx u))))).add
      (((hb.mul H.cq).mul (hx u)).mul (hx w))).add (H.cq.mul (cd_dot (H.cδ u) (H.cδ w)))
  exact contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ => hf _ _

omit H in
lemma via_joint {U W T : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {u : F → U} {w : F → W} (hu : ContDiffAt ℝ ∞ u y) (hw : ContDiffAt ℝ ∞ w y)
    {f : U → W → T} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (u y, w y)) :
    ContDiffAt ℝ ∞ (fun i => f (u i) (w i)) y :=
  hf.comp (g := Function.uncurry f) y (hu.prodMk hw)

lemma cs : ContDiffAt ℝ ∞ (fun i => s (p i) (x (z i))) y :=
  via_joint H.cp H.cx contDiff_s_joint.contDiffAt

lemma cb (hp : ‖p y‖ < 1/100) : ContDiffAt ℝ ∞ (fun i => b (p i) (x (z i))) y :=
  via_joint H.cp H.cx (contDiffAt_b_joint hp _)

lemma cg (hp : ‖p y‖ < 1/100) : ContDiffAt ℝ ∞ (fun i => g (p i) (z i)) y :=
  H.cgShift H.cs (H.cb hp)

end Family

end

lemma contDiffAt_g_joint {p z : V 4} (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    ContDiffAt ℝ ∞ (Function.uncurry g) (p,z) :=
  (show Family Prod.fst Prod.snd (p,z) from
    ⟨contDiffAt_fst, contDiffAt_snd, band_lt hz⟩).cg hp

lemma contDiffAt_g {p z : V 4} (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    ContDiffAt ℝ ∞ (g p) z :=
  (show Family (fun _ => p) id z from
    ⟨contDiffAt_const, contDiffAt_id, band_lt hz⟩).cg hp

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
