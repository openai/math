module
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.SitesBasic
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic

/-!
# Site invariant forms, energy and dynamics

The canonical (symplectic) form of site coordinates arises simply from the pairing
between gaps and momenta of non-base sites. This pairing has an equivalent centered
expression involving all sites, and is natural for splitting/joining and free motion.
Angular momentum is the analogous pairing via wedge product.

Here we prove these formulas, energy identities, and derive Hamilton's equations.
Rotation and scaling properties.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity
open ContinuousLinearMap
open scoped FastNormed RealInnerProductSpace

variable {κ : Type} [Fintype κ] {d e : ℕ}

namespace SiteRow

lemma omega_apply (x y : SiteRow κ) :
    omega κ x y = ⟪x.1, y.2⟫ - ⟪y.1, x.2⟫ :=
  Symp.canon_apply _ _ _

lemma isSymp_omega : Symp.IsSymp (omega κ) :=
  Symp.isSymp_canon _

lemma omega_scale (a b : ℝ) (x y : SiteRow κ) :
    omega κ (scale a b x) (scale a b y) = a * b * omega κ x y := by
  simp only [omega_apply, scale_apply, real_inner_smul_left]
  simp only [real_inner_smul_right]
  rw [mul_assoc a b, mul_sub b, mul_sub a]

lemma omega_rev (x y : SiteRow κ) :
    omega κ (rev x) (rev y) = -omega κ x y := by
  rw [rev, omega_scale, one_mul, neg_one_mul]

end SiteRow

namespace Y

/-! ### Pairings -/

section

/-- Bilinear map, abbreviation controlling instance search. -/
abbrev Biform (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  E →L[ℝ] E →L[ℝ] F

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (B : Biform (V d) F)

/-- Pairing of gaps and momenta via `B`. -/
def form : Biform (Y κ d) F :=
  ∑ i, B.bilinearComp (gap (some i)) (mom (some i))

lemma form_apply (x y : Y κ d) :
    form B x y = ∑ i, B (gap (some i) x) (mom (some i) y) := by
  simp only [form, sum_apply]
  rfl

lemma form_sum (x y : Y κ d) :
    form B x y = ∑ i, B (gap i x) (mom i y) := by
  rw [form_apply, Fintype.sum_option, gap_none, map_zero, zero_apply, zero_add]

lemma form_scale (a b c d' : ℝ) (x y : Y κ d) :
    form B (scale a b x) (scale c d' y) = (a * d') • form B x y := by
  simp only [form_apply, gap_scale, mom_scale, map_smul, smul_apply, Finset.smul_sum]
  simp only [smul_smul, mul_comm d' a]

variable {m : Mass (Option κ)} (hm : m.Pos)
include hm

lemma form_eq (x y : Y κ d) :
    form B x y = m.form B (pos m x) (vel m y) := by
  rw [form_sum]
  simp only [← pos_sub_none m, map_sub, sub_apply, Finset.sum_sub_distrib]
  rw [← map_sum, sum_mom, map_zero, sub_zero, m.form_apply]
  simp only [← smul_vel hm, map_smul]

lemma form_free (s t : ℝ) (x y : Y κ d) :
    form B (free m s x) (free m t y) =
    form B x y + s • m.form B (vel m x) (vel m y) := by
  rw [form_eq _ hm, form_eq _ hm, pos_free hm, vel_free, map_add, map_smul, add_apply,
    smul_apply]

end

/-- The scalar pairing of gaps and momenta. -/
@[expose] def pairing (κ : Type) [Fintype κ] (d : ℕ) : Symp.Bil (Y κ d) :=
  form (innerSL ℝ)

lemma pairing_apply (x y : Y κ d) :
    pairing κ d x y = ∑ i, ⟪gap (some i) x, mom (some i) y⟫ :=
  form_apply (innerSL ℝ) x y

lemma pairing_rows (x y : Y κ d) :
    pairing κ d x y = ∑ a, ⟪(x a).1, (y a).2⟫ := by
  simp only [pairing_apply, PiLp.inner_apply, gap_some_apply, mom_some_apply]
  exact Finset.sum_comm

lemma omega_apply (x y : Y κ d) :
    omega κ d x y = ∑ a, SiteRow.omega κ (x a) (y a) :=
  Symp.piForm_apply _ x y

lemma isSymp_omega : Symp.IsSymp (omega κ d) :=
  Symp.isSymp_piForm fun _ => SiteRow.isSymp_omega

lemma omega_pairing (x y : Y κ d) :
    omega κ d x y = pairing κ d x y - pairing κ d y x := by
  simp only [omega_apply, SiteRow.omega_apply, Finset.sum_sub_distrib, pairing_rows]

lemma omega_scale (a b : ℝ) (x y : Y κ d) :
    omega κ d (scale a b x) (scale a b y) = a*b * omega κ d x y := by
  simp only [omega_apply, scale_row, SiteRow.omega_scale, Finset.mul_sum]

lemma omega_rev (x y : Y κ d) :
    omega κ d (rev x) (rev y) = -omega κ d x y := by
  rw [rev, omega_scale, one_mul, neg_one_mul]

lemma pairing_act {R : V d →L[ℝ] V e} (hR : ∀ x, ‖R x‖ = ‖x‖) (x y : Y κ d) :
    pairing κ e (act R x) (act R y) = pairing κ d x y := by
  have hi : ∀ x y, ⟪R x, R y⟫ = ⟪x, y⟫ :=
    LinearIsometry.inner_map_map ⟨R.toLinearMap, hR⟩
  simp only [pairing_apply, gap_act, mom_act, hi]

lemma omega_act {R : V d →L[ℝ] V e} (hR : ∀ x, ‖R x‖ = ‖x‖) (x y : Y κ d) :
    omega κ e (act R x) (act R y) = omega κ d x y := by
  simp only [omega_pairing, pairing_act hR]

section

variable {m : Mass (Option κ)} (hm : m.Pos)
include hm

lemma pairing_eq (x y : Y κ d) :
    pairing κ d x y = m.pairing (pos m x) (vel m y) :=
  form_eq _ hm x y

lemma omega_eq (x y : Y κ d) :
    omega κ d x y = m.pairing (pos m x) (vel m y) - m.pairing (pos m y) (vel m x) := by
  rw [omega_pairing, pairing_eq hm, pairing_eq hm]

lemma preserves_phase :
    Symp.Preserves (omega κ d) (Symp.ofPairing m.pairing) (phase m) :=
  fun x y => (Symp.ofPairing_apply ..).trans (omega_eq hm x y).symm

lemma pairing_free (s t : ℝ) (x y : Y κ d) :
    pairing κ d (free m s x) (free m t y) =
    pairing κ d x y + s * m.pairing (vel m x) (vel m y) :=
  form_free (innerSL ℝ) hm s t x y

lemma omega_free_cross (s t : ℝ) (x y : Y κ d) :
    omega κ d (free m s x) (free m t y) =
    omega κ d x y + (s-t) * m.pairing (vel m x) (vel m y) := by
  rw [omega_pairing, pairing_free hm, pairing_free hm, omega_pairing, add_sub_add_comm,
    m.pairing_comm (vel m y), sub_mul]

lemma omega_free (t : ℝ) (x y : Y κ d) :
    omega κ d (free m t x) (free m t y) = omega κ d x y := by
  rw [omega_free_cross hm, sub_self, zero_mul, add_zero]

lemma omega_drift (x y : Y κ d) :
    omega κ d (drift m x) y = m.pairing (vel m x) (vel m y) := by
  rw [omega_eq hm, pos_drift hm, vel_drift, map_zero, sub_zero]

end

/-! ### Angular momentum -/

lemma angular_eq (y : Y κ d) : angular y = form wedge y y :=
  (form_apply wedge y y).symm

lemma angular_scale (a b : ℝ) (y : Y κ d) :
    angular (scale a b y) = (a * b) • angular y := by
  rw [angular_eq, form_scale, angular_eq]

lemma angular_rev (y : Y κ d) : angular (rev y) = -angular y := by
  rw [rev, angular_scale, one_mul, neg_one_smul]

lemma angular_act (R : V d →L[ℝ] V d) (y : Y κ d) :
    angular (act R y) = wedgeMap R (angular y) := by
  simp only [angular, gap_act, mom_act, map_sum, wedgeMap_wedge]

lemma angular_apply (y : Y κ d) (k) :
    angular y k = SiteRow.omega κ (y (bivPair k).1) (y (bivPair k).2) := by
  have hp : angular y k =
      ∑ i, wedge (gap (some i) y) (mom (some i) y) k :=
    map_sum (EuclideanSpace.proj k) _ _
  rw [hp]
  simp only [wedge_apply, gap_some_apply, mom_some_apply, Finset.sum_sub_distrib,
    SiteRow.omega_apply, PiLp.inner_apply, Real.inner_apply]

private lemma fderiv_diag {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : Biform E F) (x y : E) :
    fderiv ℝ (fun z => B z z) x y = B x y + B y x :=
  DFunLike.congr_fun (B.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv y

lemma contDiff_angular {n : WithTop ℕ∞} : ContDiff ℝ n (angular (κ := κ) (d := d)) := by
  rw [funext angular_eq]
  exact (form (κ := κ) (d := d) wedge).contDiff.clm_apply contDiff_id

lemma fderiv_angular (x y : Y κ d) :
    fderiv ℝ angular x y = form wedge x y + form wedge y x := by
  rw [funext angular_eq]
  exact fderiv_diag (form wedge) x y

lemma omega_act_spin (α : Biv d) (x y : Y κ d) :
    omega κ d (act (spin α) x) y = ⟪α, fderiv ℝ angular x y⟫ := by
  have h : ∀ p q, ⟪p, spin α q⟫ = -⟪spin α p, q⟫ :=
    fun _ _ => by rw [spin_skew, neg_neg]
  simp only [omega_pairing, pairing_apply, gap_act, mom_act, h, inner_spin_left,
    fderiv_angular, form_apply, inner_add_right, inner_sum, Finset.sum_neg_distrib, sub_neg_eq_add]

lemma J_phase {m : Mass (Option κ)} (hm : m.Pos) (y : Y κ d) :
    m.J (phase m y) = angular y :=
  (form_eq wedge hm y y).symm.trans (angular_eq y).symm

lemma angular_free {m : Mass (Option κ)} (hm : m.Pos) (t : ℝ) (y : Y κ d) :
    angular (free m t y) = angular y := by
  rw [angular_eq, form_free _ hm, m.form_wedge_self, smul_zero, add_zero, angular_eq]

/-! ### Energy -/

omit [Fintype κ] in
lemma act_mem_dom {R : V d →L[ℝ] V e} (hR : Function.Injective R) {y : Y κ d} :
    act R y ∈ dom κ e ↔ y ∈ dom κ d := by
  rw [mem_dom_iff, mem_dom_iff]
  simp only [gap_act]
  exact hR.of_comp_iff _

lemma scale_mem_dom {a b : ℝ} (ha : a ≠ 0) {y : Y κ d} :
    scale a b y ∈ dom κ d ↔ y ∈ dom κ d := by
  rw [mem_dom_iff, mem_dom_iff]
  simp only [gap_scale]
  exact (smul_right_injective _ ha).of_comp_iff _

lemma rev_mem_dom {y : Y κ d} :
    rev y ∈ dom κ d ↔ y ∈ dom κ d :=
  scale_mem_dom one_ne_zero

section

variable (m : Mass (Option κ))

lemma pos_mem {y : Y κ d} :
    pos m y ∈ regularConfig ↔ y ∈ dom κ d := by
  have h : ∀ i j, pos m y i = pos m y j ↔ gap i y = gap j y := fun i j => by
    rw [← sub_eq_zero, pos_sub, sub_eq_zero]
  exact ⟨fun hy _ _ he => hy ((h ..).mpr he), fun hy _ _ he => hy ((h ..).mp he)⟩

lemma potential_eq (y : Y κ d) : potential m y = m.U (pos m y) :=
  (m.U_central _).symm

lemma H_phase (y : Y κ d) :
    m.H (phase m y) = H m 1 y := by
  rw [H, one_mul, potential_eq]
  rfl

lemma H_zero (y : Y κ d) : H m 0 y = kinetic m y := by
  rw [H, zero_mul, sub_zero]

lemma kinetic_free (t : ℝ) (y : Y κ d) : kinetic m (free m t y) = kinetic m y := by
  rw [kinetic, vel_free, kinetic]

lemma kinetic_scale (a b : ℝ) (y : Y κ d) :
    kinetic m (scale a b y) = b^2 * kinetic m y := by
  rw [kinetic, vel_scale, m.K_smul, kinetic]

lemma kinetic_smul (a : ℝ) (y : Y κ d) :
    kinetic m (a • y) = a^2 * kinetic m y :=
  kinetic_scale m a a y

lemma potential_scale (a b : ℝ) (y : Y κ d) :
    potential m (scale a b y) = |a|⁻¹ * potential m y := by
  rw [potential_eq, pos_scale, m.U_smul, potential_eq]

lemma H_scale {a : ℝ} (ha : 0 < a) (b ε : ℝ) (y : Y κ d) :
    H m (a * b^2 * ε) (scale a b y) = b^2 * H m ε y := by
  rw [H, kinetic_scale, potential_scale, abs_of_pos ha, H, mul_sub, mul_assoc a,
    mul_assoc a, mul_left_comm a, mul_inv_cancel_left₀ ha.ne', mul_assoc (b^2)]

lemma kinetic_rev (y : Y κ d) : kinetic m (rev y) = kinetic m y := by
  rw [rev, kinetic_scale, neg_one_sq, one_mul]

lemma potential_rev (y : Y κ d) : potential m (rev y) = potential m y := by
  rw [potential_eq, pos_rev, potential_eq]

lemma H_rev (ε : ℝ) (y : Y κ d) : H m ε (rev y) = H m ε y := by
  rw [H, kinetic_rev, potential_rev, H]

variable {R : V d →L[ℝ] V e} (hR : ∀ x, ‖R x‖ = ‖x‖)
include hR

lemma kinetic_act (y : Y κ d) :
    kinetic m (act R y) = kinetic m y := by
  simp only [kinetic, m.K_apply, vel_act, hR]

lemma potential_act (y : Y κ d) :
    potential m (act R y) = potential m y := by
  simp only [potential, Mass.U, gap_act, ← map_sub, hR]

lemma H_act (ε : ℝ) (y : Y κ d) :
    H m ε (act R y) = H m ε y := by
  rw [H, kinetic_act m hR, potential_act m hR, H]

end

/-! ### Hamilton's equations -/

section

variable (m : Mass (Option κ))

/-- The acceleration (vertical kick), Hamiltonian field for minus the potential. -/
@[expose] def kick (y : Y κ d) : Y κ d :=
  ofPhase m (0, m.accel (pos m y))

lemma gap_kick (y : Y κ d) (i : Option κ) : gap i (kick m y) = 0 := by
  simp only [kick, gap_ofPhase, Pi.zero_apply, sub_self]

lemma pos_kick (y : Y κ d) : pos m (kick m y) = 0 := by
  simp only [pos_eq, gap_kick]
  exact map_zero _

lemma relPos_kick (i : Option κ) (y : Y κ d) : relPos i (kick m y) = 0 := by
  funext j
  rw [relPos_apply, gap_kick, gap_kick, sub_self, Pi.zero_apply]

private lemma fderiv_compL {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : F → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (L x)) (v : E) :
    fderiv ℝ (f ∘ L) x v = fderiv ℝ f (L x) (L v) :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv v

lemma fderiv_kinetic (x y : Y κ d) :
    fderiv ℝ (kinetic m) x y = m.pairing (vel m x) (vel m y) :=
  (fderiv_compL (x := x) (vel m) (m.contDiff_K.differentiable one_ne_zero _) y).trans
    (m.fderiv_K_apply ..)

lemma fderiv_potential {x : Y κ d} (hx : x ∈ dom κ d) (y : Y κ d) :
    fderiv ℝ (potential m) x y = m.pairing (m.accel (pos m x)) (pos m y) := by
  have h := (pos_mem m).mpr hx
  rw [funext (potential_eq m)]
  exact (fderiv_compL _ (m.differentiableAt_U h) y).trans (m.fderiv_U_apply h _)

lemma fderiv_H (ε : ℝ) {x : Y κ d} (hx : x ∈ dom κ d) :
    fderiv ℝ (H m ε) x = fderiv ℝ (kinetic m) x - ε • fderiv ℝ (potential m) x := by
  have h := (contDiffAt_potential m hx).differentiableAt one_ne_zero
  unfold H
  rw [fderiv_fun_sub ((contDiff_kinetic m).differentiable one_ne_zero _) (h.const_mul ε),
    fderiv_const_mul h]

private lemma inverse_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Symp.Bil E) {a b c : StrongDual ℝ E} {ε : ℝ} {x y : E}
    (e : c = a - ε • b) (ha : B.inverse a = x) (hb : B.inverse b = -y) :
    B.inverse c = x + ε • y := by
  rw [e, map_sub, map_smul, ha, hb, smul_neg, sub_neg_eq_add]

lemma vec_eq_inv (ε : ℝ) (y : Y κ d) :
    (vf m ε).vec y = (omega κ d).inverse (fderiv ℝ (H m ε) y) := rfl

lemma fderiv_H_vec (ε : ℝ) (y : Y κ d) :
    fderiv ℝ (H m ε) y ((vf m ε).vec y) = 0 := by
  have h : omega κ d ((vf m ε).vec y) = fderiv ℝ (H m ε) y := isSymp_omega.apply_inverse _
  rw [← h, isSymp_omega.self]

variable {m} (hm : m.Pos)
include hm

lemma vel_kick (y : Y κ d) : vel m (kick m y) = m.accel (pos m y) :=
  (vel_ofPhase hm _).trans (m.central_of_cm_zero (m.cm_accel _))

lemma omega_drift_eq (x : Y κ d) :
    omega κ d (drift m x) = fderiv ℝ (kinetic m) x :=
  ContinuousLinearMap.ext fun _ => (omega_drift hm ..).trans (fderiv_kinetic ..).symm

lemma omega_kick_eq {x : Y κ d} (hx : x ∈ dom κ d) :
    omega κ d (-kick m x) = fderiv ℝ (potential m) x := by
  apply ContinuousLinearMap.ext
  intro y
  rw [map_neg, neg_apply, omega_eq hm, pos_kick, vel_kick hm, map_zero, zero_apply,
    zero_sub, neg_neg, fderiv_potential m hx, m.pairing_comm]

lemma ham_kinetic (x : Y κ d) :
    Symp.ham (fun _ => omega κ d) (kinetic m) x = drift m x :=
  isSymp_omega.inverse_eq_iff.mpr (omega_drift_eq hm x)

lemma ham_potential {x : Y κ d} (hx : x ∈ dom κ d) :
    Symp.ham (fun _ => omega κ d) (potential m) x = -kick m x :=
  isSymp_omega.inverse_eq_iff.mpr (omega_kick_eq hm hx)

lemma vec_eq_zero_strength (y : Y κ d) :
    (vf m 0).vec y = drift m y := by
  rw [vec_eq_inv, funext (H_zero m)]
  exact ham_kinetic hm y

variable (ε : ℝ)

lemma vec_apply {y : Y κ d} (hy : y ∈ dom κ d) :
    (vf m ε).vec y = drift m y + ε • kick m y :=
  inverse_split (omega κ d) (fderiv_H m ε hy) (ham_kinetic hm y) (ham_potential hm hy)

lemma pos_vec {y : Y κ d} (hy : y ∈ dom κ d) :
    pos m ((vf m ε).vec y) = vel m y := by
  rw [vec_apply hm ε hy, map_add, map_smul, pos_drift hm, pos_kick, smul_zero, add_zero]

lemma vel_vec {y : Y κ d} (hy : y ∈ dom κ d) :
    vel m ((vf m ε).vec y) = ε • m.accel (pos m y) := by
  rw [vec_apply hm ε hy, map_add, map_smul, vel_drift, vel_kick hm, zero_add]

lemma relPos_vec (i : Option κ) {y : Y κ d} (hy : y ∈ dom κ d) :
    relPos i ((vf m ε).vec y) = relVel m i y := by
  rw [vec_apply hm ε hy, map_add, map_smul, relPos_drift, relPos_kick, smul_zero, add_zero]

lemma fderiv_angular_vec {y : Y κ d} (hy : y ∈ dom κ d) :
    fderiv ℝ angular y ((vf m ε).vec y) = 0 := by
  rw [fderiv_angular, form_eq _ hm, form_eq _ hm, pos_vec hm ε hy, vel_vec hm ε hy,
    map_smul, m.form_wedge_accel, m.form_wedge_self, smul_zero, add_zero]

lemma phase_vec {y : Y κ d} (hy : y ∈ dom κ d) :
    phase m ((vf m 1).vec y) = (m.vf d).vec (phase m y) :=
  Prod.ext (pos_vec hm _ hy) ((vel_vec hm _ hy).trans (one_smul _ _))

lemma vec_act {R : V d →L[ℝ] V d} (hR : ∀ x, ‖R x‖ = ‖x‖)
    {y : Y κ d} (hy : y ∈ dom κ d) :
    (vf m ε).vec (act R y) = act R ((vf m ε).vec y) := by
  have hi : Function.Injective R :=
    LinearIsometry.injective ⟨R.toLinearMap, hR⟩
  have hy' := (act_mem_dom hi).mpr hy
  apply ext_phase hm
  · funext i
    rw [pos_vec hm ε hy', pos_act, pos_vec hm ε hy, vel_act]
  · have hp : pos m (act R y) = rotateConfig R (pos m y) := funext (pos_act m R y)
    funext i
    rw [vel_vec hm ε hy', hp, m.accel_rotateConfig hR, Pi.smul_apply, rotateConfig_apply,
      vel_act, vel_vec hm ε hy, Pi.smul_apply, map_smul]

omit hm in
private lemma factor {a : ℝ} (ha : a ≠ 0) (b e : ℝ) :
    a * (a * b^2 * e * (a^2)⁻¹) = b * (b * e) := by
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← sq, mul_assoc (a^2), mul_comm (a^2),
    mul_inv_cancel_right₀ (pow_ne_zero _ ha), sq, mul_assoc]

lemma vec_scale {a : ℝ} (ha : 0 < a) (b : ℝ) {y : Y κ d} (hy : y ∈ dom κ d) :
    a • (vf m (a * b^2 * ε)).vec (scale a b y) = b • scale a b ((vf m ε).vec y) := by
  have hy' : scale a b y ∈ dom κ d := (scale_mem_dom ha.ne').mpr hy
  apply ext_phase hm
  · rw [map_smul, map_smul, pos_vec hm _ hy', vel_scale, pos_scale, pos_vec hm _ hy, smul_comm]
  · rw [map_smul, map_smul, vel_vec hm _ hy', pos_scale, m.accel_smul ha.le, vel_scale,
      vel_vec hm _ hy]
    rw [smul_smul (a * b^2 * ε), smul_smul a, smul_smul b ε, smul_smul b, factor ha.ne']

lemma vec_rev {y : Y κ d} (hy : y ∈ dom κ d) :
    (vf m ε).vec (rev y) = -rev ((vf m ε).vec y) := by
  simpa only [rev, neg_one_sq, one_mul, one_smul, neg_one_smul] using
    vec_scale hm ε zero_lt_one (-1) hy

end

end Y
end OAI.MathematicalPhysics.NewtonianGravity
