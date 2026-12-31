module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelSphereRigidity

/-!
# Lorentz change of frame and weight-three moments

For a Lorentz action `A ray(n) = r ray(N)`, the weight `r^(-2)` is the
sky Jacobian. We prove this by testing against the positive approximate
identities K from the Green calculation: as one varies their parameters,
all their means are equal, and their transformation law is exact.
This gives the action on the moments and the recipe for choosing the
rest frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped SmoothAt TensorLinear

open _root_.Filter _root_.Set MeasureTheory
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open News

local notation "I" => Fin 3
local notation "Scalar" => V 3 → ℝ
local notation "μ" => sph.prob 2
local notation "β" => bil (eta 4)

def factor (A : Mat 4 4) n := (A *ᵥ ray n) 0

def aim (A : Mat 4 4) n := dir (sp (A *ᵥ ray n))

structure Frame (A : Mat 4 4) : Prop where
  lor : pull (eta 4) A = eta 4
  pos : ∀ n ∈ sky, 0 < factor A n

variable {A B : Mat 4 4} {f : Scalar} {n : V 3}

lemma ray_null (hn : n ∈ sky) : β (ray n) (ray n) = 0 := by
  rw [ray, bil_eta_tx, rad_eq_one.mp hn]; ring

lemma sm_factor (A) : Sm (factor A) := by
  intro _ _
  unfold factor ray
  smooth_at

lemma det_ne (h : pull (eta 4) A = eta 4) : A.det ≠ 0 :=
  (pull_det_ne_iff.mp (h.symm ▸ (lorentz_eta 4).det_ne)).2

lemma factor_ne (h : pull (eta 4) A = eta 4) (hn : n ∈ sky) : factor A n ≠ 0 := by
  apply time_ne
  · rw [← bil_pull, h, ray_null hn]
  · intro e
    apply_fun fun x => A⁻¹ *ᵥ x at e
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne h)),
      Matrix.one_mulVec, Matrix.mulVec_zero] at e
    simpa [ray] using congrFun e 0

lemma frame_of_pos (h : pull (eta 4) A = eta 4)
    (hn : n ∈ sky) (hp : 0 < factor A n) : Frame A :=
  ⟨h, sky_positive (sm_factor A).co (fun _ => factor_ne h) hn hp⟩

namespace Frame

variable (h : Frame A)
include h

lemma bil_mul (x y) : β (A *ᵥ x) (A *ᵥ y) = β x y := by
  rw [← bil_pull, h.lor]

lemma left (x) : A⁻¹ *ᵥ A *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne h.lor)),
      Matrix.one_mulVec]

lemma right (x) : A *ᵥ A⁻¹ *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne h.lor)),
      Matrix.one_mulVec]

lemma radial (hn : n ∈ sky) : rad (sp (A *ᵥ ray n)) = factor A n := by
  rw [← sq_eq_sq₀ (rad_nonneg _) (h.pos _ hn).le, rad_sq, factor]
  have z := h.bil_mul (ray n) (ray n)
  rw [ray_null hn, bil_eta] at z
  linarith

lemma sp_ne (hn : n ∈ sky) : sp (A *ᵥ ray n) ≠ 0 :=
  rad_pos_iff.mp ((h.radial hn).symm ▸ (h.pos _ hn))

lemma aim_sky (hn : n ∈ sky) : aim A n ∈ sky := rad_dir (h.sp_ne hn)

lemma sm_aim : Sm (aim A) := by
  intro n hn
  refine (contDiffAt_dir (h.sp_ne hn)).comp (f := fun n => sp (A *ᵥ ray n)) n ?_
  unfold ray; smooth_at

lemma act (hn : n ∈ sky) :
    A *ᵥ ray n = factor A n • ray (aim A n) := by
  rw [aim]
  change _ = _ • tx 1 _
  rw [← tx_smul, ← h.radial hn, rad_smul_dir, h.radial hn]
  simp [factor]

lemma undo (hn : n ∈ sky) :
    A⁻¹ *ᵥ ray (aim A n) = (factor A n)⁻¹ • ray n := by
  rw [eq_inv_smul_iff₀ (h.pos _ hn).ne', ← Matrix.mulVec_smul, ← h.act hn, h.left]

lemma undo_factor (hn : n ∈ sky) : factor A⁻¹ (aim A n) = (factor A n)⁻¹ := by
  rw [factor, h.undo hn]
  simp [ray]

lemma undo_aim (hn : n ∈ sky) : aim A⁻¹ (aim A n) = n := by
  rw [aim, h.undo hn, sp_smul, dir_smul (inv_pos.mpr (h.pos _ hn)), ray, sp_tx, dir_eq hn]

lemma inv : Frame A⁻¹ := by
  obtain ⟨n, hn⟩ := connected_sky.nonempty
  apply frame_of_pos _ (h.aim_sky hn)
  · rw [h.undo_factor hn]; exact inv_pos.mpr (h.pos _ hn)
  · simpa only [h.lor] using pull_pull_inv (eta 4) (det_ne h.lor)

lemma mul (k : Frame B) : Frame (A * B) := by
  constructor
  · rw [pull_mul, h.lor, k.lor]
  · intro n hn
    rw [factor, ← Matrix.mulVec_mulVec, k.act hn, Matrix.mulVec_smul, Pi.smul_apply]
    exact mul_pos (k.pos _ hn) (h.pos _ (k.aim_sky hn))

end Frame

/-! ## Area change -/

lemma aff_ray (x : V 4) (n) :
    aff (x 0) (sp x) n = -β x (ray n) := by
  simp [bil_eta, ray, aff, sub_eq_add_neg, add_comm]

lemma discr_ray (x : V 4) : discr (x 0) (sp x) = -β x x := by
  rw [bil_eta, discr]; ring

lemma aff_test {s b} (h : ∀ n ∈ sky, 0 < aff s b n) : rad b < s := by
  by_cases e : b = 0
  · obtain ⟨n, hn⟩ := connected_sky.nonempty
    subst b; simpa [aff] using h _ hn
  have d : b ⬝ᵥ dir b = rad b := by
    nth_rw 1 [← rad_smul_dir b]
    rw [smul_dotProduct, rad_eq_one.mp (rad_dir e), smul_eq_mul, mul_one]
  rw [← d]
  exact sub_pos.mp (h _ (rad_dir e))

def weight (A : Mat 4 4) (n) := (factor A n ^ 2)⁻¹

lemma sm_weight (h : Frame A) : Sm (weight A) :=
  fun _ hn => ((sm_factor A _ hn).pow 2).inv (pow_ne_zero _ (h.pos _ hn).ne')

lemma K_weight (h : Frame A) {s b} (hs : rad b < s) :
    M (fun n => weight A n * K s b (aim A n)) = 1 := by
  let x := A⁻¹ *ᵥ tx s b
  have e : A *ᵥ x = tx s b := h.right _
  have q (n) (hn : n ∈ sky) :
      aff (x 0) (sp x) n = factor A n * aff s b (aim A n) := by
    rw [aff_ray, ← h.bil_mul, e, h.act hn, bil_smul_right, ← mul_neg,
      ← aff_ray, tx_zero, sp_tx]
  have d : discr (x 0) (sp x) = discr s b := by
    rw [discr_ray, ← h.bil_mul, e, ← discr_ray, tx_zero, sp_tx]
  have hx : rad (sp x) < x 0 :=
    aff_test fun n hn => by
      rw [q n hn]
      exact mul_pos (h.pos _ hn) (aff_pos hs (h.aim_sky hn))
  rw [← M_K hx]
  apply M_congr; intro n hn
  simp only [K, d, q n hn, weight, mul_pow]
  ring

def smear (f : Scalar) s b := M (fun n => f n * K s b n)

lemma K_symm (hb : n ∈ sky) {v} (hv : v ∈ sky) (s) :
    K s n v = K s v n := by
  simp only [K, discr, rad_eq_one.mp hb, rad_eq_one.mp hv, aff, dotProduct_comm n v]

lemma continuous_K {X : Type*} [TopologicalSpace X] {b n : X → V 3}
    {s : ℝ} (hs : 1 < s)
    (cb : Continuous b) (cn : Continuous n)
    (hb : ∀ x, b x ∈ sky) (hn : ∀ x, n x ∈ sky) :
    Continuous (fun x => K s (b x) (n x)) := by
  unfold K
  apply Continuous.div
  · unfold discr dotProduct; fun_prop
  · unfold aff dotProduct; fun_prop
  · intro x
    exact pow_ne_zero _ (aff_pos (lt_of_eq_of_lt (hb x) hs) (hn x)).ne'

lemma co_smear (hf : ContinuousOn f sky) {s : ℝ} (hs : 1 < s) :
    ContinuousOn (smear f s) sky :=
  sky_co.mpr (M_continuous (((sky_co.mp hf).comp continuous_snd).mul
    (continuous_K hs (cont_incl.comp continuous_fst) (cont_incl.comp continuous_snd)
      (fun _ => sky_incl _) (fun _ => sky_incl _))))

lemma smear_bound (hf : ContinuousOn f sky)
    {C} (hc : ∀ x ∈ sky, ‖f x‖ ≤ C) (hn : n ∈ sky) {s} (hs : 1 < s) :
    |smear f s n| ≤ C := by
  have h : rad n < s := lt_of_eq_of_lt hn hs
  apply le_trans (b := M (fun b => C * K s n b))
  · exact M_abs_le (hf.mul (co_K h)) (continuousOn_const.mul (co_K h)) (fun b hb => by
      rw [abs_mul, abs_of_nonneg (K_nonneg h _)]
      exact mul_le_mul_of_nonneg_right (hc b hb) (K_nonneg h _))
  · rw [M_smul, M_K h, mul_one]

lemma area (h : Frame A) (hf : ContinuousOn f sky) :
    M (fun n => weight A n * f (aim A n)) = M f := by
  let test (g : Scalar) n := weight A n * g (aim A n)
  have c {g : Scalar} (hg : ContinuousOn g sky) : ContinuousOn (test g) sky :=
    (sm_weight h).co.mul (hg.comp h.sm_aim.co (fun _ => h.aim_sky))
  rw [M_eq (c hf)]
  have id (s : ℝ) (hs : 1 < s) :
      ∫ x, test (smear f s) (incl x) ∂μ = M f := by
    rw [← M_eq (c (co_smear hf hs))]
    let F n b := f b * (weight A n * K s b (aim A n))
    trans M (fun n => M (F n))
    · apply M_congr; intro n hn
      unfold test smear
      rw [← M_smul]
      apply M_congr; intro b hb
      rw [K_symm (h.aim_sky hn) hb]; unfold F; ring
    rw [M_swap]
    · apply M_congr; intro b hb
      unfold F; rw [M_smul, K_weight h (lt_of_eq_of_lt hb hs), mul_one]
    · exact ((sky_co.mp hf).comp continuous_snd).mul
        (((sky_co.mp (sm_weight h).co).comp continuous_fst).mul
          (continuous_K hs (cont_incl.comp continuous_snd)
            ((h.sm_aim.co.comp_continuous cont_incl sky_incl).comp continuous_fst)
            (fun _ => sky_incl _) (fun _ => h.aim_sky (sky_incl _))))
  obtain ⟨C, hC⟩ := compact_sky.exists_bound_of_continuousOn hf
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] 1) ?_ tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono id)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |weight A (incl x)| * C)
  · exact eventually_mem_nhdsWithin.mono fun s hs =>
      (integ (sky_co.mp (c (co_smear hf hs)))).aestronglyMeasurable
  · refine eventually_mem_nhdsWithin.mono fun s hs => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    unfold test; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (smear_bound hf hC (h.aim_sky (sky_incl x)) hs) (abs_nonneg _)
  · exact integ ((sky_co.mp (sm_weight h).co).abs.mul continuous_const)
  · exact Eventually.of_forall fun x =>
      (K_concentrates (h.aim_sky (sky_incl x)) hf).const_mul _

/-- Move a density of weight three. -/
def move (A : Mat 4 4) (f : Scalar) (n) :=
  f (aim A⁻¹ n) / factor A⁻¹ n ^ 3

lemma sm_move (h : Frame A) (hf : Sm f) : Sm (move A f) := by
  intro n hn
  exact ((hf _ (h.inv.aim_sky hn)).comp n (h.inv.sm_aim n hn)).div
    ((sm_factor A⁻¹ _ hn).pow 3) (pow_ne_zero _ (h.inv.pos _ hn).ne')

lemma move_aim (h : Frame A) (f : Scalar) (hn : n ∈ sky) :
    move A f (aim A n) = f n * factor A n ^ 3 := by
  rw [move, h.undo_aim hn, h.undo_factor hn, inv_pow, div_inv_eq_mul]

lemma law (h : Frame A) (hf : Sm f) : mom (move A f) = A *ᵥ mom f := by
  funext i
  have hr : Sm (fun n => ray n i) := by
    intro _ _; unfold ray; smooth_at
  rw [mom, ← area h (f := fun n => ray n i * move A f n)
    (hr.co.mul (sm_move h hf).co)]
  simp only [Matrix.mulVec, dotProduct, mom, ← M_smul, ← M_sum]
  apply M_congr; intro n hn
  trans (A *ᵥ ray n) i * f n
  · rw [h.act hn, move_aim h f hn, weight, Pi.smul_apply, smul_eq_mul]
    have := (h.pos _ hn).ne'
    field_simp
  tensor_linear

/-! ## Rest boosts -/

def e : V 4 := tx 1 0

lemma e_norm : β e e = -1 := by simp [e, bil_eta_tx]

lemma mom_congr {g} (h : ∀ n ∈ sky, f n = g n) : mom f = mom g := by
  funext i; rw [mom, mom]; apply M_congr; intro n hn; rw [h n hn]

lemma mom_sub (f g : Scalar) : mom (fun n => f n - g n) = mom f - mom g := by
  funext i; simp only [mom, mul_sub, M_sub, Pi.sub_apply]

lemma mom_const (c) : mom (fun _ => c) = c • e := by
  funext i; unfold e mom
  induction i using Fin.cases with
  | zero => simp [ray, M_const]
  | succ i =>
    simp [ray]
    have z := M_aff 0 (-(Pi.single i c))
    unfold aff at z; simpa [mul_comm c] using z

def mirror (u : V 4) : Mat 4 4 :=
  1 - (2 / β u u) • Matrix.vecMulVec u (eta 4 *ᵥ u)

def mass (v : V 4) := Real.sqrt (-β v v)
def unit (v) := (mass v)⁻¹ • v
def boost (v) := mirror (e + unit v) * mirror e

lemma mirror_vec (u x) :
    mirror u *ᵥ x = x - (2 / β u u * β u x) • u := by
  tensor_linear unfolding [mirror, bil] [(isSymm_eta 4).apply]

lemma mirror_lor {u} (hu : β u u ≠ 0) : pull (eta 4) (mirror u) = eta 4 := by
  apply bil_ext; intro x y
  rw [bil_pull, mirror_vec, mirror_vec]
  simp only [bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right]
  rw [bil_comm (isSymm_eta _) x u]
  field_simp; ring

lemma mass_static {c : ℝ} (hc : 0 < c) : mass (c • e) = c := by
  rw [mass, bil_smul_smul, e_norm]
  simpa using Real.sqrt_sq hc.le

lemma unit_static {c : ℝ} (hc : 0 < c) : unit (c • e) = e := by
  rw [unit, mass_static hc, inv_smul_smul₀ hc.ne']

lemma boost_static {c : ℝ} (hc : 0 < c) : boost (c • e) = 1 := by
  apply Matrix.ext_of_mulVec_single; intro i
  rw [boost, unit_static hc, ← Matrix.mulVec_mulVec, mirror_vec, mirror_vec, Matrix.one_mulVec]
  simp only [bil_add_left, bil_add_right, bil_sub_right, bil_smul_right, e_norm]
  norm_num
  tensor_linear

lemma mass_cont : Continuous mass := by
  unfold mass bil Matrix.mulVec dotProduct
  fun_prop

lemma boost_near {c : ℝ} (hc : 0 < c) :
    ContinuousAt boost (c • e) ∧
    ∀ᶠ v in 𝓝 (c • e), Frame (boost v) ∧ boost v *ᵥ (mass v • e) = v := by
  let u v := e + unit v
  have uc : ContinuousAt u (c • e) := continuousAt_const.add
    ((mass_cont.continuousAt.inv₀ (by rw [mass_static hc]; exact hc.ne')).smul continuousAt_id)
  have dc (w : V 4) : ContDiffAt ℝ ∞ (fun y => β y y) w := by
    unfold bil; smooth_at
  have ne : β (u (c • e)) (u (c • e)) ≠ 0 := by
    unfold u; rw [unit_static hc]
    norm_num [bil_add_left, bil_add_right, e_norm]
  have bu : ContinuousAt boost (c • e) := by
    have d : ContDiffAt ℝ ∞ mirror (u (c • e)) := by
      unfold mirror bil Matrix.vecMulVec
      smooth_at
      exact ne
    exact (d.continuousAt.comp uc).matrix_mul continuousAt_const
  refine ⟨bu, ?_⟩
  obtain ⟨n, hn⟩ := connected_sky.nonempty
  have d : ContDiffAt ℝ ∞ (fun B => factor B n) (boost (c • e)) := by
    unfold factor; smooth_at
  have p : 0 < factor (boost (c • e)) n := by
    rw [boost_static hc]; simp [factor, ray]
  filter_upwards [((dc _).continuousAt.comp uc).eventually_ne ne,
    (d.continuousAt.comp bu).eventually (lt_mem_nhds p),
    mass_cont.continuousAt.eventually (lt_mem_nhds (show 0 < mass (c • e) by rwa [mass_static hc]))]
    with v hv hp hm
  change β (e + unit v) (e + unit v) ≠ 0 at hv
  constructor
  · apply frame_of_pos _ hn hp
    rw [boost, pull_mul, mirror_lor hv, mirror_lor (by rw [e_norm]; norm_num)]
  have nn : β (unit v) (unit v) = -1 := by
    rw [unit, bil_smul_smul]
    field_simp
    rw [mass, Real.sq_sqrt (Real.sqrt_pos.mp hm).le]; ring
  have r : 2 / β (e + unit v) (e + unit v) * β (e + unit v) e = 1 := by
    field_simp
    simp only [bil_add_left, bil_add_right, nn, e_norm, bil_comm (isSymm_eta _) (unit v) e]
    ring
  have m : mirror e *ᵥ e = -e := by
    rw [mirror_vec, e_norm]; norm_num; tensor_linear
  have a : boost v *ᵥ e = unit v := by
    rw [boost, ← Matrix.mulVec_mulVec, m, Matrix.mulVec_neg, mirror_vec, r, one_smul]
    abel
  rw [Matrix.mulVec_smul, a, unit, smul_inv_smul₀ hm.ne']

open Ultra

lemma mom_bound {f g : Scalar} (hf : Sm f) (hg : Sm g) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ n ∈ sky, |f n - g n| ≤ d) : dist (mom f) (mom g) ≤ d := by
  rw [dist_eq_norm, ← mom_sub]
  refine (pi_norm_le_iff_of_nonneg hd).mpr fun i => ?_
  rw [mom, Real.norm_eq_abs]
  have s : Sm (fun n => ray n i) := by intro n hn; unfold ray; smooth_at
  refine (M_abs_le (s.co.mul (hf.co.sub hg.co)) continuousOn_const ?_).trans_eq (M_const d)
  intro n hn
  have b : |ray n i| ≤ 1 :=
    calc
      _ ≤ ‖ray n‖ := norm_le_pi_norm _ _
      _ ≤ 1 := (eta_speed (ray_null hn).le).trans (by simp [ray])
  rw [Pi.mul_apply, Pi.sub_apply, abs_mul]
  exact (mul_le_mul b (h n hn) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma mom_near (f : Hy (Scalar)) {g : Scalar}
    (hf : Ev (Sm f)) (hg : Sm g)
    (h : ∀ n : Hy (V 3), Ev (n ∈ sky) → (f n - g n) ≺ 1) :
    Near (𝓝 (mom g)) (mom f) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have z : Ev (∀ n ∈ sky, |f n - g n| ≤ ε / 2) := by
    refine ev_forall.mpr fun n => ev_imp.mpr fun hn => ?_
    have t : ∀ᶠ y in 𝓝 (0 : ℝ), dist y 0 ≤ ε / 2 := Metric.closedBall_mem_nhds _ (half_pos he)
    simp only [Real.dist_eq, sub_zero] at t
    exact (near_zero_iff.mpr (h n hn)).ev t
  filter_upwards [hf, z] with i hi zi using
    (mom_bound hi hg (half_pos he).le zi).trans_lt (half_lt_self he)

/-! ## Balance the charge -/

variable {o : Rose}

lemma start (ho : o.Valid) : ∃ R, Frame R ∧ ∀ n ∈ sky, o.U n = -(R *ᵥ ray n) := by
  have hi : Rigid.Iso o.U := {
    sm := ho.cd
    null := fun _ hn => (ho.frame _ hn).uu
    iso := fun _ hn => (ho.frame _ hn).ee
    ne := by
      intro n hn e
      have p := (ho.frame _ hn).past
      simp [e] at p
  }
  let R := -Rigid.Iso.frame o.U
  have r (n) (hn : n ∈ sky) : o.U n = -(R *ᵥ ray n) := by
    simpa [R, ray, Matrix.neg_mulVec] using hi.align hn
  refine ⟨R, ⟨?_, ?_⟩, r⟩
  · simpa [R, pull] using hi.lorentz
  · intro n hn; have p := (ho.frame _ hn).past
    rw [r _ hn, Pi.neg_apply, neg_lt_zero] at p
    exact p

structure Balance where
  B : Mat 4 4
  A : Mat 4 4
  m : ℝ

structure Balanced (b : Balance) (o : Rose) (c : Charge) (m : ℝ) : Prop where
  pos : 0 < b.m
  B : Frame b.B
  A : Frame b.A
  rest : ∀ n ∈ sky, b.B⁻¹ *ᵥ o.U n = -(b.A *ᵥ ray n)
  center : b.A *ᵥ mom c.C = (2 * b.m) • e
  star : c.Static o m → b.m = m ∧ b.B = 1

lemma balance {m : ℝ} {c : Hy Charge} (ho : o.Valid) (hm : 0 < m)
    (hc : Ev (Charge.Valid c))
    (h : ∀ n : Hy (V 3), Ev (n ∈ sky) →
      (Charge.C c n - 2 * m / rad (sp (o.U n)) ^ 3) ≺ 1) :
    ∃ b : Hy Balance,
      Near (𝓝 (1 : Mat 4 4)) (Balance.B b) ∧ Ev (Balanced b o c m) := by
  obtain ⟨R, r, rr⟩ := start ho
  have pos : 0 < 2 * m := by positivity
  -- Reference charge in the original sky.
  let f := move R⁻¹ (fun _ => 2 * m)
  have eq (n) (hn : n ∈ sky) : f n = 2 * m / rad (sp (o.U n)) ^ 3 := by
    rw [rr n hn, sp_neg, rad_neg, r.radial hn]
    unfold f move
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne r.lor))]
  have cst : Sm (fun _ => 2 * m) := fun _ _ => contDiffAt_const
  have center : R *ᵥ mom f = (2 * m) • e := by
    unfold f
    rw [law r.inv cst, mom_const, r.right]
  let v : Hy (V 4) := R *ᵥ mom (Charge.C c)
  have hv : Near (𝓝 ((2 * m) • e)) v := by
    rw [← center]
    refine Near.map_nhds (f := R.mulVec) (mom_near (Charge.C c) (hc.mono (fun h => h.cd))
      (sm_move r.inv cst) ?_) (by fun_prop)
    intro n hn
    rw [← near_zero_iff]
    apply (near_zero_iff.mpr (h n hn)).congr
    filter_upwards [hn] with i hi
    rw [← eq _ hi]
  -- Rotate to the rest frame for the new moments.
  refine ⟨⟨boost v, (boost v)⁻¹ * R, mass v / 2⟩, ?_, ?_⟩
  · simpa only [boost_static pos] using! hv.map_nhds (boost_near pos).1
  have hp : 0 < mass ((2 * m) • e) := by rwa [mass_static pos]
  filter_upwards [hv.ev (boost_near pos).2,
    hv.ev (mass_cont.continuousAt.eventually (lt_mem_nhds hp))] with i hi hp
  refine ⟨half_pos hp, hi.1, hi.1.inv.mul r, ?_, ?_, ?_⟩ <;> dsimp only
  · intro n hn; rw [rr n hn, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  · rw [← Matrix.mulVec_mulVec, show 2 * (mass v / 2) = mass v by ring]
    change (boost v)⁻¹ *ᵥ v = _
    exact (congrArg ((boost v)⁻¹).mulVec hi.2.symm).trans (hi.1.left _)
  · intro st
    have e' : v = (2 * m) • e := by
      rw [← center]
      unfold v
      rw [mom_congr (g := f) (fun n hn => (st n hn).1.trans (eq n hn).symm)]
    rw [e', mass_static pos, boost_static pos]; exact ⟨by ring, rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere
