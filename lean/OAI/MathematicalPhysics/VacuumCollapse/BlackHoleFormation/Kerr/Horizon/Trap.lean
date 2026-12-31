module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.HorizonInterior
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Strictly trapped spheres
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon

set_option autoImplicit false
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-!
## Two checks on Schwarzschild

We calculate with the physical metric in ambient coordinates.
On the limiting horizon we check positive anti-affinity, and
on an inner sphere a strict inequality giving trapping.
-/

section

public section

/-- Sphere acceleration term (for a tangent vector). -/
@[expose] def centripetal (z v : V 4) :=
  tx 0 ((-(sp v ⬝ᵥ sp v) / (2 - x z)) • ang z)

/-- Pointwise sufficient condition for trapping the sphere of constant time and radius.
Test in the physical metric against all causal vectors of nonnegative time. -/
@[expose] def TrapTest (g : V 4 → Mat 4 4) (z : V 4) : Prop :=
  ∀ v k : V 4, v 0 = 0 → ang z ⬝ᵥ sp v = 0 → v ≠ 0 →
    0 ≤ k 0 → bil (g z) k k ≤ 0 → k ≠ 0 →
    0 < bil (g z) k (centripetal z v + Coord.christApply g z v v)

end

namespace Schwarz

variable {z : V 4}

private abbrev g := physical (Model.g 0)
private def band := Ioo (38/100 : ℝ) (7/10)

section
variable (h : x z ∈ band)
include h

private lemma model : x z ∈ Model.band :=
  Ioo_subset_Ioo (by norm_num) (by norm_num) h

private lemma ev : ∀ᶠ y in 𝓝 z, x y ∈ band :=
  continuous_x.continuousAt.eventually (isOpen_Ioo.mem_nhds h)

private lemma xp : 0 < x z := (by norm_num : (0 : ℝ) < 38/100).trans h.1
private lemma xl : x z < 2 := h.2.trans (by norm_num)

private lemma sliced : Sliced (g z) :=
  (Model.sliced_g (p := 0) (by norm_num) (model h)).smul
    (inv_pos.mpr (sq_pos_of_pos (xp h)))

private lemma metric : Coord.IsMetricAt 1 g z := by
  refine ⟨?_, (ev h).mono fun _ h => (sliced h).isSymm, (sliced h).det_ne⟩
  exact (((contDiffAt_x (xl h)).pow 2).inv (pow_ne_zero _ (xp h).ne')).smul
    ((Model.contDiffAt_g (p := 0) (by norm_num) (model h)).of_le (by decide))

private lemma bil_diff {w v : V 4} {f : V 4 → ℝ}
    (e : (fun y => bil (g y) w v) =ᶠ[𝓝 z] f) (k : V 4) :
    bil (fderiv ℝ g z k) w v = fderiv ℝ f z k := by
  rw [← e.fderiv_eq, fderiv_bil ((metric h).contDiffAt.differentiableAt (by decide))
      (differentiableAt_const w) (differentiableAt_const v)]
  simp [bil_zero_left, bil_zero_right]

end

private def T (z : V 4) := 2*x z - 1
private def U (z : V 4) := (1 - 2*x z) - ((x z)^2)⁻¹
private def W (z : V 4) := (((x z) * (2 - x z))^2)⁻¹
private def L (z : V 4) := 2*((x z)^2)⁻¹ - (1-2*x z) - W z
private def d (v z : V 4) := -(ang z ⬝ᵥ sp v)
private def B (k z : V 4) := U z * k 0 + L z * d k z

variable (h : x z ∈ band)
include h

private lemma bil_eq (k v : V 4) :
    bil (g z) k v =
      (T z * k 0 + U z * d k z) * v 0 + B k z * d v z +
      W z * (sp k ⬝ᵥ sp v) := by
  rw [g, physical, smul_bil, Model.bil_g_zero, Model.s_inner _ h.1.le,
    Model.b_inner _ h.1.le, Model.P_zero, fderiv_ang (xl h),
    fderiv_ang (xl h), fderiv_x (xl h), fderiv_x (xl h)]
  simp only [dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul,
    ang_dot (xl h), dotProduct_comm (sp k) (ang z), smul_eq_mul]
  unfold T B U d L W
  have hz := (xp h).ne'
  have hr := (sub_pos.mpr (xl h)).ne'
  field_simp
  ring

private abbrev t : V 4 := tx 1 0

private lemma stationary : fderiv ℝ g z t = 0 := by
  have ha : HasDerivAt (fun s : ℝ => z + s • t) t 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const t).const_add z
  have e : ∀ s : ℝ, g (z + s • t) = g z := by
    intro s
    have w : sp (z + s • t) = sp z := by simp [t, sp_add, sp_smul]
    rw [g, physical, physical, Model.x_eq w, Model.g_eq_of_sp_eq _ w]
  have hb := ((metric h).contDiffAt.differentiableAt (by decide)).hasFDerivAt
  have he : z + (0:ℝ) • t = z := by simp
  have hc := hb.comp_hasDerivAt_of_eq 0 ha he.symm
  simp only [Function.comp_def, e] at hc
  exact hc.unique (hasDerivAt_const ..)

private lemma bil_time (k) :
    bil (g z) k t = T z * k 0 + U z * d k z := by
  simp [bil_eq h, t, d]

private lemma time_diff (k) :
    bil (fderiv ℝ g z k) t t = 2 * d k z := by
  have e : (fun y => bil (g y) t t) =ᶠ[𝓝 z] T := (ev h).mono fun _ h => by
    beta_reduce
    rw [bil_time h]
    simp [d, t]
  rw [bil_diff h e]
  unfold T
  rw [fderiv_sub_const,
    fderiv_const_mul (differentiableAt_x (xl h))]
  simp [fderiv_x (xl h), d]

omit h in
public theorem redshift [CurvatureAPI] (hz : x z = 1/2) :
    Coord.christApply (physical (Model.g 0)) z (tx 1 0) (tx 1 0) =
      (1/4 : ℝ) • tx 1 0 := by
  have h : x z ∈ band := by rw [hz]; constructor <;> norm_num
  apply ext_bil_right (metric h).det_ne
  intro k
  change bil (g z) k (Coord.christApply g z t t) = bil (g z) k (_ • t)
  rw [(metric h).bil_christApply, stationary h, zero_bil, time_diff h,
    bil_smul_right, bil_time h, T, U, hz]
  ring

private lemma W_diff :
    DifferentiableAt ℝ W z ∧
    ∀ k, fderiv ℝ W z k =
      2 * W z * ((2 - x z)⁻¹ - (x z)⁻¹) * d k z := by
  have ha := (xp h).ne'
  have hb := (sub_pos.mpr (xl h)).ne'
  have hx : HasDerivAt (fun r : ℝ => ((r*(2-r))^2)⁻¹)
      (2 * W z * ((2 - x z)⁻¹ - (x z)⁻¹)) (x z) := by
    have id := hasDerivAt_id' (x z)
    convert! ((id.mul (id.const_sub 2)).pow 2).inv
      (pow_ne_zero _ (mul_ne_zero ha hb)) using 1
    unfold W
    simp only [Pi.pow_apply, Pi.mul_apply]
    field_simp
    ring
  have hw : HasFDerivAt W _ z :=
    hx.comp_hasFDerivAt _ (differentiableAt_x (xl h)).hasFDerivAt
  exact ⟨hw.differentiableAt, fun k => by simp [hw.fderiv, fderiv_x (xl h), d]⟩

private lemma d_diff (v) : DifferentiableAt ℝ (d v) z ∧
    (d v z = 0 → fderiv ℝ (d v) z v = -(sp v ⬝ᵥ sp v) / (2 - x z)) := by
  let L := (-((dotProductBilin ℝ ℝ).flip (sp v))).toContinuousLinearMap
  have hd : HasFDerivAt (d v) _ z :=
    L.hasFDerivAt.comp z (differentiableAt_ang (xl h)).hasFDerivAt
  refine ⟨hd.differentiableAt, fun hv => ?_⟩
  rw [hd.fderiv]
  have hv' : ang z ⬝ᵥ sp v = 0 := neg_eq_zero.mp hv
  change -(fderiv ℝ ang z v ⬝ᵥ sp v) = _
  rw [fderiv_ang (xl h), hv', zero_smul, sub_zero, smul_dotProduct, smul_eq_mul]
  ring

private lemma B_diff (k) : DifferentiableAt ℝ (B k) z := by
  have dx := differentiableAt_x (xl h)
  have dr := (dx.pow 2).inv (pow_ne_zero _ (xp h).ne')
  have ds := (dx.const_mul 2).const_sub 1
  have du := ds.sub dr
  have dl := ((dr.const_mul 2).sub ds).sub (W_diff h).1
  exact (du.mul_const _).add (dl.mul (d_diff h k).1)

private lemma tangent_diff {v : V 4} (ht : v 0 = 0) (hd : d v z = 0) (k w) :
    bil (fderiv ℝ g z w) k v =
      B k z * fderiv ℝ (d v) z w +
      2 * W z * ((2 - x z)⁻¹ - (x z)⁻¹) * d w z * (sp k ⬝ᵥ sp v) := by
  have e : (fun y => bil (g y) k v) =ᶠ[𝓝 z]
      fun y => B k y * d v y + W y * (sp k ⬝ᵥ sp v) := (ev h).mono fun _ h => by
        simp [bil_eq h, ht]
  have b := B_diff h k
  have a := (d_diff h v).1
  have c := (W_diff h).1
  rw [bil_diff h e, fderiv_fun_add (b.fun_mul a) (c.mul_const _),
    fderiv_fun_mul b a, fderiv_mul_const c]
  simp [hd, (W_diff h).2, mul_comm]

private lemma center (k v) :
    bil (g z) k (centripetal z v) =
      (sp v ⬝ᵥ sp v) / (2 - x z) * (B k z + W z * d k z) := by
  rw [bil_eq h]
  unfold centripetal d
  rw [sp_tx, tx_zero, dotProduct_smul, dotProduct_smul,
    ang_dot (xl h), dotProduct_comm (sp k), smul_eq_mul, smul_eq_mul]
  ring

private lemma accel [CurvatureAPI] {v : V 4} (ht : v 0 = 0) (hd : d v z = 0) (k) :
    bil (g z) k (centripetal z v + Coord.christApply g z v v) =
      W z / x z * d k z * (sp v ⬝ᵥ sp v) := by
  have b : B v z = 0 := by simp [B, ht, hd]
  rw [bil_add_right, center h, (metric h).bil_christApply,
    tangent_diff h ht hd k v, tangent_diff h ht hd v k, hd, b,
    (d_diff h v).2 hd]
  ring

private lemma W_pos : 0 < W z :=
  inv_pos.mpr (sq_pos_of_pos (mul_pos (xp h) (sub_pos.mpr (xl h))))

omit h in
private lemma sp_pos {v : V 4} (ht : v 0 = 0) (hv : v ≠ 0) :
    0 < sp v ⬝ᵥ sp v := by
  have e : sp v ≠ 0 := fun e => hv (by rw [← tx_sp v, ht, e, tx_zero_zero])
  rw [← rad_sq]; exact sq_pos_of_pos (rad_pos_iff.mpr e)

private lemma d_pos (hz : x z = trapX) {k : V 4} (ht : 0 ≤ k 0)
    (hc : bil (g z) k k ≤ 0) (hk : k ≠ 0) : 0 < d k z := by
  by_contra! hd
  rw [bil_eq h] at hc
  apply not_lt_of_ge hc
  have a : 0 < T z := by norm_num [T, hz, trapX]
  have b : U z ≤ 0 := by norm_num [U, hz, trapX]
  have c : 0 ≤ L z := by norm_num [L, W, hz, trapX]
  have f : B k z ≤ 0 := add_nonpos (mul_nonpos_of_nonpos_of_nonneg b ht)
    (mul_nonpos_of_nonneg_of_nonpos c hd)
  rw [add_right_comm]
  apply add_pos_of_pos_of_nonneg _ (mul_nonneg_of_nonpos_of_nonpos f hd)
  rcases ht.eq_or_lt with e | e
  · rw [← e, mul_zero, zero_add]
    exact mul_pos (W_pos h) (sp_pos e.symm hk)
  · rw [← rad_sq]
    have u := mul_nonneg_of_nonpos_of_nonpos b hd
    have w := W_pos h
    positivity

omit h in
public theorem trap [CurvatureAPI] (hz : x z = trapX) :
    TrapTest (physical (Model.g 0)) z := by
  have h : x z ∈ band := by rw [hz]; constructor <;> norm_num [trapX]
  change TrapTest g z
  intro v k ht hd hv kt hc hk
  rw [accel h ht (neg_eq_zero.mpr hd)]
  exact mul_pos (mul_pos (div_pos (W_pos h) (xp h)) (d_pos h hz kt hc hk)) (sp_pos ht hv)

end Schwarz

end

/-!
## Spheres satisfy the trapped surface criterion

Using the pointwise test in ambient coordinates, convert to the
second fundamental form in stereographic sphere charts.
-/

section

namespace Trap
open SmoothBranching.Extensions

lemma trace_neg {A B : Mat 2 2} (h : A.PosDef) (hb : ∀ v ≠ 0, bil B v v < 0) :
    (A * B).trace < 0 := by
  have h0 : 0 < A 0 0 := h.diag_pos
  let v : V 2 := ![A 0 0, A 1 0]
  let w : V 2 := ![-A 1 0, A 0 0]
  have hn : v ≠ 0 := fun he => h0.ne' (congrFun he 0)
  let y : V 2 := ![0, 1]
  have he : A 0 0 ^ 2 * (A * B).trace =
      A 0 0 * bil B v v + bil A w w * bil B y y := by
    simp [Matrix.trace, Matrix.mul_apply, bil, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      v, w, y, h.isSymm.apply 1 0]
    ring
  by_contra! hx
  replace he := he ▸ mul_nonneg (sq_nonneg (A 0 0)) hx
  refine he.not_gt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h0 (hb v hn))
    (mul_nonpos_of_nonneg_of_nonpos (h.bil_nonneg w) (hb y ?_).le))
  exact fun he' => one_ne_zero (congrFun he' 1)

def slice (r s : ℝ) (z : V 3) : V 4 := tx s (r • z)

lemma cd_slice (r s : ℝ) (k : ℕ∞ω) : Cd (flat 3) (flat 4) k (slice r s) :=
  cd_flat_iff.mpr ((txCLE 3).contDiff.comp
    ((contDiff_const (c := s)).prodMk ((contDiff_const (c := r)).smul contDiff_id)))

lemma slice_jac (r s : ℝ) (z v : V 3) :
    jac (flat 3) (flat 4) (slice r s) z *ᵥ v = tx 0 (r • v) := by
  have h := (txCLE 3).hasFDerivAt.comp z
    ((hasFDerivAt_const s z).prodMk ((hasFDerivAt_id z).const_smul r))
  rw [jac_flat_mulVec]
  exact DFunLike.congr_fun h.fderiv v

def Angular (z v : V 4) := v 0 = 0 ∧ ang z ⬝ᵥ sp v = 0

abbrev r := 2 - trapX

lemma hr : 0 < r := by norm_num [r, trapX]

variable (t : ℝ) (n : sph 2)

abbrev J := jac (sph 2) (flat 4) (trapSphere t) n

lemma J_mul (u : V 2) :
    J t n *ᵥ u = tx 0 (r • (sph.frame n *ᵥ u)) := by
  change jac (sph 2) (flat 4) (slice r t ∘ sph.incl) n *ᵥ u = _
  rw [jac_comp n (cd_slice r t 1 _) (sph.cd_incl 1 _), ← Matrix.mulVec_mulVec, slice_jac]
  rfl

lemma J_ang {u : V 2} (hu : u ≠ 0) :
    Angular (trapSphere t n) (J t n *ᵥ u) ∧ J t n *ᵥ u ≠ 0 := by
  rw [J_mul]
  refine ⟨⟨rfl, ?_⟩, fun he => hu (sph.frame_injective n ?_)⟩
  · rw [ang_trapSphere, sp_tx, dotProduct_smul, sph.dot_frame, smul_zero]
  · apply_fun sp at he
    rw [sp_tx, sp_zero, smul_eq_zero] at he
    rw [he.resolve_left hr.ne', Matrix.mulVec_zero]

lemma J_range {v : V 4} (h : Angular (trapSphere t n) v) :
    ∃ w, J t n *ᵥ w = v := by
  obtain ⟨ht, hd⟩ := h
  rw [ang_trapSphere] at hd
  obtain ⟨w, hw⟩ := (sph.mem_range_frame n _).mpr hd
  exact ⟨r⁻¹ • w, by rw [J_mul, Matrix.mulVec_smul, smul_inv_smul₀ hr.ne', hw, ← ht, tx_sp]⟩

lemma dot {p v : ℝ → V 3} {a b : V 3} {s : ℝ}
    (ha : HasDerivAt p a s) (hb : HasDerivAt v b s) :
    HasDerivAt (fun t => p t ⬝ᵥ v t) (a ⬝ᵥ v s + p s ⬝ᵥ b) s := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp ha i).mul (hasDerivAt_pi.mp hb i)

lemma sphere_curve {p v : ℝ → V 4} {a : V 4} {s : ℝ}
    (hx : ∀ s, x (p s) = trapX) (ht : ∀ s, p s 0 = t)
    (hp : ∀ s, HasDerivAt p (v s) s) (hv : HasDerivAt v a s) :
    Angular (p s) (a - centripetal (p s) (v s)) := by
  have hl (s) : x (p s) < 2 := by rw [hx]; exact sub_pos.mp hr
  have hd (s) : ang (p s) ⬝ᵥ sp (v s) = 0 := by
    have h := (differentiableAt_x (hl s)).hasFDerivAt.comp_hasDerivAt s (hp s)
    rw [Function.comp_def, funext hx, fderiv_x (hl s)] at h
    exact neg_eq_zero.mp (h.unique (hasDerivAt_const ..))
  constructor
  · have hz (s) : v s 0 = 0 := by
      have h := hasDerivAt_pi.mp (hp s) 0
      rw [funext ht] at h
      exact h.unique (hasDerivAt_const ..)
    have h := hasDerivAt_pi.mp hv 0
    rw [funext hz] at h
    rw [Pi.sub_apply, h.unique (hasDerivAt_const ..), centripetal, tx_zero, sub_zero]
  · have haa : HasDerivAt (fun s => ang (p s)) _ _ :=
      (differentiableAt_ang (hl s)).hasFDerivAt.comp_hasDerivAt s (hp s)
    have hbb : HasDerivAt (fun s => sp (v s)) (sp a) s :=
      (spCLM 3).hasFDerivAt.comp_hasDerivAt _ hv
    have h := dot haa hbb
    rw [funext hd, fderiv_ang (hl s), hd, zero_smul, sub_zero,
      smul_dotProduct, smul_eq_mul] at h
    rw [sp_sub, dotProduct_sub, centripetal, sp_tx, dotProduct_smul,
      ang_dot (hl s), smul_eq_mul]
    linear_combination h.unique (hasDerivAt_const ..)

lemma hessian {F : V 2 → V 4} (hf : ContDiff ℝ 2 F)
    (hx : ∀ y, x (F y) = trapX) (ht : ∀ y, F y 0 = t) (y u : V 2) :
    Angular (F y) (fderiv ℝ (fderiv ℝ F) y u u -
      centripetal (F y) (fderiv ℝ F y u)) := by
  let l (s : ℝ) := y + s • u
  have hl (s : ℝ) : HasDerivAt l u s := by
    simpa [l] using (((hasDerivAt_id' s).smul_const u).const_add y)
  rw [← show l 0 = y by simp [l]]
  refine sphere_curve t (p := F ∘ l) (v := fun s => fderiv ℝ F (l s) u)
    (fun _ => hx _) (fun _ => ht _)
    (fun s => (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (hl s)) ?_
  have hd := (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  simpa using ((hd _).hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const 0 u)

variable {t n}
variable {g : Lor (flat 4)}

lemma bil_second [SecondAPI] (k : V 4)
    (hn : ∀ w, bil (g.mat (trapSphere t n)) k (J t n *ᵥ w) = 0) (u) :
    bil (g.second (sph 2) (trapSphere t) n k) u u =
      let z := trapSphere t n
      let v := J t n *ᵥ u;
      -bil (g.mat z) k (centripetal z v + Coord.christApply g.mat z v v) := by
  let y := (sph 2).chart n n
  let F : V 2 → V 4 := trapSphere t ∘ ((sph 2).chart n).symm
  have hf : ContDiff ℝ 2 F :=
    (cd_flat_iff.mp (cd_slice r t 2)).comp (sph.contDiff_param (sph.side n) 2)
  have hy : F y = trapSphere t n :=
    congrArg (trapSphere t) (((sph 2).chart n).left_inv ((sph 2).mem n))
  have ha := hessian t hf (fun _ => x_trapSphere ..) (fun _ => rfl) y u
  rw [hy] at ha
  obtain ⟨w, hw⟩ := J_range t n ha
  have hb := hn w
  rw [hw, bil_sub_right] at hb
  rw [Lor.second, Mfd.inChart_flat]
  dsimp only
  change bil (Coord.second g.mat F y k) u u = _
  rw [Coord.bil_second _ hf.contDiffAt, hy, show J t n = jacmat F y from rfl,
    jacmat_mulVec, bil_add_right, sub_eq_zero.mp hb, ← bil_add_right]

public lemma trapped [SecondAPI] {U : Set (V 4)} (hm : ∀ n, trapSphere t n ∈ U)
    (hs : ∀ n, Sliced (g.mat (trapSphere t n)))
    (ht : ∀ n v, g.causal (trapSphere t n) v → 0 ≤ v 0)
    (htest : ∀ n, TrapTest g.mat (trapSphere t n)) :
    TrappedSphere g U (trapSphere t) := by
  have hpos (n) : (g.first (sph 2) (trapSphere t) n).PosDef := by
    change (pull (g.mat (trapSphere t n)) (J t n)).PosDef
    refine posDef_iff_bil.mpr ⟨(hs n).isSymm.pull _, fun u hu => ?_⟩
    rw [bil_pull]
    obtain ⟨ha, hn⟩ := J_ang t n hu
    exact (hs n).bil_pos ha.1 hn
  refine ⟨(cd_slice r t 2).comp (sph.cd_incl 2), hm, ?_, hpos, ?_⟩
  · intro n n' h
    apply_fun ang at h
    rw [ang_trapSphere, ang_trapSphere] at h
    exact Subtype.ext h
  · intro n k hc hk he hn
    apply trace_neg (hpos n).inv
    intro u hu
    rw [bil_second k hn]
    obtain ⟨⟨ht', hd⟩, hv⟩ := J_ang t n hu
    exact neg_lt_zero.mpr (htest n _ k ht' hd hv (ht n k hc) he.le hk)

end Trap

public lemma TrapTest.rescale {g g' : V 4 → Mat 4 4} {z} {a : ℝ} (h : TrapTest g z)
    (ha : 0 < a) (he : g' =ᶠ[𝓝 z] a • g) : TrapTest g' z := by
  intro v k ht hd hv kt kc hk
  have e : g' z = a • g z := he.self_of_nhds
  rw [e, smul_bil] at kc ⊢
  rw [Coord.christApply_congr he, Coord.christApply_smul ha.ne']
  exact mul_pos ha (h _ _ ht hd hv kt (le_of_not_gt (fun e => (mul_pos ha e).not_ge kc)) hk)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon
