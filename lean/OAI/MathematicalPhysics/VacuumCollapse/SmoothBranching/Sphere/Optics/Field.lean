module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics.Lyap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus

/-!
# Optical field

Angular phase evolution, using the decreasing shifted radius

  r = x + l² (C + offset)

as a time. Scale as in `Optics.Scale`, and work in a chart with

  τ = -r/h⁴,   v = h⁴ t,   ξ angular stereographic coordinates.

This file builds the scaled metric in these variables, shows convergence to
a product metric and control of the angular field as needed by the Lyapunov
argument. We sample the field at τ = -1. It then derives the differential law
`Dial.SetUp.ray_law` for the angular dynamics in compensation time
`clock = -log r`, with h⁴ = r the running scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Real Ultra Cyl Geometry Steer Bichar
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Chart notation -/

@[expose] public section

abbrev param : V 2 → V 3 := sph.param false
abbrev proj : V 3 → V 2 := sph.proj false

lemma param_cd (k : ℕ∞ω) : ContDiff ℝ k param := sph.contDiff_param _ k

lemma param_unit (ξ : V 2) : rad (param ξ) = 1 :=
  rad_eq_one.mpr (sph.param_unit _ _)

lemma param_diff (ξ : V 2) : DifferentiableAt ℝ param ξ :=
  (param_cd 1).differentiable one_ne_zero _

lemma param_tangent (ξ d : V 2) : param ξ ⬝ᵥ fderiv ℝ param ξ d = 0 := by
  obtain ⟨c, rfl, hc⟩ := exists_curve ξ d
  have h := (param_diff _).hasFDerivAt.comp_hasDerivAt 0 hc
  have p := h.dotProduct h
  simp only [Function.comp_apply, show ∀ ξ, param ξ ⬝ᵥ param ξ = 1 from sph.param_unit _] at p
  rw [dotProduct_comm] at p
  linarith [p.unique (hasDerivAt_const 0 (1 : ℝ))]

lemma outside_open (γ : ℝ) : IsOpen {θ | Outside γ θ} :=
  (isOpen_lt continuous_const (continuous_rad.comp (continuous_id.sub continuous_const))).inter
    (isOpen_lt continuous_const (continuous_rad.comp (continuous_id.add continuous_const)))

lemma denominator {θ : V 3} (ht : rad θ = 1) (hn : θ ≠ Neck.north) :
    sph.denom false θ ≠ 0 := by
  apply (sph.mem_stereo_iff_ne_pole false ⟨θ, rad_eq_one.mp ht⟩).mpr
  intro h
  apply hn
  refine (congr_arg Subtype.val h).trans ?_
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [sph.pole_last]
    rfl
  · rw [sph.pole_castSucc]
    fin_cases j <;> rfl

/-- Last two coordinates (angular components). -/
def ang (z : V 4) : V 2 := sp (sp z)

/-- Component along the expansion clock. -/
def sec (z : V 4) : ℝ := sp z 0

lemma ang_cd (k : ℕ∞ω) : ContDiff ℝ k ang := contDiff_id.sp.sp
lemma sec_cd (k : ℕ∞ω) : ContDiff ℝ k sec := contDiff_pi.mp contDiff_id.sp 0

def point (t v : ℝ) (ξ : V 2) : V 4 := tx t (tx v ξ)

@[simp] lemma point_time (t v : ℝ) (ξ : V 2) : point t v ξ 0 = t := rfl
@[simp] lemma point_sec (t v : ℝ) (ξ : V 2) : sec (point t v ξ) = v := rfl
@[simp] lemma point_ang (t v : ℝ) (ξ : V 2) : ang (point t v ξ) = ξ := by simp [point, ang]

@[simp] lemma point_eq (z : V 4) : point (z 0) (sec z) (ang z) = z := by simp [point, ang, sec]

end

/-! ## Product metrics -/

section Product

def row (q s : ℝ) (ξ : V 2) (a : V 4) : V 4 :=
  let v := sec a + s * a 0
  let w := 2 * q * v - a 0
  point (s * w - v) w (sph.factor ξ ^ 2 • ang a)

def block (q s : ℝ) (ξ : V 2) : Mat 4 4 :=
  Matrix.of fun i => row q s ξ (Pi.single i 1)

variable (q s : ℝ) (ξ : V 2)

def thin (a b : V 4) (q s : ℝ) : ℝ :=
  let v := sec a + s * a 0
  let w := sec b + s * b 0
  2 * q * v * w - v * b 0 - w * a 0

lemma row_dot (a b : V 4) :
    row q s ξ a ⬝ᵥ b = thin a b q s + sph.factor ξ ^ 2 * (ang a ⬝ᵥ ang b) := by
  rw [dotProduct_comm, row, point, Bichar.dot_tx, Bichar.dot_tx, dotProduct_smul, smul_eq_mul,
    dotProduct_comm]
  unfold thin ang sec
  ring

lemma row_symm (a b : V 4) : row q s ξ a ⬝ᵥ b = row q s ξ b ⬝ᵥ a := by
  rw [row_dot, row_dot, dotProduct_comm]
  unfold thin
  ring

lemma block_symm : (block q s ξ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simpa only [block, Matrix.of_apply, dotProduct_single, mul_one] using
    row_symm q s ξ (Pi.single j 1) (Pi.single i 1)

lemma block_bil (a b : V 4) :
    bil (block q s ξ) a b = thin a b q s + sph.factor ξ ^ 2 * (ang a ⬝ᵥ ang b) := by
  have h : (block q s ξ).mulVec b = row q s ξ b := by
    funext i
    change row q s ξ (Pi.single i 1) ⬝ᵥ b = _
    rw [row_symm, dotProduct_single, mul_one]
  rw [bil, h, dotProduct_comm, row_symm, row_dot]

end Product

/-- Open condition ensuring slicing and orientation compatibility. -/
@[expose] public def Bright (g : Mat 4 4) : Prop :=
  (g.IsSymm → Sliced g) ∧ ∃ a : V 4, 0 < a 0 ∧ 0 < sec a ∧ bil g a a < 0

lemma ideal_bright {q : ℝ} (hq : 0 < q) (ξ : V 2) : Bright (block q 0 ξ) := by
  let a := point (q + 1) 1 0
  have ha : bil (block q 0 ξ) a a < 0 := by
    rw [block_bil]
    simp [thin, a]
    linarith
  refine ⟨fun hs => sliced_of_pos hs ha fun v hv hn => ?_,
    a, add_pos hq zero_lt_one, zero_lt_one, ha⟩
  rw [block_bil]
  simp only [thin, hv, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
    mul_assoc, ← sq, ← rad_sq]
  have := sph.factor_pos ξ
  by_cases h : sec v = 0
  · have hh : ang v ≠ 0 := by
      intro e
      apply hn
      rw [← point_eq v, hv, h, e, point]
      simp
    have := rad_pos_iff.mpr hh
    positivity
  · positivity

lemma Bright.eventually {g : Mat 4 4} (h : Bright g) :
    ∀ᶠ x in 𝓝 g, Bright x := by
  obtain ⟨hs, a, ht, hv, ha⟩ := h
  filter_upwards [isOpen_sliced.mem_nhds hs,
    (continuous_id.bil continuous_const continuous_const).continuousAt.eventually
      (gt_mem_nhds ha)] with x hx hx'
  exact ⟨hx, a, ht, hv, hx'⟩

/-! ## The field of a metric -/

@[expose] public def vf (g : ℝ → Met) : Lyap.Field (V 2) := fun p =>
  let z := point (-1) 0 p.2.1
  let k := tx (-1) p.2.2
  (sp (Bichar.vel (g p.1 z) k), sp (force (g p.1) z k))

lemma ray_p (z : V 2) : tx (-1) z ≠ 0 :=
  fun h => (by norm_num : (-1 : ℝ) ≠ 0) (congrFun h 0)

lemma tends_vf {g : Hy (ℝ → Met)} {g₀ : ℝ → Met} {u : ℝ} {ξ : V 2}
    (hg : TendsCAt 3 uf (fun _ y => g y.1 y.2) (fun y => g₀ y.1 y.2) (u, point (-1) 0 ξ))
    (hs : Sliced (g₀ u (point (-1) 0 ξ))) (z : V 2) :
    TendsCAt 2 uf (fun _ => vf g) (vf g₀) (u, ξ, z) := by
  have hc : ContDiff ℝ 2 (fun p : ℝ × V 2 × V 2 =>
      (p.1, -1, tx 0 p.2.1, tx (-1) p.2.2) : _ → ℝ × ℝ × Phase) :=
    contDiff_fst.prodMk (contDiff_const.prodMk
      ((contDiff_const.tx contDiff_snd.fst).prodMk (contDiff_const.tx contDiff_snd.snd)))
  have ht := hc.contDiffAt (x := (u, ξ, z))
  have hv := ht.tendsCAt.andThen (tends_field_param hg hs (ray_p _))
  exact hv.post (contDiff_fst.sp.prodMk contDiff_snd.sp).contDiffAt

structure Form (g : Met) (ξ : V 2) : Prop where
  cd : ContDiffAt ℝ 2 g (point (-1) 0 ξ)
  bright : Bright (g (point (-1) 0 ξ))
  eq : ∃ (q : ℝ → ℝ) (s : ℝ), ∀ᶠ z in 𝓝 (point (-1) 0 ξ), g z = block (q (z 0)) s (ang z)

namespace Form
variable {g : Met} {ξ : V 2} (h : Form g ξ)
include h

lemma reg : Regular g (point (-1) 0 ξ) := by
  obtain ⟨_, _, he⟩ := h.eq
  refine ⟨h.cd, ?_⟩
  filter_upwards [h.cd.continuousAt.eventually h.bright.eventually, he] with z hz hze
  exact hz.1 (by rw [hze]; apply block_symm)

lemma deriv (d : V 2) (a : V 4) :
    bil (fderiv ℝ g (point (-1) 0 ξ) (point 0 0 d)) a a =
      2 * sph.factor ξ * (-(sph.factor ξ ^ 2 * (ξ ⬝ᵥ d))) * (ang a ⬝ᵥ ang a) := by
  obtain ⟨q, s, he⟩ := h.eq
  obtain ⟨c, rfl, hc⟩ := exists_curve ξ d
  have hz := (hasDerivAt_const 0 (-1 : ℝ)).tx ((hasDerivAt_const 0 (0 : ℝ)).tx hc)
  have hg := (h.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hz
  have hb := hg.bil (hasDerivAt_const 0 a) (hasDerivAt_const 0 a)
  simp only [bil_zero_left, bil_zero_right, add_zero, Function.comp_apply] at hb
  have hf := ((sph.differentiableAt_factor _).hasFDerivAt.comp_hasDerivAt 0 hc).pow 2
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, sph.fderiv_factor] at hf
  apply hb.unique
  refine ((hf.mul_const _).const_add (thin a a (q (-1)) s)).congr_of_eventuallyEq ?_
  filter_upwards [hz.continuousAt.eventually he] with t ht
  rw [ht, block_bil, ← point, point_time, point_ang]
  rfl

lemma vel :
    sp (Bichar.vel (g (point (-1) 0 ξ)) (tx (-1) 0)) = 0 := by
  let G := g (point (-1) 0 ξ)
  have hs : Sliced G := h.reg.sliced
  let p := tx (-1) (0 : V 2)
  let d := ang (tang G p)
  have hd : sp (Bichar.vel G p) = d := by simp [d, ang]
  rw [hd]
  obtain ⟨q, s, he⟩ := h.eq
  have w := wav_dot hs (ray_p 0) (point 0 0 d)
  rw [point, dot_tx_zero, sp_wav, dot_tx_zero, sp_tx, zero_dotProduct] at w
  have hw := (mul_eq_zero.mp w.symm).resolve_left (aff_neg hs (ray_p 0)).ne
  have hm : bil G (tang G p) (point 0 0 d) = 0 := hw
  have heq := he.self_of_nhds
  rw [point_ang] at heq
  rw [show bil G = _ from congrArg bil heq, block_bil, thin, point_time, point_sec,
    point_ang] at hm
  simp only [point_time, mul_zero, zero_add, sub_zero, zero_mul] at hm
  exact dotProduct_self_eq_zero.mp
    ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ (sph.factor_pos _).ne'))

end Form

lemma formula {g : ℝ → Met} (p : ℝ × V 2 × V 2) (h : Form (g p.1) p.2.1) :
    (vf g p).2 = ((vf g p).1 ⬝ᵥ (vf g p).1) •
      (-aff (g p.1 (point (-1) 0 p.2.1)) (tx (-1) p.2.2) * sph.factor p.2.1 ^ 3) • p.2.1 := by
  suffices ∀ x y : V 2, (∀ d, x ⬝ᵥ d = y ⬝ᵥ d) → x = y by
    refine this _ _ fun d => ?_
    simp only [vf]
    rw [← dot_tx_zero, h.reg.force (ray_p _), hamVar, ← point, h.deriv,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    simp only [ang, sp_tang]
    ring
  intro x y e
  funext i
  simpa only [dotProduct_single, mul_one] using e (Pi.single i 1)

lemma Form.zero {g : ℝ → Met} {u : ℝ} {ξ : V 2} (h : Form (g u) ξ) :
    vf g (u, ξ, 0) = 0 := by
  have e : (vf g (u, ξ, 0)).1 = 0 := h.vel
  refine Prod.ext e ?_
  rw [formula _ h, e, zero_dotProduct, zero_smul]
  rfl

lemma vanishes {g : ℝ → Met} {u : ℝ} {ξ : V 2}
    (h : ∀ᶠ p in 𝓝 (u, ξ, (0 : V 2)), Form (g p.1) p.2.1)
    (hg : ContDiffAt ℝ 1 (fun p => g p.1 p.2) (u, point (-1) 0 ξ)) :
    vf g (u, ξ, 0) = 0 ∧ fderiv ℝ (fun p => (vf g p).2) (u, ξ, 0) = 0 := by
  let x := (u, ξ, (0 : V 2))
  have he : vf g x = 0 := h.self_of_nhds.zero
  refine ⟨he, ?_⟩
  have hs := h.self_of_nhds.reg.sliced
  have ht : ContDiffAt ℝ 1 (fun p => (g p.1 (point (-1) 0 p.2.1), tx (-1) p.2.2)) x :=
    (hg.comp x (contDiffAt_fst.prodMk (contDiffAt_const.tx
      (contDiffAt_const.tx contDiffAt_snd.fst)))).prodMk (contDiffAt_const.tx contDiffAt_snd.snd)
  have hv0 := (Bichar.cd_vel hs (ray_p 0)).comp x ht
  have hv : ContDiffAt ℝ 1 (fun p => (vf g p).1) x := hv0.sp
  have hm : IsLocalMin (fun p => (vf g p).1 ⬝ᵥ (vf g p).1) x := by
    refine Eventually.of_forall fun p => ?_
    dsimp only
    rw [he, Prod.fst_zero, zero_dotProduct, ← rad_sq]
    positivity
  have ha := (((cd_aff hs (ray_p _)).comp x ht).neg.mul
    (((sph.contDiff_factor 1).contDiffAt.comp x contDiffAt_snd.fst).pow 3)).smul
      (contDiffAt_snd (p := x)).fst
  change fderiv ℝ _ x = _
  rw [(show _ =ᶠ[𝓝 x] _ from h.mono fun p hp => formula p hp).fderiv_eq]
  refine (fderiv_fun_smul ((hv.dotProduct hv).differentiableAt one_ne_zero)
    (ha.differentiableAt one_ne_zero)).trans ?_
  rw [hm.fderiv_eq_zero, he]
  simp

/-! ## The scaled metric -/

@[expose] public section

def abscissa (n : Neck) (C u : ℝ) (z : V 4) : ℝ :=
  (-z 0 - u ^ 4 * C) - u ^ 4 * offset n (param (ang z))

def vector (n : Neck) (u : ℝ) (z a : V 4) : Trip :=
  let d := fderiv ℝ param (ang z) (ang a)
  (-sec a, -a 0 - u ^ 4 * fderiv ℝ (offset n) (param (ang z)) d, d)

lemma vector_tangent (n : Neck) (u : ℝ) (z a : V 4) :
    param (ang z) ⬝ᵥ (vector n u z a).2.2 = 0 := param_tangent _ _

/-- Data of a station. -/
structure Dial where
  n : Neck
  C : ℝ
  b : Batch
  w : V 4

def Mission.d (m : Mission) : Hy Dial := ⟨m.n, m.C, m.b, m.w⟩

def Dial.metric (d : Dial) (h u : ℝ) (z : V 4) : Mat 4 4 :=
  Matrix.of fun i j => d.b.pair d.w h u (param (ang z)) (abscissa d.n d.C u z)
    (vector d.n u z (Pi.single i 1)) (vector d.n u z (Pi.single j 1))

lemma Dial.vertical (d : Dial) (h u s : ℝ) (z : V 4) :
    d.metric h u (z + point 0 s 0) = d.metric h u z := by
  have ha : ang (z + point 0 s 0) = ang z := by simp [ang, point, sp_add]
  simp [metric, abscissa, vector, ha]

end

lemma shift_thin {h : ℝ} (hh : h ≠ 0) (q : ℝ) (a b : V 4) :
    let s := fun x : V 4 => -sec x / h ^ 4 - 0.01 * (h ^ 4 * -x 0)
    2 * q * s a * s b - s a * (h ^ 4 * -b 0) - h ^ 4 * -a 0 * s b =
      thin a b (q / h ^ 8) (-0.01 * h ^ 8) := by
  dsimp only [thin]
  field_simp
  ring

lemma Dial.round (d : Dial) (hd : Double d.b.S) {h : ℝ} (hh : h ≠ 0)
    (z : V 4) (hz : |h ^ 4 * -z 0| < 0.8 * d.b.S.b) :
    d.metric h 0 z = block (d.b.S.qE (h ^ 4 * -z 0) / h ^ 8) (-0.01 * h ^ 8) (ang z) := by
  have hm := hd
  obtain ⟨_, _, hv⟩ := hm
  refine Matrix.ext fun i j => ?_
  rw [metric, Matrix.of_apply,
    d.b.pair_zero hd d.w hh (param_unit _) (vector_tangent ..) (vector_tangent ..),
    leg_eq, leg_eq, show abscissa d.n d.C 0 z = -z 0 by simp [abscissa],
    (roundE hv hz).formula (param_unit _) (vector_tangent ..) (vector_tangent ..),
    ← bil_single (block _ _ _), block_bil]
  simp only [vector, zero_pow (by decide : 4 ≠ 0), zero_mul, sub_zero, param,
    sph.dot_fderiv_param]
  rw [shift_thin hh]

namespace Mission

variable (m : Mission)

public lemma γ_pos : 0 < m.γ :=
  m.valid.radius.1.trans_le m.small

public lemma offset_cd {θ : V 3} (ht : rad θ = 1) :
    ContDiffAt ℝ ∞ (offset m.n) θ :=
  (m.valid.k_cd θ ht).div_const _

public lemma offset_nonneg {θ : V 3} (ht : rad θ = 1) :
    0 ≤ offset m.n θ :=
  div_nonneg (m.valid.k _ ht).1 (mul_nonneg (by norm_num) (curv_pos m.valid.c).le)

def coeff (u t : ℝ) : ℝ :=
  m.n.c * (-t - u ^ 4 * m.C) ^ 2 + (u ^ 4) ^ 2 * (1 + m.w₀ 2)

lemma coeff_pos (u : ℝ) : 0 < m.coeff u (-1) := by
  have := curv_pos m.valid.c
  have hw : 0 < 1 + m.w₀ 2 := by linarith [(abs_le.mp m.safe).1]
  by_cases hu : u = 0
  · simpa [coeff, hu]
  · unfold coeff
    positivity

def limitMetric (u : ℝ) (z : V 4) : Mat 4 4 :=
  block (m.coeff u (z 0)) 0 (ang z)

lemma bright (u : ℝ) (ξ : V 2) :
    Bright (m.limitMetric u (point (-1) 0 ξ)) :=
  ideal_bright (m.coeff_pos u) _

lemma sliced (u : ℝ) (ξ : V 2) :
    Sliced (m.limitMetric u (point (-1) 0 ξ)) :=
  (m.bright u ξ).1 (block_symm ..)

lemma collapse (u : ℝ) (z a b : V 4) (hz : Outside m.γ (param (ang z))) :
    let v := vector m.n u z a
    let w := vector m.n u z b
    profile m.n (m.w₀ 3) (m.w₀ 2) (u ^ 4) (param (ang z)) (abscissa m.n m.C u z)
        v.1 v.2.1 v.2.2 w.1 w.2.1 w.2.2 =
      bil (m.limitMetric u z) a b := by
  simp only [vector, m.full, abscissa]
  rw [m.product.profile (curv_pos m.valid.c) _ _ _ _ _ _ _ (param_unit _) hz
    (param_tangent ..) (param_tangent ..), limitMetric, block_bil]
  unfold param thin coeff
  rw [sph.dot_fderiv_param]
  ring

lemma direction_cd (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : ℝ × V 4 => param (ang p.2)) :=
  (param_cd k).comp ((ang_cd k).comp contDiff_snd)

lemma abscissa_cd (p : ℝ × V 4) :
    ContDiffAt ℝ ∞ (fun p => abscissa m.n m.C p.1 p.2) p :=
  ((contDiffAt_pi.mp contDiffAt_snd 0).neg.sub
    ((contDiffAt_fst.pow 4).mul contDiffAt_const)).sub
      ((contDiffAt_fst.pow 4).mul
        ((m.offset_cd (param_unit _)).fun_comp p (direction_cd ∞).contDiffAt))

lemma vector_cd (p : ℝ × V 4) (a : V 4) :
    ContDiffAt ℝ ∞ (fun p => vector m.n p.1 p.2 a) p := by
  have hξ := ((ang_cd ∞).comp (contDiff_snd (E := ℝ))).contDiffAt (x := p)
  have hd := (((param_cd ∞).contDiffAt.fderiv_right (by decide)).comp p hξ).clm_apply
    (contDiffAt_const (c := ang a))
  have ho := (((m.offset_cd (param_unit _)).fderiv_right (by decide)).comp p
    (direction_cd ∞).contDiffAt).clm_apply hd
  exact contDiffAt_const.prodMk ((contDiffAt_const.sub ((contDiffAt_fst.pow 4).mul ho)).prodMk hd)

lemma scaled {p : ℝ × V 4} {h : Hy ℝ} (hh : Near (𝓝 0) h)
    (hp : Outside m.γ (param (ang p.2))) :
    TendsCAt 3 uf (fun _ y => m.d.metric h y.1 y.2) (fun y => m.limitMetric y.1 y.2) p := by
  apply TendsCAt.pi
  intro i
  apply TendsCAt.pi
  intro j
  have hk : ((3 : ℕ) : ℕ∞ω) ≤ ∞ := by decide
  have ht := m.focus.scale (k := 3) (p := p) (by omega) hh
    (tendsCAt_fixed (c := (0 : ℝ))) (Tune.frozen _ m.near m.mem)
    tendsCAt_fst (direction_cd _).contDiffAt.tendsCAt
    ((m.abscissa_cd p).of_le hk).tendsCAt
    ((m.vector_cd p (Pi.single i 1)).of_le hk).tendsCAt
    ((m.vector_cd p (Pi.single j 1)).of_le hk).tendsCAt
    (Eventually.of_forall fun _ => ⟨param_unit _, vector_tangent .., vector_tangent ..⟩)
  refine ht.congr (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [(direction_cd 0).continuous.continuousAt.eventually
    ((outside_open _).mem_nhds hp)] with _ hx
  rw [m.collapse _ _ _ _ hx, bil_single]

@[expose] public def zone : Set (V 2) := {ξ | Outside m.γ (param ξ)}

lemma open_zone : IsOpen m.zone :=
  (outside_open m.γ).preimage (param_cd 0).continuous

lemma scale_now {h : Hy ℝ} (hh : Near (𝓝 0) h) {ξ : V 2} (hξ : ξ ∈ m.zone) (u : ℝ) :
    TendsCAt 3 uf (fun _ y => m.d.metric h y.1 y.2)
      (fun y => m.limitMetric y.1 y.2) (u, point (-1) 0 ξ) := by
  apply m.scaled hh
  rwa [point_ang]

lemma point_near {ξ : V 2} {y : Hy (V 2)} (hy : Near (𝓝 ξ) y) :
    Near (𝓝 (point (-1) 0 ξ)) (point (-1) 0 y) :=
  hy.map (continuous_const.tx (continuous_const.tx continuous_id)).continuousAt

public lemma scale_bright {h : Hy ℝ} (hh : Near (𝓝 0) h) {ξ : V 2} (hξ : ξ ∈ m.zone)
    {y : Hy (V 2)} (hy : Near (𝓝 ξ) y) {v : Hy ℝ} {u : ℝ} (hu : Near (𝓝 u) v) :
    Ev (Bright (m.d.metric h v (point (-1) 0 y))) :=
  ((m.scale_now hh hξ u).near (hu.prodMk (point_near hy))).ev (m.bright u ξ).eventually

lemma form {ξ : V 2} (hξ : ξ ∈ m.zone) (u : ℝ) :
    Form (m.limitMetric u) ξ :=
  ⟨((m.scale_now (.const _) hξ u).contDiffAt.of_le (by decide)).comp _
    (contDiffAt_const.prodMk contDiffAt_id),
    m.bright u ξ, _, _, Eventually.of_forall fun _ => rfl⟩

lemma scale_form {h : Hy ℝ} (hh : Near (𝓝 0) h) (hn : Ev (h ≠ 0))
    {ξ : V 2} (hξ : ξ ∈ m.zone) {y : Hy (V 2)} (hy : Near (𝓝 ξ) y) :
    Ev (Form (m.d.metric h 0) y) := by
  have hc := (m.scale_now hh hξ 0).ev_contDiffAt ((Near.const _).prodMk (point_near hy)) (by decide)
  have hs : Ev (|h ^ 4| < 0.8 * m.d.b.S.b) :=
    (hh.pow 4).tendsto.abs.eventually_lt (m.focus.b_near.tendsto.const_mul _)
      (by norm_num; exact m.focus.double₀.dry.b_pos)
  filter_upwards [hc, m.scale_bright hh hξ hy (.const 0), hn, hs, m.focus.double]
    with _ hc hb hh hs hd
  refine ⟨(hc.of_le (by decide)).comp _ (contDiffAt_const.prodMk contDiffAt_id),
    hb, (fun t => m.d.b.S.qE (h ^ 4 * -t) / h ^ 8), -0.01 * h ^ 8, ?_⟩
  have hz : Continuous (fun z : V 4 => |h ^ 4 * -z 0|) := by fun_prop
  have hy : |h ^ 4 * -point (-1) 0 y 0| < 0.8 * m.d.b.S.b := by simpa using hs
  filter_upwards [hz.continuousAt.eventually (gt_mem_nhds hy)] with z hz
  exact m.d.round hd hh z hz

/-- The limiting angular field. -/
public def field : Lyap.Field (V 2) :=
  vf m.limitMetric

public lemma shape {s : Hy (Set ℝ)} {h : Hy (ℝ → ℝ)}
    (hh : ∀ t : Hy ℝ, Ev (t ∈ s) → Near (𝓝 0) (h t))
    (hn : ∀ t : Hy ℝ, Ev (t ∈ s) → Ev (h t ≠ 0)) :
    Lyap.Shape 2 (fun t => vf (m.d.metric (h t))) m.field s m.zone where
  isOpen := m.open_zone
  tends {ξ u} hξ _ _ ht := tends_vf (m.scale_now (hh _ ht) hξ u) (m.sliced ..) _
  vanishes {ξ u} hξ _ := by
    have hc := (m.scale_now (.const _) hξ u).contDiffAt
    refine Optics.vanishes ?_ (hc.of_le (by decide))
    filter_upwards [continuous_snd.fst.continuousAt (m.open_zone.mem_nhds hξ)] with _ hy using
      m.form hy _
  exactZero {ξ} hξ {t} ht {y} hy := by
    filter_upwards [m.scale_form (hh t ht) (hn t ht) hξ hy] with _ hp using hp.zero

end Mission

/-! ## Physical variables -/

@[expose] public section

def radius (y : V 4) : ℝ := rad (sp (toE y))
def aim (y : V 4) : V 3 := dir (sp y)
def stereo (y : V 4) : V 2 := proj (aim y)
def belt : Set ℝ := Ioo 0.15 0.19

lemma belt_pos {r} (h : r ∈ belt) : 0 < r := lt_trans (by norm_num) h.1

def InBelt (y : V 4) : Prop := y ∈ domI ∧ radius y ∈ belt
def OnChart (y : V 4) : Prop := InBelt y ∧ aim y ≠ Neck.north

def size (t r : ℝ) : ℝ := exp t * (exp (-(100 * log (8 * r))) * r)

lemma belt_eq (t : ℝ) {r : ℝ} (h : r ∈ belt) {θ : V 3} (ht : rad θ = 1) :
    ofE (tx t (r • θ)) = tx (exp t) (size t r • θ) := by
  have he : rad (r • θ) = r := by rw [rad_smul, abs_of_pos (belt_pos h), ht, mul_one]
  have hr : World.radiusAt (1 / 2) ≤ rad (sp (tx t (r • θ))) := by
    rw [sp_tx, he]
    exact radiusAt_half.le.trans (le_trans (by norm_num) h.1.le)
  rw [← tx_sp (ofE _), ofE_time hr, ofE_tx _ (by rw [he]; linarith [h.1]), sp_ofD,
    sp_tx, tx_zero, tx_zero, toDisk, rI, he, smul_smul _ r, smul_smul, size]

lemma size_pos (t : ℝ) {r : ℝ} (h : r ∈ belt) : 0 < size t r := by
  unfold size
  have := belt_pos h
  positivity

namespace InBelt
variable {y : V 4} (hb : InBelt y)
include hb

lemma pos : 0 < rad (sp (toE y)) := belt_pos hb.2
lemma chart_ne : sp (toE y) ≠ 0 := rad_pos_iff.mp hb.pos

lemma eq :
    tx (exp (toE y 0)) (size (toE y 0) (radius y) • dir (sp (toE y))) = y := by
  rw [← belt_eq _ hb.2 (rad_dir hb.chart_ne), radius, rad_smul_dir, tx_sp, ofE_toE hb.1]

lemma sp_ne : sp y ≠ 0 := by
  nth_rw 1 [← hb.eq]
  refine rad_pos_iff.mp ?_
  rw [sp_tx, rad_smul, rad_dir hb.chart_ne, mul_one, abs_of_pos (size_pos _ hb.2)]
  exact size_pos _ hb.2

lemma aim_unit : rad (aim y) = 1 := rad_dir hb.sp_ne

lemma aim_eq : aim y = dir (sp (toE y)) := by
  nth_rw 1 [← hb.eq]
  rw [aim, sp_tx, dir_smul (size_pos _ hb.2), dir_eq (rad_dir hb.chart_ne)]

lemma chart_eq :
    tx (toE y 0) (radius y • aim y) = toE y := by
  rw [hb.aim_eq, radius, rad_smul_dir, tx_sp]

lemma radius_cd : ContDiffAt ℝ ∞ radius y :=
  (contDiffAt_rad hb.chart_ne).comp y (contDiffAt_toE hb.1).sp

lemma aim_cd : ContDiffAt ℝ ∞ aim y :=
  (contDiffAt_dir hb.sp_ne).comp y contDiffAt_id.sp

end InBelt

lemma OnChart.denom {y : V 4} (h : OnChart y) : sph.denom false (aim y) ≠ 0 :=
  denominator h.1.aim_unit h.2

lemma OnChart.eq {y : V 4} (h : OnChart y) : param (stereo y) = aim y :=
  sph.param_proj _ (rad_eq_one.mp h.1.aim_unit) h.denom

lemma OnChart.cd {y : V 4} (h : OnChart y) : ContDiffAt ℝ ∞ stereo y :=
  (sph.contDiffAt_proj _ _ h.denom).comp y h.1.aim_cd

namespace Dial

variable (d : Dial)

def g := d.b.g d.w
def meter := meterE d.b.S

structure SetUp : Prop where
  cd {θ : V 3} (ht : rad θ = 1) : ContDiffAt ℝ ∞ (offset d.n) θ
  double : Double d.b.S
  station : d.b.Station d.w
  pos : 0 < d.b.l
  live : Live d.g

def r (y : V 4) : ℝ :=
  d.meter.toX (radius y) + d.b.l ^ 2 * (d.C + offset d.n (aim y))

def clock (y : V 4) : ℝ := -log (d.r y)

lemma SetUp.r_cd {d : Dial} (hd : d.SetUp) {y : V 4} (hb : InBelt y) :
    ContDiffAt ℝ ∞ d.r y :=
  (contDiffAt_const.add (contDiffAt_const.mul (hb.radius_cd.sub contDiffAt_const))).add
    (contDiffAt_const.mul (contDiffAt_const.add ((hd.cd hb.aim_unit).comp y hb.aim_cd)))

def blend (h : ℝ) := √d.b.l / h

def energy (y : V 4) (p : V 3) : ℝ := -(wav (met d.g y) p ⬝ᵥ y)

/-- Angular momenta and a correction, unnormalized. -/
def cargo (y : V 4) (p : V 3) : V 3 × ℝ :=
  (crossProduct (sp y) p,
    (p ⬝ᵥ sp y) * (99 / radius y * (d.b.l ^ 2 / d.meter.gain)))

def loadFor (n : Neck) (ξ : V 2) (k : V 3 × ℝ) : V 2 :=
  fun i =>
    let v := fderiv ℝ param ξ (Pi.single i 1)
    k.1 ⬝ᵥ crossProduct (param ξ) v + k.2 * fderiv ℝ (offset n) (param ξ) v

/-- The angular covector (at fixed shifted radius) in chart coordinates. -/
def load (y : V 4) (p : V 3) : V 2 :=
  loadFor d.n (stereo y) (d.cargo y p)

end Dial
end

/-! ## Conformal chart -/

namespace Dial
variable (d : Dial)

def x (h : ℝ) (z : V 4) := h ^ 4 * abscissa d.n d.C (d.blend h) z
def Y (h : ℝ) (z : V 4) := d.meter.toR (d.x h z)
def T (h : ℝ) (z : V 4) := sec z / h ^ 4
def eChart (h : ℝ) (z : V 4) := tx (T h z) (d.Y h z • param (ang z))

def chart (h : ℝ) : Change where
  f := ofE ∘ d.eChart h
  w z := exp (-T h z) * √((d.meter.N (d.x h z))⁻¹)
  σ := 1

def coords (h : ℝ) (y : V 4) :=
  point (-(d.r y / h ^ 4)) (h ^ 4 * toE y 0) (stereo y)

namespace SetUp
variable {d} (hd : d.SetUp)
include hd

lemma x_cd (h : ℝ) : ContDiff ℝ ∞ (d.x h) := by
  have hp : ContDiff ℝ ∞ (fun z => param (ang z)) := (param_cd ∞).comp (ang_cd ∞)
  have ho : ContDiff ℝ ∞ (fun z => offset d.n (param (ang z))) :=
    contDiff_iff_contDiffAt.mpr fun z => (hd.cd (param_unit _)).fun_comp z hp.contDiffAt
  exact contDiff_const.mul
    (((contDiff_apply ℝ ℝ 0).neg.sub contDiff_const).sub (contDiff_const.mul ho))

lemma Y_cd (h : ℝ) : ContDiff ℝ ∞ (d.Y h) :=
  contDiff_const.add (((hd.x_cd h).sub contDiff_const).div_const _)

lemma e_cd (h : ℝ) : ContDiff ℝ ∞ (d.eChart h) :=
  ((sec_cd ∞).div_const _).tx ((hd.Y_cd h).smul ((param_cd ∞).comp (ang_cd ∞)))

lemma chart_cd (h : ℝ) : ContDiff ℝ ∞ (d.chart h).f := contDiff_ofE.comp (hd.e_cd h)

lemma coords_cd (h : ℝ) {y : V 4} (hy : OnChart y) :
    ContDiffAt ℝ ∞ (d.coords h) y :=
  ((hd.r_cd hy.1).div_const _).neg.tx
    ((contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_toE hy.1.1) 0)).tx hy.cd)

lemma gain : d.meter.gain ≠ 0 := hd.double.gain_neg.ne

lemma back_x (x : ℝ) : d.meter.toX (d.meter.toR x) = x := by
  rw [Meter.toX, Meter.toR, add_sub_cancel_left, mul_div_cancel₀ _ hd.gain, add_sub_cancel]

lemma back_r (r : ℝ) : d.meter.toR (d.meter.toX r) = r := by
  rw [Meter.toR, Meter.toX, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.gain, add_sub_cancel]

variable {h : ℝ} (hh : 0 < h)

include hh

lemma blend4 : h ^ 4 * (d.blend h) ^ 4 = d.b.l ^ 2 := by
  rw [← mul_pow, blend, mul_div_cancel₀ _ hh.ne']
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt hd.pos.le]

lemma x_eq (z : V 4) :
    d.x h z = -(h ^ 4 * z 0) - d.b.l ^ 2 * (d.C + offset d.n (param (ang z))) := by
  rw [x, abscissa, ← hd.blend4 hh]
  ring

lemma y_coords {y : V 4} (hy : OnChart y) : d.Y h (d.coords h y) = radius y := by
  rw [Y, hd.x_eq hh, coords, point_time, point_ang, mul_neg,
    mul_div_cancel₀ _ (pow_ne_zero _ hh.ne'), neg_neg, hy.eq, r,
    add_sub_cancel_right, hd.back_r]

lemma right {y : V 4} (hy : OnChart y) : (d.chart h).f (d.coords h y) = y := by
  change ofE (d.eChart _ _) = _
  rw [eChart, hd.y_coords hh hy, T, coords, point_sec, point_ang,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hh.ne'), hy.eq, hy.1.chart_eq, ofE_toE hy.1.1]

variable {z : V 4} (hz : d.Y h z ∈ belt)
include hz

omit hd hh
omit hz in
lemma toE_chart (d : Dial) (h : ℝ) (z : V 4) : toE ((d.chart h).f z) = d.eChart h z := toE_ofE _

lemma chart_eq :
    (d.chart h).f z =
      tx (exp (T h z)) (size (T h z) (d.Y h z) • param (ang z)) :=
  belt_eq _ hz (param_unit _)

lemma radius_chart : radius ((d.chart h).f z) = d.Y h z := by
  rw [radius, toE_chart, eChart, sp_tx, rad_smul, param_unit, mul_one,
    abs_of_pos (belt_pos hz)]

lemma aim_chart : aim ((d.chart h).f z) = param (ang z) := by
  rw [aim, chart_eq hz, sp_tx, dir_smul (size_pos _ hz), dir_eq (param_unit _)]

lemma stereo_chart : stereo ((d.chart h).f z) = ang z := by
  rw [stereo, aim_chart hz]
  exact sph.proj_param _ _

include hd

lemma belt_near : ∀ᶠ u in 𝓝 z, d.Y h u ∈ belt :=
  (hd.Y_cd h).continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hz)

include hh

lemma left : d.coords h ((d.chart h).f z) = z := by
  rw [coords, r, radius_chart hz, aim_chart hz, stereo_chart hz, toE_chart,
    Y, hd.back_x, hd.x_eq hh, sub_add_cancel, neg_div, neg_neg,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hh.ne'), eChart, tx_zero, T,
    mul_div_cancel₀ _ (pow_ne_zero _ hh.ne'), point_eq]

end SetUp

def turn (z a : V 4) : V 3 :=
  fderiv ℝ param (ang z) (ang a)

def step (h : ℝ) (z a : V 4) : ℝ :=
  d.meter.gain⁻¹ * (h ^ 4 * (vector d.n (d.blend h) z a).2.1)

lemma size_deriv {t r : ℝ → ℝ} {x a b : ℝ}
    (ht : HasDerivAt t a x) (hr : HasDerivAt r b x) (hp : 0 < r x) :
    HasDerivAt (fun y => size (t y) (r y))
      ((a - 99 / r x * b) * size (t x) (r x)) x := by
  have hl := (hr.const_mul 8).log (by dsimp; positivity)
  have he := (hl.const_mul 100).neg.exp
  refine (ht.exp.mul (he.mul hr)).congr_deriv ?_
  dsimp [size]
  field_simp
  ring

namespace SetUp
section
variable {d} (hd : d.SetUp) {h : ℝ}
  {c : ℝ → V 4} {a : V 4} (hc : HasDerivAt c a 0)

include hc

lemma turn_deriv :
    HasDerivAt (fun y => param (ang (c y))) (turn (c 0) a) 0 :=
  (param_diff _).hasFDerivAt.comp_hasDerivAt 0 hc.sp.sp

lemma T_deriv :
    HasDerivAt (fun y => T h (c y)) (sec a / h ^ 4) 0 :=
  (hasDerivAt_pi.mp hc.sp 0).div_const _

include hd

lemma Y_deriv :
    HasDerivAt (fun y => d.Y h (c y)) (d.step h (c 0) a) 0 := by
  have ho := ((hd.cd (param_unit _)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    0 (turn_deriv hc)
  rw [step, ← div_eq_inv_mul]
  exact (((((hasDerivAt_pi.mp hc 0).neg.sub_const _).sub (ho.const_mul _)).const_mul
    _ |>.sub_const _).div_const _).const_add _

end

variable {d} (hd : d.SetUp) {h : ℝ}
include hd

lemma e_jac (z a : V 4) :
    fderiv ℝ (d.eChart h) z a =
      leg d.b.S h (param (ang z)) (abscissa d.n d.C (d.blend h) z)
        (vector d.n (d.blend h) z a) := by
  obtain ⟨c, rfl, hc⟩ := exists_curve z a
  refine (((hd.e_cd h).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0 hc).unique ?_
  rw [leg]
  simp only [vector, neg_div, neg_neg]
  exact (T_deriv hc).tx ((hd.Y_deriv hc).smul (turn_deriv hc))

open scoped _root_.Matrix

variable {z : V 4} (hz : d.Y h z ∈ belt)
include hz

lemma jac (a : V 4) :
    (d.chart h).jac z *ᵥ a =
      let S := size (T h z) (d.Y h z)
      let t := sec a / h ^ 4
      tx (exp (T h z) * t)
        (S • turn z a + ((t - 99 / d.Y h z * d.step h z a) * S) • param (ang z)) := by
  obtain ⟨c, rfl, hc⟩ := exists_curve z a
  rw [Change.jac, jacmat_mulVec]
  refine (((hd.chart_cd h).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0 hc).unique ?_
  have hs := size_deriv (T_deriv hc) (hd.Y_deriv hc) (belt_pos hz) (t := fun y => T h (c y))
  refine ((T_deriv hc).exp.tx (hs.smul (turn_deriv hc))).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually (hd.belt_near hz)] with x hx
  exact chart_eq hx

lemma jac_vert :
    (d.chart h).jac z *ᵥ point 0 1 0 = (h ^ 4)⁻¹ • (d.chart h).f z := by
  rw [hd.jac hz, chart_eq hz]
  simp [step, vector, turn, smul_smul, ← tx_smul, mul_comm (exp _)]

omit hd hz in
lemma back_dot (p : V 3) (v : ℝ) (w : V 2) :
    (d.chart h).back (met d.g) z p ⬝ᵥ tx v w =
      wav (met d.g ((d.chart h).f z)) p ⬝ᵥ (d.chart h).jac z *ᵥ point 0 v w := by
  rw [Change.back, ← dot_tx_zero, show (d.chart h).σ = 1 from rfl, one_smul,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, point]

lemma back_energy (p : V 3) :
    (d.chart h).back (met d.g) z p 0 = -d.energy ((d.chart h).f z) p / h ^ 4 := by
  have e := back_dot (d := d) (h := h) (z := z) p 1 0
  rw [Bichar.dot_tx, mul_one, dotProduct_zero, add_zero, hd.jac_vert hz, dotProduct_smul,
    smul_eq_mul, ← div_eq_inv_mul] at e
  rw [e, energy, neg_neg]

lemma back_load (hh : 0 < h) (p : V 3) :
    sp ((d.chart h).back (met d.g) z p) = d.load ((d.chart h).f z) p := by
  funext i
  have e := back_dot (d := d) (h := h) (z := z) p 0 (Pi.single i 1)
  rw [dot_tx_zero, dotProduct_single, mul_one] at e
  rw [e, hd.jac hz]
  simp only [step, vector, turn, point_sec, point_ang, point_time, zero_div, mul_zero, neg_zero,
    zero_sub]
  rw [dot_tx_zero, sp_wav, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp only [load, loadFor, cargo, stereo_chart hz, radius_chart hz]
  rw [cross_dot_cross, chart_eq hz, sp_tx, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    param_tangent, rad_eq_one.mp (param_unit _), ← hd.blend4 hh]
  simp only [smul_eq_mul]
  ring

lemma normal : 0 < d.meter.N (d.x h z) ∧ ContDiffAt ℝ 2 d.meter.N (d.x h z) := by
  have he := hd.back_x (d.x h z)
  change d.meter.x0 + d.meter.gain * (d.Y h z - d.meter.r0) = _ at he
  have hx : d.x h z < d.b.S.Y - d.b.S.c := by
    apply lt_trans _ hd.double.dry.length_large
    rw [← he]
    change 0 + (-35 * d.b.S.b) * (_ - 0.17) < _
    nlinarith [hz.1, hd.double.dry.b_pos, hd.double.dry.b_lt]
  obtain ⟨_, k, hv⟩ := hd.double
  refine ⟨hv.bE_pos hx, (hv.bE_cd hx).of_le ?_⟩
  exact_mod_cast Nat.le_add_left 2 k

lemma weight :
    0 < (d.chart h).w z ∧ ContDiffAt ℝ 2 (d.chart h).w z := by
  obtain ⟨hp, hc⟩ := hd.normal hz
  exact ⟨mul_pos (exp_pos _) (sqrt_pos_of_pos (inv_pos.mpr hp)),
    ((((sec_cd 2).div_const _).neg).exp.contDiffAt).mul
      (((hc.comp z ((hd.x_cd h).of_le (by decide)).contDiffAt).inv hp.ne').sqrt
        (inv_ne_zero hp.ne'))⟩

omit hz in
lemma frame_eq (a : V 4) :
    (d.chart h).frame z *ᵥ a =
      √((d.meter.N (d.x h z))⁻¹) •
        frame .e (d.eChart h z) *ᵥ fderiv ℝ (d.eChart h) z a := by
  simp only [Change.frame, Change.jac, chart]
  rw [jacmat_comp (contDiff_ofE.differentiable (by decide) _)
      ((hd.e_cd h).differentiable (by decide) _),
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, jacmat_mulVec (d.eChart h), frame,
    Matrix.smul_mulVec, smul_smul, mul_comm (exp _), scaleLog,
    show Ch.e.sgn = 1 from rfl, one_mul]
  rfl

lemma pull_bil (a b : V 4) :
    bil ((d.chart h).metric (met d.g) z) a b =
      (d.meter.N (d.x h z))⁻¹ * bil (ge d.g (d.eChart h z))
        (fderiv ℝ (d.eChart h) z a) (fderiv ℝ (d.eChart h) z b) := by
  rw [Change.metric, bil_pull, hd.frame_eq, hd.frame_eq, bil_smul_left, bil_smul_right,
    ← mul_assoc, mul_self_sqrt (inv_pos.mpr (hd.normal hz).1).le, ge, back, bil_pull]
  rfl

variable (hh : 0 < h)
include hh

lemma pull_metric :
    d.metric h (d.blend h) z = (d.chart h).metric (met d.g) z := by
  refine Matrix.ext fun i j => ?_
  rw [← bil_single ((d.chart h).metric (met d.g) z), hd.pull_bil hz, hd.e_jac,
    hd.e_jac, metric, Matrix.of_apply]
  have he : h * d.blend h = √d.b.l := mul_div_cancel₀ _ hh.ne'
  rw [Batch.pair_actual hd.station hd.pos hh.ne' he (param_unit _)
      (vector_tangent ..) (vector_tangent ..), Meter.G, smul_bil, eChart]
  have hc : Render.IsCSS d.g := hd.station.css
  rw [ge_atTime hc (T h z)]
  rfl

lemma change [ChangeAPI] (hb : Bright (d.metric h (d.blend h) z)) :
    (d.chart h).At (d.metric h (d.blend h)) (met d.g) z := by
  have he := hd.pull_metric hz hh
  rw [he] at hb
  have ht := hd.live ((d.chart h).f z) (ofE_ne _)
  have w := hd.weight hz
  have hp : (d.chart h).Positive ((d.chart h).metric (met d.g)) z := by
    obtain ⟨a, ha, hs, hb⟩ := hb.2
    refine ⟨a, ⟨hb, ha⟩, ?_⟩
    rw [show (d.chart h).σ = 1 from rfl, one_mul, hd.jac hz]
    exact mul_pos (exp_pos _) (div_pos hs (by positivity))
  have hr : (d.chart h).Ready (met d.g) z :=
    ⟨ht, ((hd.chart_cd h).of_le (by decide)).contDiffAt, w.2, w.1, one_pow _,
      hb.1 (ht.sliced.isSymm.pull _), hp⟩
  have he' : d.metric h (d.blend h) =ᶠ[𝓝 z] (d.chart h).metric (met d.g) :=
    (hd.belt_near hz).mono fun _ hz => hd.pull_metric hz hh
  exact { hr.toAt with
    source := hr.toAt.source.congr he'
    eqn := he'
    positive := by rwa [Change.Positive, he] }

end SetUp
end Dial

/-! ## Ray equation in the moving scale -/

@[expose] public section

def root (s : ℝ) := exp (-s / 4)

namespace Dial

variable (d : Dial)

def knob (s : ℝ) := d.blend (root s)
def law (s : ℝ) := vf (d.metric (root s))

def zLoad (y : V 4) (p : V 3) : V 2 :=
  (d.r y / d.energy y p) • d.load y p

/-- Point at which we can use the ray equation. -/
structure Lit (y : V 4) : Prop where
  chart : OnChart y
  pos : 0 < d.r y
  bright : Bright (d.metric (root (d.clock y)) (d.knob (d.clock y)) (point (-1) 0 (stereo y)))

/-- Functions along a ray (clock s, angle ξ, similarity energy ν, and
normalized angular covector ζ), parametrized by physical time. -/
def LawAt (s : ℝ → ℝ) (ξ : ℝ → V 2) (ν : ℝ → ℝ) (ζ : ℝ → V 2) (t : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ HasDerivAt s a t ∧ HasDerivAt ν 0 t ∧
    (0 < ν t →
      let F := d.law (s t) (d.knob (s t), ξ t, ζ t)
      HasDerivAt ξ (a • F.1) t ∧ HasDerivAt ζ (a • (F.2 - ζ t)) t)

lemma root_eq {d : Dial} {y : V 4} (hy : 0 < d.r y) :
    root (d.clock y) ^ 4 = d.r y := by
  rw [root, ← exp_nat_mul, clock, neg_neg,
    show ↑(4 : ℕ) * (log (d.r y) / 4) = log (d.r y) by push_cast; ring, exp_log hy]

end Dial
end

/-- The phase in a *fixed* chart; parameter not necessarily chart time. -/
def moving (g : Met) (z : ℝ → V 4) (p : ℝ → V 3) (t : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ HasDerivAt (fun r => z r 0) a t ∧
    HasDerivAt (fun r => sp (z r)) (a • Bichar.vel (g (z t)) (p t)) t ∧
    HasDerivAt p (a • force g (z t) (p t)) t

lemma moving.congr {g : Met} {z : ℝ → V 4} {p p' : ℝ → V 3} {t : ℝ}
    (h : moving g z p t) (he : p' =ᶠ[𝓝 t] p) : moving g z p' t := by
  obtain ⟨a, ha, hb, hc, hd⟩ := h
  rw [moving, he.self_of_nhds]
  exact ⟨a, ha, hb, hc, hd.congr_of_eventuallyEq he⟩

lemma chart_moving [ChangeAPI] {g h : Met} {q t : ℝ} {e : Phase} {c : Change}
    (hr : Lives g q e t)
    (hc : c.At g h (tx t (ray g q e t).1)) (hs : c.σ = 1) :
    moving h (fun u => c.f (tx u (ray g q e u).1))
      (fun u => c.push g (tx u (ray g q e u).1) (ray g q e u).2) t := by
  let y (u) := tx u (ray g q e u).1
  let z (u) := c.f (y u)
  let b (u) := z u 0
  let f (u) := c.phase g u (ray g q e u)
  let v := tang (g (y t)) (ray g q e t).2
  let a := fderiv ℝ c.f (y t) v 0
  have db : HasDerivAt b a t := hasDerivAt_pi.mp
    ((hc.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hr.base_deriv) 0
  have ha := hc.oriented (tang_null hc.source.sliced hr.finish.2).le (by simp [tang])
  rw [hs, one_mul, Change.jac, jacmat_mulVec] at ha
  obtain ⟨U, hU, ho, hm⟩ := mem_nhds_iff.mp hc.eventually
  have h0 := through_refl hr.finish hm
  have hg : ray h (b t) (f t) ∘ b =ᶠ[𝓝 t] f := by
    filter_upwards [
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).eventually
        (h0.eventually ho)] with u hu
    have hru : Lives g q e u := hr.trans hu.lives
    have eq := hu.ray_map (fun _ hx => hU hx)
    rw [id_eq, hr.comp hru] at eq
    exact eq
  have hf := (h0.map (fun _ hx => hU hx)).lives
  rw [ray_self] at hf
  change Lives h (b t) (f t) (b t) at hf
  have hd := hf.deriv
  rw [ray_self, field] at hd
  rw [show tx (b t) (f t).1 = z t from tx_sp _] at hd
  have kd := (hd.scomp t db).congr_of_eventuallyEq hg.symm
  exact ⟨a, ha, db, kd.fst, kd.snd⟩

public lemma OnChart.eventually {y : V 4} (hy : OnChart y) : ∀ᶠ x in 𝓝 y, OnChart x := by
  filter_upwards [isOpen_domI.mem_nhds hy.1.1,
    hy.1.radius_cd.continuousAt.eventually (isOpen_Ioo.mem_nhds hy.1.2),
    hy.1.aim_cd.continuousAt.eventually (eventually_ne_nhds hy.2)] with _ h h' h''
  exact ⟨⟨h, h'⟩, h''⟩

namespace Dial

def actual (d : Dial) (h : ℝ) := d.metric h (d.blend h)

def momentum (d : Dial) (h : ℝ) (y : V 4) (p : V 3) :=
  tx (-d.energy y p / h ^ 4) (d.load y p)

def inverse (d : Dial) (h : ℝ) := (d.chart h).inverse (d.coords h)

lemma SetUp.inv [ChangeAPI] {d : Dial} (hd : d.SetUp)
    {h : ℝ} (hh : 0 < h) {y : V 4} (hy : OnChart y)
    (hc : (d.chart h).At (d.actual h) (met d.g) (d.coords h y)) :
    (d.inverse h).At (met d.g) (d.actual h) y ∧
    (d.inverse h).push (met d.g) y = d.momentum h y := by
  have hright := hd.right hh hy
  have hz : d.Y h (d.coords h y) ∈ belt := by rw [hd.y_coords hh hy]; exact hy.1.2
  have hi : ContDiffAt ℝ 2 (d.coords h) ((d.chart h).f (d.coords h y)) := by
    rw [hright]
    exact (hd.coords_cd h hy).of_le (by decide)
  have hl := (hd.belt_near hz).mono fun _ hz => hd.left hh hz
  have hc' := hc.inverse hi hl
  have hp := hc.push_inverse hi hl
  rw [hright] at hc' hp
  refine ⟨hc', hp.trans ?_⟩
  funext p
  rw [← tx_sp ((d.chart h).back _ _ _), hd.back_energy hz, hd.back_load hz hh, hright]
  rfl

variable (d : Dial) (h : ℝ)

lemma force_vert (z : V 4) (p : V 3) :
    force (d.actual h) z p 0 = 0 := by
  let f := fun x => ham (d.actual h x) p
  have hf : fderiv ℝ f z (point 0 1 0) = 0 := by
    by_cases hd : DifferentiableAt ℝ f z
    · let c (t) := z + point 0 t 0
      have he : c 0 = z := by simp [c, point]
      have hc : HasDerivAt c (point 0 1 0) 0 :=
        ((hasDerivAt_const ..).tx ((hasDerivAt_id' _).tx (hasDerivAt_const ..))).const_add _
      have ha : HasDerivAt (f ∘ c) 0 0 := by
        unfold f c actual
        simp only [Function.comp_def, d.vertical]
        exact hasDerivAt_const _ _
      rw [← he] at hd ⊢
      exact (hd.hasFDerivAt.comp_hasDerivAt 0 hc).unique ha
    · rw [fderiv_zero_of_not_differentiableAt hd]
      rfl
  have hh := force_dot (d.actual h) z p (tx 1 0)
  rw [Bichar.dot_tx, mul_one, dotProduct_zero, add_zero] at hh
  exact hh.trans (neg_eq_zero.mpr hf)

lemma force_shift (z : V 4) (p : V 3) (s : ℝ) :
    force (d.actual h) (z + point 0 s 0) p = force (d.actual h) z p := by
  rw [← force_translate]
  simp only [actual, vertical]

variable {d h} {y : V 4}
  (hy : d.Lit y) (hh : root (d.clock y) = h)

include hy hh

lemma at_scale :
    d.coords h y = point (-1) 0 (stereo y) + point 0 (h ^ 4 * toE y 0) 0 := by
  subst h
  rw [coords, root_eq hy.pos, div_self hy.pos.ne']
  simp [point, ← tx_add]

lemma at_change [ChangeAPI] (hd : d.SetUp) :
    (d.chart h).At (d.actual h) (met d.g) (d.coords h y) := by
  have hp : 0 < h := hh ▸ exp_pos _
  apply hd.change (by rw [hd.y_coords hp hy.chart]; exact hy.chart.1.2) hp
  rw [at_scale hy hh, d.vertical, ← hh]
  exact hy.bright

lemma law_scale {p : V 3} (hp : 0 < d.energy y p) :
    d.law (d.clock y) (d.knob (d.clock y), stereo y, d.zLoad y p) =
      (sp (Bichar.vel (d.actual h (d.coords h y)) (d.momentum h y p)),
        (d.r y / d.energy y p) • sp (force (d.actual h) (d.coords h y) (d.momentum h y p))) := by
  have ht := div_pos hy.pos hp
  have he : tx (-1) (d.zLoad y p) = (d.r y / d.energy y p) • d.momentum h y p := by
    rw [momentum, ← tx_smul, ← hh, root_eq hy.pos, zLoad]
    congr 1
    field_simp [hy.pos.ne']
  rw [at_scale hy hh, force_shift]
  simp only [law, vf, knob, he, Bichar.vel_smul _ _ ht, force_smul _ _ _ ht.le,
    sp_smul, hh, actual, d.vertical]

omit hy hh
variable {y : ℝ → V 4} {p : ℝ → V 3} {t : ℝ}

lemma evolution (hy : d.Lit (y t)) (hh : root (d.clock (y t)) = h)
    (hm : moving (d.actual h) (fun u => d.coords h (y u))
      (fun u => d.momentum h (y u) (p u)) t) :
    d.LawAt (d.clock ∘ y) (stereo ∘ y) (fun u => d.energy (y u) (p u))
      (fun u => d.zLoad (y u) (p u)) t := by
  obtain ⟨a, ha, hc, hv, hk⟩ := hm
  have eq : h ^ 4 = d.r (y t) := hh ▸ root_eq hy.pos
  have hn : h ^ 4 ≠ 0 := eq.trans_ne hy.pos.ne'
  have dr := hc.mul_const (-(h ^ 4))
  simp only [coords, point_time, neg_mul_neg, div_mul_cancel₀ _ hn] at dr
  have ds : HasDerivAt (d.clock ∘ y) a t :=
    ((dr.log hy.pos.ne').neg).congr_deriv
      (by rw [← eq, mul_neg, neg_div, neg_neg, mul_div_cancel_right₀ _ hn])
  have de := (hasDerivAt_pi.mp hk 0).mul_const (-(h ^ 4))
  simp only [Pi.smul_apply, force_vert, smul_zero, zero_mul, momentum, tx_zero, neg_div,
    neg_mul_neg, div_mul_cancel₀ _ hn] at de
  refine ⟨a, ha, ds, de, fun hp => ?_⟩
  simp only [Function.comp_apply, law_scale hy hh hp]
  constructor
  · simpa only [coords, point, sp_tx, sp_smul, Function.comp_def] using hv.sp
  · dsimp only at hp
    have df : HasDerivAt (fun u => d.r (y u) / d.energy (y u) (p u))
        (-(a * (d.r (y t) / d.energy (y t) (p t)))) t :=
      (dr.div de hp.ne').congr_deriv (by rw [eq]; field_simp; ring)
    have dl : HasDerivAt (fun u => d.load (y u) (p u))
        (a • sp (force (d.actual h) (d.coords h (y t)) (d.momentum h (y t) (p t)))) t := by
      simpa only [momentum, sp_smul, sp_tx] using hk.sp
    refine (df.smul dl).congr_deriv ?_
    rw [zLoad]
    simp only [smul_add, smul_neg, smul_smul, mul_comm _ a, neg_smul, sub_eq_add_neg]

public theorem SetUp.ray_law [ChangeAPI] (hd : d.SetUp) {q : ℝ} {e : Phase}
    (hr : Lives (met d.g) q e t) :
    let y := fun u => tx u (ray (met d.g) q e u).1
    let p := fun u => (ray (met d.g) q e u).2
    d.Lit (y t) →
      d.LawAt (d.clock ∘ y) (stereo ∘ y) (fun u => d.energy (y u) (p u))
        (fun u => d.zLoad (y u) (p u)) t := by
  intro y p hy
  refine evolution hy rfl ?_
  let h := root (d.clock (y t))
  have hh : 0 < h := exp_pos _
  have hc := at_change hy rfl hd
  refine (chart_moving hr (hd.inv hh hy.chart hc).1 rfl).congr ?_
  have hg : ContinuousAt y t := hr.base_deriv.continuousAt
  filter_upwards [hg.eventually hy.chart.eventually, hg.eventually
    ((hd.coords_cd h hy.chart).continuousAt.eventually hc.eventually)] with u hu hcu
  exact congrFun (hd.inv hh hu hcu).2.symm _

public lemma SetUp.rising [ChangeAPI] (hd : d.SetUp) {z : V 4} (hy : d.Lit z) :
    Rising (Cone.ofSlice (met d.g z)) z (fun y => -d.r y) := by
  let h := root (d.clock z)
  have hh : 0 < h := exp_pos _
  have hc := (hd.inv hh hy.chart (at_change hy rfl hd)).1
  intro v hv hn
  have hs := hc.source.sliced
  have hp := hc.oriented (hs.causal_iff.mp hv).1 (hs.causal_pos hv hn)
  rw [show (d.inverse h).σ = 1 from rfl, one_mul, Change.jac, jacmat_mulVec] at hp
  have he : (fun y => -d.r y) = fun y => (d.inverse h).f y 0 * h ^ 4 := by
    funext y
    exact (show -(d.r y / h ^ 4) * h ^ 4 = -d.r y by field_simp).symm
  have hf := hc.cd.differentiableAt (by decide)
  rw [he, fderiv_mul_const (differentiableAt_pi.mp hf 0)]
  rw [fderiv_apply hf]
  exact mul_pos (by positivity) hp

end Dial

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics
