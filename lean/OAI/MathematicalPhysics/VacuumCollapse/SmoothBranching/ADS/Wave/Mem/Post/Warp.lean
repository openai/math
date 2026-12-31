module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFAffine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3.WaveMachineMainAzimuth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCorePhaseSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFWarpEquipment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Patch-wave geometry

Toward `Mem.WarpTheory`. Linear launch geometry (including exact Wigner
covariance), exact cone formula, local polar geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Post.Warp

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform parameters in the internal lemmas

@[expose] public section
noncomputable section

/-!
## Patch axes

The four axes are simply the standard basis in a suitable spin frame.
We use this frame to analyze the blow-up and its linear model.
-/

section

open Pack ZoomCalc

variable [Zoom]

open KSpin

theorem turn (θ : K) (x : Sp) : spin (KS3.az θ) x =
    let c := K.cos (θ/2)
    let s := K.sin (θ/2)
    arr4 (c*x 0 - s*x 1) (s*x 0 + c*x 1) (c*x 2 - s*x 3) (s*x 2 + c*x 3) := by
  rw [spin, qmat_eq, KS3.val_az]
  simp [mat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, asReal, asSpin, qa, qb,
    sub_eq_add_neg]

variable (p : Post)

def frame : KS3 := p.L.frm * KS3.az p.α

def axes : Sp ≃ₗ[K] Sp :=
  (kOrth_spin (frame p)⁻¹).equiv

theorem orth : KOrth (axes p) := kOrth_spin _

theorem pair_axes (x y : Sp) : pairZ x y =
    (axes p x) 0 * (axes p y) 0 + (axes p x) 1 * (axes p y) 1 +
    (axes p x) 2 * (axes p y) 2 + (axes p x) 3 * (axes p y) 3 := by
  rw [← orth p x y, pairZ_pi, Fin.sum_univ_four]
  simp

theorem axes_eq (x : Sp) : axes p x = spin (frame p)⁻¹ x := rfl

theorem axes_frame (x : Sp) : axes p (spin (frame p) x) = x := spin_inv_spin ..

theorem axes_phase (x : Sp) (t : K) :
    axes p (KSpin.phase t x) = KSpin.phase t (axes p x) := spin_phase ..

def J (x : Sp) : Sp := arr4 (-x 1) (x 0) (-x 3) (x 2)

theorem axes_J (x : Sp) : axes p (uprightJ p.L.frm x) = J (axes p x) := by
  simp only [axes_eq, uprightJ, frame, mul_inv_rev, spin_mul, spin_inv_spin, ← KS3.az_neg, turn]
  simp [J, sub_eq_add_neg, add_comm]

theorem axes_V : axes p p.V = arr4 1 0 0 0 := by
  rw [← axes_frame p (arr4 1 0 0 0), frame, spin_mul, V, turn, lonSp]
  congr 2
  norm_num

theorem axes_W : axes p p.W = arr4 0 1 0 0 := by rw [W, axes_J, axes_V]; simp [J]

theorem axes_iV : axes p p.iV = arr4 0 0 1 0 := by
  rw [iV, axes_phase, axes_V]
  simp [phase, KC.phase_pi_div_two, asReal, asSpin]

theorem axes_iW : axes p p.iW = arr4 0 0 0 1 := by
  rw [iW, axes_phase, axes_W]
  simp [phase, KC.phase_pi_div_two, asReal, asSpin]

theorem axes_axis (a b c d : K) : axes p (p.axis a b c d) = arr4 a b c d := by
  simp only [axis, map_add, map_smul, axes_V, axes_W, axes_iV, axes_iW]
  ext i
  fin_cases i <;> simp

def C : K := K.sqrt p.f

def R : K := |p.L.β|

theorem axes_Z : axes p p.Z = arr4 (2*C p) 0 0 0 := by
  rw [Z, map_smul, axes_V, C]
  ext i
  fin_cases i <;> simp

theorem axes_graph (x : Sp) : axes p (p.L.graph x) =
    (p.L.τ/2) • axes p x + (p.L.β/2) • J (axes p x) := by
  rw [Line.graph, map_add, map_smul, map_smul, axes_J]

theorem axes_ζ : axes p p.ζ = arr4 (p.L.τ*C p) (p.L.β*C p) 0 0 := by
  rw [ζ, axes_graph, axes_Z]
  ext i
  fin_cases i <;> simp [J] <;> ring

theorem e_eq (x : Sp) : p.energy x = axes p x 0 * C p := by
  rw [energy, pair_axes p, axes_V]
  simp [C]

theorem d_eq (x : Sp) : p.azimuth x = axes p x 1 / C p := by
  rw [azimuth, pair_axes p, axes_W]
  simp [C]

theorem s_eq (x : Sp) : p.roll x = axes p x 2 / (2*C p) := by
  rw [roll, pair_axes p, axes_iV]
  simp [C]

theorem b_eq (x : Sp) : p.slope x = axes p x 3 / C p := by
  rw [slope, pair_axes p, axes_iW]
  simp [C]

theorem axes_point (e d s b : K) :
    axes p (p.point e d s b) = arr4 (e/C p) (C p*d) (2*C p*s) (C p*b) :=
  axes_axis ..

variable {p} {m : ℝ} (hp : p.Mild m)
include hp

theorem C_pos : 0 < C p := K.sqrt_pos.mpr hp.freq.pos

theorem C_ne : C p ≠ 0 := (C_pos hp).ne'

theorem C_sq : C p^2 = p.f := K.sq_sqrt hp.freq.pos.le

theorem C_price : Price (-m/2) (C p) := hp.freq.price.sqrt

theorem C_low : Low (m/2) (C p) := hp.freq.low.sqrt hp.freq.pos.le

theorem R_pos : 0 < R p := abs_pos.mpr hp.valid.radius.ne_zero

theorem R_ne : R p ≠ 0 := (R_pos hp).ne'

theorem R_exact : ExactPrice 0 (R p) := hp.valid.radius.abs

theorem point_project (x : Sp) :
    p.point (p.energy x) (p.azimuth x) (p.roll x) (p.slope x) = x := by
  apply (axes p).injective
  rw [axes_point, e_eq, d_eq, s_eq, b_eq]
  ext i
  have := C_ne hp
  fin_cases i <;> simp [this] <;> field_simp

theorem project_point (e d s b : K) :
    let x := p.point e d s b
    p.energy x = e ∧ p.azimuth x = d ∧ p.roll x = s ∧ p.slope x = b := by
  have := C_ne hp
  simp [e_eq, d_eq, s_eq, b_eq, axes_point, this]

theorem price_Z : Price (-m/2) p.Z := by
  rw [← (orth p).price_iff, axes_Z]
  intro i
  fin_cases i <;> simp
  zprice [C_price hp]

theorem price_ζ : Price (-m/2) p.ζ := by
  rw [← (orth p).price_iff, axes_ζ]
  intro i
  fin_cases i <;> simp
  · zprice [C_price hp, hp.valid.time]
  · zprice [C_price hp, hp.valid.radius]

end

/-!
## The launch map and Wigner covariance

Shear in the longitude, Fourier transform the first transverse
variable, change coordinates with half-density factor and finally
chirp. The underlying symplectic map is the explicit patch launch.
-/

section

open Pack ZoomCalc

variable [Zoom]

abbrev Alt := (K × K × K) × K

/-! ## Shear -/

def swap : Alt ≃ₗ[K] PatchPos where
  toFun x := (x.1.1, x.1.2.1, arr2 x.2 x.1.2.2)
  map_add' x y := by
    ext i <;> try rfl
    fin_cases i <;> rfl
  map_smul' a x := by
    ext i <;> try rfl
    fin_cases i <;> rfl
  invFun x := ((x.1, x.2.1, x.2.2 1), x.2.2 0)
  left_inv _ := rfl
  right_inv x := by
    ext i <;> try rfl
    fin_cases i <;> rfl

def mirror (σ : K) : Alt ≃ₗ[K] Alt where
  toFun x := ((x.1.1, σ*x.2 - x.1.2.1, x.1.2.2), x.2)
  map_add' x y := by ext <;> simp; ring
  map_smul' a x := by ext <;> simp; ring
  invFun x := ((x.1.1, σ*x.2 - x.1.2.1, x.1.2.2), x.2)
  left_inv x := by simp
  right_inv x := by simp

def sh (p : Post) : Alt ≃ₗ[K] PatchPos :=
  ((mirror 0).trans (mirror p.L.σ)).trans swap

set_option backward.isDefEq.respectTransparency.types false in
theorem sh_apply (p : Post) (x : Alt) :
    sh p x = (x.1.1, x.1.2.1 + p.L.σ*x.2, arr2 x.2 x.1.2.2) := by
  simp [sh, mirror, swap, add_comm]

set_option backward.isDefEq.respectTransparency.types false in
theorem det_sh (p : Post) : kAbsDet (sh p) = 1 := by
  have h (σ : K) : kAbsDet (mirror σ) = 1 := by
    apply (sq_eq_sq₀ (kAbsDet_pos _).le zero_le_one).mp
    have h : (mirror σ).trans (mirror σ) = LinearEquiv.refl .. :=
      (mirror σ).self_trans_symm
    rw [sq, ← kAbsDet_trans, h, kAbsDet_refl, one_pow]
  rw [sh, kAbsDet_trans, kAbsDet_trans, h, h, one_mul, one_mul]
  apply kAbsDet_of_orth
  intro x y
  simp [pairZ_prod, pairZ_pi, Fin.sum_univ_two, swap]
  ring

/-- The phase-space transport to after partial Fourier transform. -/
def cut (p : Post) (x : PatchPS) : Alt × Alt :=
  (((x.1.1, x.1.2.1 - p.L.σ*x.1.2.2 0, x.1.2.2 1), x.2.2.2 0 + p.L.σ*x.2.2.1),
    ((x.2.1, x.2.2.1, x.2.2.2 1), -x.1.2.2 0))

theorem cut_pair (p : Post) (x y : PatchPS) :
    psPair (cut p x) (cut p y) = psPair x y := by
  simp [psPair, cut, pairZ_prod, pairZ_pi, Fin.sum_univ_two]
  ring

theorem cut_back (p : Post) (x : PatchPS) :
    let v := cut p x
    (sh p (v.1.1, -v.2.2), (kAdj (sh p)).symm (v.2.1, v.1.2)) = x := by
  apply Prod.ext
  · simp only [sh_apply, cut, neg_neg, sub_add_cancel]
    ext i <;> try rfl
    fin_cases i <;> rfl
  · change (kAdj _).symm _ = _
    apply (kAdj (sh p)).injective
    rw [LinearEquiv.apply_symm_apply]
    apply pairZ_left_ext
    intro z
    rw [pairZ_kAdj_left, sh_apply]
    simp [pairZ_prod, pairZ_pi, Fin.sum_univ_two, cut]
    ring

/-! ## Position coordinates -/

def perm : Sp ≃ₗ[K] Alt where
  toFun x := ((x 2, x 1, x 3), x 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := arr4 x.2 x.1.2.1 x.1.1 x.1.2.2
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem det_pc {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    [FiniteDimensional K A] [FiniteDimensional K B] (f : A ≃ₗ[K] A) (g : B ≃ₗ[K] B) :
    LinearMap.det (f.prodCongr g).toLinearMap =
      LinearMap.det f.toLinearMap * LinearMap.det g.toLinearMap :=
  LinearMap.det_prodMap ..

def scale (a : K) (h : a ≠ 0) := LinearEquiv.smulOfNeZero K K a h

theorem det_scale (a : K) (h : a ≠ 0) : LinearMap.det (scale a h).toLinearMap = a := by
  change LinearMap.det (a • (LinearMap.id : K →ₗ[K] K)) = a
  simp

variable {p : Post} {m : ℝ}

def diag (hp : p.Mild m) : Alt ≃ₗ[K] Alt :=
  let d := scale (C p)⁻¹ (inv_ne_zero (C_ne hp))
  let s := scale (2*C p)⁻¹ (inv_ne_zero (mul_ne_zero two_ne_zero (C_ne hp)))
  let e := scale (R p*C p) (mul_ne_zero (R_ne hp) (C_ne hp))
  (s.prodCongr (d.prodCongr d)).prodCongr e

def coords (hp : p.Mild m) : Sp ≃ₗ[K] Alt :=
  ((axes p).trans perm).trans (diag hp)

theorem coords_apply (hp : p.Mild m) (x : Sp) :
    coords hp x = ((p.roll x, p.azimuth x, p.slope x), R p * p.energy x) := by
  rw [s_eq, d_eq, b_eq, e_eq, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul,
    mul_comm (axes p x 0), ← mul_assoc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem det_coords (hp : p.Mild m) : kAbsDet (coords hp) = R p / (2*p.f) := by
  have h : kAbsDet perm = 1 := by
    apply kAbsDet_of_orth
    intro x y
    simp [perm, pairZ_prod, pairZ_pi, Fin.sum_univ_four]
    ring
  rw [coords, kAbsDet_trans, kAbsDet_trans, kAbsDet_of_orth (orth p), h, one_mul, one_mul,
    kAbsDet_end]
  have hc := C_pos hp
  have hr := R_pos hp
  simp only [diag, det_pc, det_scale]
  rw [abs_of_pos (by positivity), ← C_sq hp]
  field_simp

/-! ## Chirp -/

def H (p : Post) (x : Sp) : K :=
  let y := axes p x
  p.L.τ * erg x + p.L.β/2 * (y 2 * y 3 - y 0 * y 1)

def D (p : Post) (x : Sp) : Sp :=
  p.L.graph x + p.axis 0 (-p.L.β * axes p x 0) (p.L.β * axes p x 3) 0

theorem expr_D (p : Post) (x t : Sp) :
    pairZ (D p x) t = p.L.τ/2 * pairZ x t + p.L.β/2 *
      (axes p x 2 * axes p t 3 + axes p t 2 * axes p x 3 -
        axes p x 0 * axes p t 1 - axes p t 0 * axes p x 1) := by
  rw [pair_axes p, pair_axes p x t, D, map_add, axes_graph, axes_axis]
  simp [J]
  ring

theorem chirp (p : Post) (x t : Sp) :
    H p (x + (1/2 : K) • t) - H p (x - (1/2 : K) • t) = pairZ (D p x) t := by
  simp only [expr_D, H, erg_eq, pairZ_add_left, pairZ_sub_left, pairZ_smul_left,
    pairZ_add_right, pairZ_sub_right, pairZ_smul_right, pairZ_comm t x,
    map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem symm_D (p : Post) (x t : Sp) : pairZ (D p x) t = pairZ x (D p t) := by
  rw [pairZ_comm x, expr_D, expr_D, pairZ_comm t x]
  ring

variable (hp : p.Mild m)
include hp

theorem phase_arg (x : Sp) : p.L.τ * erg x - p.L.β*p.energy x*p.azimuth x/2 +
    p.g*p.roll x*p.slope x = H p x := by
  have := C_ne hp
  rw [e_eq, d_eq, s_eq, b_eq, g, ← C_sq hp]
  unfold H
  dsimp only
  field_simp
  ring

/-! ## The launch -/

theorem pos_key (x : PatchPS) :
    coords hp (p.launch x).1 = (cut p x).1 := by
  rw [coords_apply]
  dsimp only [launch, cut]
  rw [← R]
  obtain ⟨a,b,c,d⟩ := project_point hp
    ((x.2.2.2 0 + p.L.σ*x.2.2.1)/R p) (x.1.2.1 - p.L.σ*x.1.2.2 0) x.1.1 (x.1.2.2 1)
  rw [a, b, c, d, mul_div_cancel₀ _ (R_ne hp)]

theorem axes_res (x : PatchPS) : axes p ((p.launch x).2 - D p (p.launch x).1) =
    arr4 (-(R p*x.1.2.2 0*C p)) (x.2.2.1/C p) (x.2.1/(2*C p)) (x.2.2.2 1/C p) := by
  dsimp only [launch, D]
  rw [← R, ← C, add_sub_add_left_eq_sub, map_sub, axes_axis, axes_axis, axes_point, g, ← C_sq hp]
  have hc := C_ne hp
  ext i
  fin_cases i <;> simp
  · -- Use both sign formulas
    nth_rw 2 [hp.valid.σ_eq]
    rw [Line.σ, ← R]
    have := hp.valid.radius.ne_zero
    have := R_ne hp
    field_simp
    ring
  · field_simp
    ring

theorem mom_key (x : PatchPS) :
    (p.launch x).2 - D p (p.launch x).1 = kAdj (coords hp) (cut p x).2 := by
  apply pairZ_left_ext
  intro z
  rw [pair_axes p, axes_res hp, pairZ_kAdj_left, coords_apply]
  simp [cut, pairZ_prod, e_eq, d_eq, s_eq, b_eq]
  ring

theorem sympl (x y : PatchPS) : psPair (p.launch x) (p.launch y) = psPair x y := by
  have mom z := sub_eq_iff_eq_add.mp (mom_key hp z)
  rw [← cut_pair p, psPair, psPair, mom x, mom y, pairZ_add_right, pairZ_add_left,
    pairZ_kAdj_left, pairZ_kAdj_right, pos_key, pos_key, symm_D, add_sub_add_right_eq_sub]

theorem bijective : Function.Bijective p.launch := by
  constructor
  · intro x y h
    exact psPair_left_ext fun z => by rw [← sympl hp, ← sympl hp y z, h]
  · have surj : Function.Surjective (cut p) := by
      rintro ⟨⟨⟨s,d,b⟩,e⟩,⟨n,k,j⟩,a⟩
      refine ⟨((s,d-p.L.σ*a,arr2 (-a) b), n,k,arr2 (e-p.L.σ*k) j), ?_⟩
      simp [cut]
    rintro ⟨z,w⟩
    obtain ⟨x,hx⟩ := surj (coords hp z, (kAdj (coords hp)).symm (w - D p z))
    have h : (p.launch x).1 = z := (coords hp).injective (by rw [pos_key, hx])
    refine ⟨x, Prod.ext h ?_⟩
    have e := mom_key hp x
    rw [h, hx] at e
    simpa using e

theorem linear : IsLinearMap K p.launch := by
  constructor
  · intro x y
    apply psPair_left_ext
    rintro z
    obtain ⟨z,rfl⟩ := (bijective hp).2 z
    simp only [sympl hp, psPair_add_left]
  · intro a x
    apply psPair_left_ext
    intro z
    obtain ⟨z,rfl⟩ := (bijective hp).2 z
    simp only [sympl hp, psPair_smul_left]

theorem σ_price : Price 0 p.L.σ := by unfold Line.σ; zprice [hp.valid.radius]

theorem graph_price {a : ℝ} {x : Sp} (h : Price a x) : Price a (p.L.graph x) := by
  rw [← (orth p).price_iff, axes_graph]
  have h₁ := (orth p).price_iff.mpr h
  have h₂ : Price a (J (axes p x)) := by
    intro i
    fin_cases i <;> simp [J] <;> exact h₁ _
  zprice [hp.valid.radius, hp.valid.time, h₁, h₂]

theorem price_launch (_hm : 0 ≤ m) {a : ℝ} {x : PatchPS} (h : Price a x) :
    Price (a-10*m) (p.launch x) := by
  have h₁ : Price (a-10*m) (p.launch x).1 := by
    rw [← (orth p).price_iff]
    dsimp only [launch]
    rw [axes_point, ← R]
    intro i
    fin_cases i <;> simp <;> zprice [C_price hp, C_low hp, R_exact hp, σ_price hp, h]
  refine ⟨h₁, Price.add (graph_price hp h₁) ?_⟩
  rw [← (orth p).price_iff, axes_axis, ← R, ← C, g]
  intro i
  fin_cases i <;> simp <;>
    zprice [C_price hp, C_low hp, R_exact hp, σ_price hp, hp.valid.radius, hp.freq.price, h]

theorem price_of_launch (hm : 0 ≤ m) {a : ℝ} {x : PatchPS}
    (h : Price a (p.launch x)) : Price (a-10*m) x := by
  by_cases hz : x = 0
  · exact hz.symm ▸ Price.zero
  obtain ⟨c,hc⟩ := exists_exact hz
  have he : Price (a + (c - 10*m)) (pairZ x x) := by
    rw [← kOrth_psJ x x, pairZ_psJ, ← sympl hp, ← pairZ_psJ]
    exact (kOrth_psJ.price_iff.mpr h).pairZ
      (price_launch hp hm (kOrth_psJ.price_iff.mpr hc.price))
  have : Price ((a+(c-10*m))/2) x := price_pairZ_self.mp (by rwa [add_halves])
  exact hc.price_iff.mpr (by linarith [hc.price_iff.mp this])

omit hp

/-! ## Wigner transfer -/

def cloth (v : Taper) (u : Tile) (x : PatchPos) : KC := v x.1 * u x.2

def strung (p : Post) (v : Taper) (u : Tile) (y : Alt) : KC :=
  cloth v u (sh p y)

theorem cloth_soft {v : Taper} {u : Tile} (hv : SoftZ v) (hu : SoftZ u) :
    SoftZ (cloth v u) := hv.tensor hu (LinearMap.mul K KC)

theorem strung_soft (p : Post) {v : Taper} {u : Tile} (hv : SoftZ v) (hu : SoftZ u) :
    SoftZ (strung p v u) := (cloth_soft hv hu).precomp (sh p).toLinearMap (sh p).injective

variable {v w : Taper} {u t : Tile}

theorem kwig_cloth [PhaseTheory]
    (hv : SoftZ v) (hw : SoftZ w) (hu : SoftZ u) (ht : SoftZ t) (x : PatchPS) :
    kwig (cloth v u) (cloth w t) x =
      kwig v w (x.1.1, x.2.1) * kwig u t (x.1.2, x.2.2) := by
  refine SoftZ.kwig_tensor hv hw hu ht (· * ·) ?_ x
  intro a b c d
  simp only [kip_kc, map_mul]
  ring

include hp

theorem emit_expr (v : Taper) (u : Tile) :
    p.emit v u = K.sqrt (kAbsDet (coords hp)) •
      (fun x => KC.phase (H p x) • fourierZSND (strung p v u) (coords hp x)) := by
  ext x : 1
  rw [Pi.smul_apply, det_coords, coords_apply]
  dsimp only [emit, fourierZSND]
  rw [phase_arg hp, mul_assoc, spect]
  simp only [strung, cloth, sh_apply]
  rw [← smul_eq_mul (v _), ← fourierZ_smul]; rfl

variable [KIPTheory] [PhaseTheory]

theorem kwig_emit (hv : SoftZ v) (hw : SoftZ w) (hu : SoftZ u) (ht : SoftZ t)
    (x : PatchPS) :
    kwig (p.emit v u) (p.emit w t) (p.launch x) =
      kwig (cloth v u) (cloth w t) x := by
  have h₁ := strung_soft p hv hu
  have h₂ := strung_soft p hw ht
  have hd := kAbsDet_pos (coords hp)
  rw [emit_expr hp, emit_expr hp w, kwig_real_left, kwig_real_right,
    smul_smul, ← sq, K.sq_sqrt hd.le, Pi.smul_apply,
    kwig_chirp _ _ _ _ (chirp p),
    SoftZ.kwig_comp_linearEquiv h₁.fourierZSND h₂.fourierZSND, smul_smul,
    mul_inv_cancel₀ hd.ne', one_smul]
  dsimp only
  rw [pos_key, mom_key hp, LinearEquiv.symm_apply_apply, Prod.mk.eta,
    SoftZ.kwig_fourierZSND h₁ h₂]
  unfold strung
  rw [SoftZ.kwig_comp_linearEquiv (cloth_soft hv hu) (cloth_soft hw ht),
    det_sh, inv_one, one_smul]
  dsimp only
  rw [cut_back]

theorem la [IntegrationTheory] [LinChangeTheory] (hm : 0 ≤ m) : p.LA m where
  pairZ_axis a b c d e f g h := by rw [pair_axes p, axes_axis, axes_axis]; rfl
  point_project := point_project hp
  project_point := project_point hp
  linear := linear hp
  psPair_launch := sympl hp
  bijective := bijective hp
  price_center := ⟨(price_Z hp).mono (by linarith), (price_ζ hp).mono (by linarith)⟩
  price := price_launch hp hm
  price_of := price_of_launch hp hm
  integral h := by
    let e := LinearEquiv.ofBijective (linear hp).mk' (bijective hp)
    exact volumeZ_comp_sympl h (e:=e) (sympl hp)
  kwig_emit hv hw hu ht x :=
    (kwig_emit hp hv hw hu ht x).trans (kwig_cloth hv hw hu ht x)

end

/-!
## The spectral envelope

The band-limited function giving the patch wave on the spin cone in
polar coordinates, after peeling off phases and the radial weight.
-/

section

open Pack ZoomCalc

variable [Zoom]

open Set

variable {p : Post} {u : Tile} {m : ℝ}

abbrev Flute := (K × K) × K

def tip (σ : K) : Flute →ₗ[K] PatchDom where
  toFun x := (x.1.1 + σ*x.2, arr2 x.2 x.1.2)
  map_add' x y := by
    ext i
    · simp; ring
    · fin_cases i <;> rfl
  map_smul' c x := by
    ext i
    · simp; ring
    · fin_cases i <;> rfl

def straw (p : Post) (u : Tile) : Flute → KC := fun x => u (tip p.L.σ x)

def flute (p : Post) (u : Tile) : Flute → KC := fourierZSND (straw p u)

def peg (p : Post) (d e b : K) : Flute := ((d,b), R p*e)

theorem flute_peg (d e b : K) : flute p u (peg p d e b) = p.spect u d e b := rfl

theorem straw_band (hp : p.Mild m) (hu : Band m u) : Band m (straw p u) := by
  refine hu.precomp _ ?_ ?_
  · intro x h
    have h₂ : Price (-m) x.2 := h.2 0
    refine ⟨⟨?_, h.2 1⟩, h₂⟩
    have : Price (-m) (x.1.1 + p.L.σ*x.2) := h.1
    rw [← add_sub_cancel_right x.1.1 (p.L.σ*x.2)]
    zprice [this, σ_price hp, h₂]
  · intro x h
    refine ⟨show Price m (x.1.1 + p.L.σ*x.2) by zprice [h, σ_price hp], ?_⟩
    intro i
    fin_cases i
    · exact h.2
    · exact h.1.2

theorem flute_band [KIPTheory] (hp : p.Mild m) (hu : Band m u) : Band m (flute p u) :=
  (straw_band hp hu).band_fourierZSND

theorem flute_price [FourierTheory] (hp : p.Mild m) (hu : Band m u) {a : ℝ} (h : Price a u) :
    Price (a-m) (flute p u) := fun x => by
  have k := (straw_band hp hu).fix_fst x.1
  have one : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  simpa [one, sub_eq_add_neg] using! price_fourierZ k.lifts k.support (fun _ => h _) x.2

theorem spect_support [KIPTheory] (hp : p.Mild m) (hu : Band m u)
    {d e b : K} (h : p.spect u d e b ≠ 0) :
    Price (-m) d ∧ Price (-m) e ∧ Price (-m) b := by
  obtain ⟨⟨hd,hb⟩,he⟩ := (flute_band hp hu).support (peg p d e b) h
  refine ⟨hd, ?_, hb⟩
  change Price (-m) (R p * e) at he
  rw [← mul_div_cancel_left₀ e (R_ne hp)]
  zprice [he, R_exact hp]

theorem σ_stable {q : Post} (hp : p.Mild m) (h : High 0 (q.L.β - p.L.β)) :
    q.L.σ = p.L.σ := by
  have k := abs_lt.mp (h.abs_lt hp.valid.radius.low)
  unfold Line.σ
  rcases hp.valid.radius.ne_zero.lt_or_gt with h' | h'
  · rw [abs_of_neg h'] at k ⊢
    have : q.L.β < 0 := by linarith
    rw [abs_of_neg this, div_neg, div_neg, div_self h'.ne, div_self this.ne]
  · rw [abs_of_pos h'] at k ⊢
    have : 0 < q.L.β := by linarith
    rw [abs_of_pos this, div_self h'.ne', div_self this.ne']

theorem arc_flute [FourierTheory] {p : K → Post} (hp : ∀ i ∈ delta, (p i).Mild m)
    (hb : ∀ i ∈ delta, High 0 ((p i).L.β - (p 0).L.β))
    {u : K → Tile} (hu : ∀ i ∈ delta, Band m (u i)) (au : Arc u) :
    Arc (fun i => flute (p i) (u i)) := fun x => by
  have h i hi := (straw_band (hp i hi) (hu i hi)).fix_fst x.1
  refine (arc_iff_fourierZ (fun i hi => (h i hi).lifts)
    (fun i hi => (h i hi).boundSupportZ)).mp ?_ x.2

  intro a
  refine (au.apply (tip (p 0).L.σ (x.1,a))).congr fun i hi => ?_
  rw [straw, σ_stable (hp 0 zero_mem_delta) (hb i hi)]

theorem lifts_arr2 {A S : Type} [Reps A S] {s : Set A} {x y : A → K}
    (hx : LiftsOn x s) (hy : LiftsOn y s) :
    LiftsOn (fun i => arr2 (x i) (y i)) s := by
  apply LiftsOn.pi
  intro j
  fin_cases j
  · exact hx
  · exact hy

theorem lifts_flute [FourierTheory] {A S : Type} [Reps A S] {s : Set A}
    {p : A → Post} (hp : ∀ i ∈ s, (p i).Mild m)
    (hσ : LiftsOn (fun i => (p i).L.σ) s)
    {u : A → Tile} (hu : ∀ i ∈ s, Band m (u i))
    (lu : LiftsOn (Function.uncurry u) (s ×ˢ univ))
    {x : A → Flute} (hx : LiftsOn x s) :
    LiftsOn (fun i => flute (p i) (u i) (x i)) s := by
  refine liftsOn_fourierZ (f:=fun i a => straw (p i) (u i) ((x i).1,a)) ?_
    ⟨-m,fun i hi => ((straw_band (hp i hi) (hu i hi)).fix_fst _).support⟩ hx.snd
  let U := s ×ˢ (univ : Set K)
  have li : LiftsOn Prod.fst U := LiftsOn.id.fst
  have la : LiftsOn Prod.snd U := LiftsOn.id.snd
  have k := hx.comp li fun _ hi => hi.1
  refine lu.comp (li.pair ((k.fst.fst.add ((hσ.comp li (fun _ hi => hi.1)).mul la)).pair
    (lifts_arr2 la k.fst.snd))) (fun _ hi => ⟨hi.1,trivial⟩)

end

/-!
## The cone formula

Compute the ray in polar coordinates. The integral in radiation time
turns into the partial Fourier transform of the sheared envelope.
The result is exact including away from the band, with useful deck
rules for the phase in the polar map.
-/

section

open Pack ZoomCalc

variable [Zoom]

open WarpCov

/-! ## Listening to a film -/

/-- Scalar version of radiation synthesis at polar coordinates. -/
def hear (j : Fin 2) (g : Polar → KC) (E φ v χ : K) : KC :=
  (K.sqrt (4*K.pi*E))⁻¹ • (KC.phase (winding j * χ) *
    ((K.sqrt (2*K.pi))⁻¹ • ∫ᶻ t, KC.phase (E*t) * g (t,φ,v)))

def cone (r : KS3) (E φ v χ : K) : Sp :=
  KSpin.phase χ (polarPt r (E,φ,v))

theorem unradiation_apply (j : Fin 2) (f : KS3) (g : Film) {z : Sp} (hz : z ≠ 0) :
    unradiation f g z j =
      let w := polarWitness f z
      hear j (fun t => g t j) w.1.1 w.1.2.1 w.1.2.2 w.2 := by
  rw [unradiation, unpolar, ite_eq_right hz]
  dsimp only [Pi.smul_apply]
  rw [integralZ_apply]
  rfl

theorem cone_ne [PolarTheory] (f : KS3) {E : K} (hE : 0 < E) (φ v χ : K) :
    cone f E φ v χ ≠ 0 := by
  have : 0 < erg (cone f E φ v χ) := by
    rw [cone, erg_phase, erg_polarPt]
    exact lt_max_of_lt_left hE
  intro e
  simp [e, erg_eq] at this

/-- Shifting the cone longitude by a turn rotates the phase by a half-turn. -/
theorem cone_deck [PolarTheory] (f : KS3) (E φ v χ : K) {k : K} (hk : IntK k) :
    cone f E (φ + 2*K.pi*k) v χ = cone f E φ v (χ+K.pi*k) := by
  rw [cone, cone, polarPt_period _ _ _ _ hk, KSpin.phase_add]

theorem price_w (j : Fin 2) : Price 0 (winding j) := by
  fin_cases j <;> simp <;> zprice []

theorem wind_add (j : Fin 2) (χ : K) {k : K} (hk : IntK k) :
    KC.phase (winding j * (χ+K.pi*k)) = KC.phase (winding j * χ) := by
  have h : IntK (winding j / 2) := by
    fin_cases j <;> norm_num
    · exact (IntK.natCast 2).neg
    · exact IntK.natCast 2
  rw [show winding j * (χ+K.pi*k) = winding j*χ + 2*K.pi*(winding j/2*k) by ring]
  exact PeriodicAngle.phase _ (h.mul hk)

variable {p : Post} {u : Tile} {ℓ : K} {r m : ℝ}

def bell (p : Post) (ℓ : K) (u : Tile) (t : Polar) : KC :=
  p.L.factor • p.wave ℓ u (p.L.shear t) (p.L.transverse ℓ t)

theorem ray_wit (j : Fin 2) {z : Sp} (hz : z ≠ 0) :
    p.ray ℓ j u z =
      let w := polarWitness p.L.frm z
      hear j (bell p ℓ u) w.1.1 w.1.2.1 w.1.2.2 w.2 := by
  rw [ray, Line.packOne, Line.pack, unradiation_apply _ _ _ hz]
  simp [Line.exposeFilm, stamp_zero]
  rfl

theorem ray_at_zero (j : Fin 2) : p.ray ℓ j u 0 = 0 := by
  rw [ray, Line.packOne, Line.pack, unradiation, unpolar, ite_eq_left rfl]; rfl

theorem periodic_bell (φ t v : K) {k : K} (hk : IntK k) :
    bell p ℓ u (t,φ+2*K.pi*k,v) = bell p ℓ u (t,φ,v) := by
  dsimp [bell, Line.shear, Line.transverse]
  rw [add_sub_right_comm, periodic_wave p ℓ u _ hk]

theorem little (hr : Pitch r m ℓ) {y : K} (hy : Price (-m) y) : High 0 (ℓ*y) :=
  (hr.price.price.mul hy).high (by linarith [hr.nonneg, hr.small])

theorem pole_hear (hr : Pitch r m ℓ) (hu : Band m u) (j : Fin 2) {E φ v χ : K}
    (h : ¬|v| < 1) : hear j (bell p ℓ u) E φ v χ = 0 := by
  have ht (t : K) : bell p ℓ u (t,φ,v) = 0 := by
    rw [bell, wave]
    have hv (s : K) : u (s,p.L.transverse ℓ (t,φ,v)) = 0 := by
      by_contra hn
      have hs : Price (-m) (v/ℓ) := (hu.support _ hn).2 1
      have k := little hr hs
      rw [mul_div_cancel₀ _ hr.pos.ne'] at k
      apply h
      simpa using k.abs_lt ExactPrice.one.low
    rw [hv, mul_zero, smul_zero]
  simp [hear, ht]

theorem ray_cone [PolarTheory] (hr : Pitch r m ℓ) (hu : Band m u) (j : Fin 2)
    {E : K} (hE : 0 < E) (φ v χ : K) :
    p.ray ℓ j u (cone p.L.frm E φ v χ) = hear j (bell p ℓ u) E φ v χ := by
  have hz := cone_ne p.L.frm hE φ v χ
  have hw := polarWitness_spec p.L.frm hz
  rw [ray_wit _ hz]
  generalize polarWitness _ _ = y at hw ⊢
  obtain ⟨⟨E',φ',v'⟩,χ'⟩ := y
  dsimp only at hw ⊢
  obtain ⟨hE',-,he⟩ := hw

  by_cases h : |v| < 1
  · obtain ⟨rfl,rfl,k,l,hk,hl,rfl,rfl⟩ := polar_unique hE h he
    rw [show χ - K.pi*k + 2*K.pi*l = χ+K.pi*(l+l-k) by ring]
    simp only [hear, periodic_bell _ _ _ hk, wind_add _ _ ((hl.add hl).sub hk)]
  · have h' : ¬ |v'| < 1 := fun h' => h (by rwa [(polar_unique hE' h' he.symm).2.1])
    rw [pole_hear hr hu j h', pole_hear hr hu j h]

/-! ## Remove wrapping -/

theorem tiny_pi {x : K} (h : High 0 x) : |x| < K.pi := by
  simpa [abs_of_pos K.pi_pos] using h.abs_lt ExactPrice.pi_const.low

theorem unwrap_small {x y : K} (hx : |x| ≤ K.pi) (hy : High 0 (y-x))
    (h : High 0 (wrapAngle y)) : wrapAngle y = y := by
  refine KC.eq_of_phase (phase_wrapAngle _) ?_
  have k := tiny_pi (h.sub hy)
  rw [abs_lt] at k ⊢
  rw [abs_le] at hx
  constructor <;> linarith

theorem wave_plain (hr : Pitch r m ℓ) (hp : p.Mild m) (hu : Band m u)
    {d : K} (hd : |ℓ*d| ≤ K.pi) (a b : K) :
    let y := d+p.L.σ*a
    p.wave ℓ u (p.α+ℓ*y) (arr2 a b) = p.tone ℓ y * u (y, arr2 a b) := by
  intro y
  rw [wave, tick, add_sub_cancel_left]
  by_cases e : wrapAngle (ℓ*y) = ℓ*y
  · rw [e, mul_div_cancel_left₀ _ hr.pos.ne']
  have h : u (y, arr2 a b) = 0 := by
    by_contra hn
    exact e (wrapAngle_eq_of_abs_lt (tiny_pi (little hr (hu.support _ hn).1)))
  have h' : u (wrapAngle (ℓ*y)/ℓ, arr2 a b) = 0 := by
    by_contra hn
    obtain ⟨ht,ha⟩ := hu.support _ hn
    apply e
    refine unwrap_small hd ?_ (by simpa only [mul_div_cancel₀ _ hr.pos.ne'] using little hr ht)
    rw [← mul_sub]
    apply little hr
    rw [show y-d = p.L.σ*a by dsimp [y]; ring]
    have ha : Price (-m) a := ha 0
    zprice [ha, σ_price hp]
  rw [h,h']; simp

/-! ## Evaluating the Fourier integral -/

def kernel (p : Post) (u : Tile) (d e b a : K) : KC :=
  KC.phase (-(R p*e*a)) * straw p u ((d,b),a)

theorem kernel_int [IntegrationTheory] (hp : p.Mild m) (hu : Band m u) (d e b : K) :
    IntegrableZ (kernel p u d e b) volumeZ := by
  have h := (straw_band hp hu).fix_fst (d,b)
  apply LiftsOn.integrable_volumeZ
  · exact (LiftsOn.phase ((LiftsOn.const _).mul .id).neg).mul h.lifts
  · exact ⟨_, fun a ha => h.support _ (right_ne_zero_of_mul ha)⟩

def F (p : Post) (ℓ e : K) : K := p.f + ℓ*e

def Ery (p : Post) (ℓ e : K) : K := F p ℓ e / ℓ^2

def flag (p : Post) (ℓ d e : K) : K := p.L.τ * Ery p ℓ e + p.g*d/ℓ

theorem bell_shift (hr : Pitch r m ℓ) (hp : p.Mild m) (hu : Band m u)
    {d : K} (hd : |ℓ*d| ≤ K.pi) (e b t : K) :
    KC.phase (Ery p ℓ e * t) * bell p ℓ u (t,p.α+ℓ*d,ℓ*b) =
    p.L.factor • (KC.phase (flag p ℓ d e) * kernel p u d e b ((p.L.τ-t)/(R p*ℓ))) := by
  let a := (p.L.τ-t)/(R p*ℓ)
  have hl := hr.pos.ne'
  have hb := hp.valid.radius.ne_zero
  have hh := R_ne hp

  have shear : p.α+ℓ*d-(t-p.L.τ)/p.L.β = p.α+ℓ*(d+p.L.σ*a) := by
    rw [hp.valid.σ_eq, ← R]
    unfold a
    field_simp
    ring
  have key : Ery p ℓ e*t + p.g*(d+p.L.σ*a)/ℓ = flag p ℓ d e + -(R p*e*a) := by
    rw [hp.valid.σ_eq, ← R]
    unfold a flag g Ery F
    field_simp
    ring
  dsimp only [bell, Line.shear, Line.transverse, kernel]
  rw [shear, ← R, mul_div_cancel_left₀ _ hl, wave_plain hr hp hu hd,
    mul_smul_comm, tone, ← mul_assoc, ← KC.phase_add, key, KC.phase_add, mul_assoc]
  rfl

theorem integral_kernel (d e b : K) :
    (K.sqrt (2*K.pi))⁻¹ • integralZ volumeZ (kernel p u d e b) = p.spect u d e b := by
  rw [spect, fourierZ_apply]
  simp only [pairZ_k]
  have : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  rw [fourierScale, this, pow_one]
  rfl

def amp (p : Post) (s : K) : K := K.sqrt (R p / (2*s))

def ratio (ℓ : K) : K := ℓ^2 / (2*K.pi)

theorem Ery_pos (hl : 0 < ℓ) {e : K} (he : 0 < F p ℓ e) : 0 < Ery p ℓ e :=
  div_pos he (by positivity)

theorem normalizer (hl : 0 < ℓ) (hp : p.Mild m) {e : K} (he : 0 < F p ℓ e) :
    (K.sqrt (4*K.pi*Ery p ℓ e))⁻¹ * (p.L.factor * (R p*ℓ)) =
      ratio ℓ * amp p (F p ℓ e) := by
  have hr := R_pos hp
  have hπ := K.pi_pos
  have h₁ : 0 < 4*K.pi*Ery p ℓ e := mul_pos (by positivity) (Ery_pos hl he)
  have h₂ : 0 < 2*K.pi*R p := by positivity
  have h₃ : 0 < R p / (2*F p ℓ e) := by positivity
  have := K.sqrt_pos.mpr h₁
  have := K.sqrt_pos.mpr h₂
  have := K.sqrt_pos.mpr h₃
  rw [Line.factor, ← R, amp, ratio, ← sq_eq_sq₀ (by positivity) (by positivity),
    mul_pow, mul_pow (K.sqrt _)⁻¹, inv_pow, inv_pow, mul_pow (_ / _) (K.sqrt _),
    K.sq_sqrt h₁.le, K.sq_sqrt h₂.le, K.sq_sqrt h₃.le]
  unfold Ery
  field_simp
  ring

def pointOn (p : Post) (ℓ d e b χ : K) : Sp :=
  cone p.L.frm (Ery p ℓ e) (p.α+ℓ*d) (ℓ*b) χ

/-- Spectral formula on cone sections. -/
theorem formula [IntegrationTheory] [PolarTheory]
    (hr : Pitch r m ℓ) (hp : p.Mild m) (hu : Band m u) (j : Fin 2)
    {d e : K} (hd : |ℓ*d| ≤ K.pi) (he : 0 < F p ℓ e) (b χ : K) :
    p.ray ℓ j u (pointOn p ℓ d e b χ) =
      ratio ℓ • amp p (F p ℓ e) •
        (KC.phase (winding j * χ + flag p ℓ d e) * p.spect u d e b) := by
  have h := mul_pos (R_pos hp) hr.pos
  rw [pointOn, ray_cone hr hu j (Ery_pos hr.pos he), hear]
  simp only [bell_shift hr hp hu hd]
  rw [integralZ_smul, integralZ_const_mul_c, cov_affine (kernel_int hp hu d e b) h.ne',
    abs_of_pos h, ← integral_kernel, KC.phase_add,
    smul_smul (ratio ℓ), ← normalizer hr.pos hp he]
  simp only [mul_smul, mul_smul_comm, mul_assoc]
  simp only [smul_smul]
  congr 1
  ring

theorem cover [PolarTheory] (hl : 0 < ℓ) {z : Sp} (hz : z ≠ 0) :
    ∃ d e b χ : K, |ℓ*d| ≤ K.pi ∧ 0 < F p ℓ e ∧ z = pointOn p ℓ d e b χ := by
  have h := polarWitness_spec p.L.frm hz
  generalize polarWitness _ _ = y at h
  obtain ⟨⟨E,φ,v⟩,χ⟩ := y
  dsimp only at h
  obtain ⟨hE,-,hz'⟩ := h
  let d := wrapAngle (φ-p.α)/ℓ
  let k := ((φ-p.α)/(2*K.pi)+1/2).floor
  let e := (ℓ^2*E-p.f)/ℓ
  have hd : ℓ*d = wrapAngle (φ-p.α) := mul_div_cancel₀ _ hl.ne'
  have he : F p ℓ e = ℓ^2*E := by
    rw [F, show ℓ*e = _ from mul_div_cancel₀ (ℓ^2*E-p.f) hl.ne']; ring
  have hk : (p.α + ℓ*d) + 2*K.pi*k = φ := by rw [hd, wrapAngle]; unfold k; ring
  refine ⟨d, e, v/ℓ, χ+K.pi*k, by rw [hd]; exact abs_wrapAngle_le_pi _,
    by rw [he]; positivity, ?_⟩
  rw [pointOn, Ery, he, mul_div_cancel_left₀ _ (pow_ne_zero _ hl.ne'), mul_div_cancel₀ v hl.ne',
    ← cone_deck _ _ _ _ _ (IntK.floor _), hk]
  exact hz'

/-! ## Phase gauge and actions -/

theorem eye_cone [PolarTheory] (f : KS3) {α E φ v : K}
    (hE : 0 < E) (hφ : |φ-α| < K.pi) (hv : |v| < 1) (χ : K) :
    ∃ k, IntK k ∧ eyeAngle f α (cone f E φ v χ) = χ + 2*K.pi*k := by
  let z := cone f E φ v χ
  have hex : ∃ y : Polar, 0 < y.1 ∧ |y.2.2| < 1 ∧ |y.2.1-α| < K.pi ∧
      z = KSpin.phase (eyeAngle f α z) (polarPt f y) := by
    unfold eyeAngle
    exact Classical.epsilon_spec (p:=fun χ => ∃ y : Polar, 0 < y.1 ∧ |y.2.2| < 1 ∧
      |y.2.1-α| < K.pi ∧ z = KSpin.phase χ (polarPt f y)) ⟨χ,(E,φ,v),hE,hv,hφ,rfl⟩
  obtain ⟨⟨E',φ',v'⟩,-,-,hφ',e⟩ := hex
  obtain ⟨-,-,k,l,hk,hl,eφ,he⟩ := polar_unique hE hv e
  dsimp only at hφ'
  have eq : φ' = φ := KC.eq_of_phase (eφ ▸ PeriodicAngle.phase φ hk) (by
    rw [abs_lt] at hφ hφ' ⊢; constructor <;> linarith)
  have : K.pi*k = 0 := by linarith
  rw [this, sub_zero] at he
  exact ⟨l,hl,he⟩

theorem tiny_one {x : K} (h : High 0 x) : |x| < 1 := by simpa using h.abs_lt ExactPrice.one.low

variable [IntegrationTheory] [PolarTheory] [KIPTheory]
variable (hr : Pitch r m ℓ) (hp : p.Mild m) (hu : Band m u)
include hr hp hu

theorem eye_spec {d e b : K} (he : 0 < F p ℓ e) (h : p.spect u d e b ≠ 0) (χ : K) :
    ∃ k, IntK k ∧ eyeAngle p.L.frm p.α (pointOn p ℓ d e b χ) = χ + 2*K.pi*k := by
  obtain ⟨hd,-,hb⟩ := spect_support hp hu h
  exact eye_cone _ (Ery_pos hr.pos he) (by simpa using tiny_pi (little hr hd))
    (tiny_one (little hr hb)) _

theorem cap (j : Fin 2) (θ : K) (v : Taper)
    {d e : K} (hd : |ℓ*d| ≤ K.pi) (he : 0 < F p ℓ e) (b χ : K) :
    p.shot ℓ j θ v u (pointOn p ℓ d e b χ) =
      v (wrapAngle (χ-θ)/ℓ) * p.ray ℓ j u (pointOn p ℓ d e b χ) := by
  rw [shot, Pi.mul_apply, shutter]
  by_cases h : p.spect u d e b = 0
  · simp [formula hr hp hu j hd he, h]
  obtain ⟨k,hk,e⟩ := eye_spec hr hp hu he h χ
  rw [e, add_sub_right_comm, periodicAngle_wrapAngle _ hk]

theorem ray_hel (j i : Fin 2) (z : Sp) :
    p.ray ℓ j u z = KC.phase ((winding j - winding i)*eyeAngle p.L.frm p.α z) *
      p.ray ℓ i u z := by
  by_cases hz : z = 0
  · simp [hz, ray_at_zero]
  obtain ⟨d,e,b,χ,hd,he,rfl⟩ := cover (p:=p) hr.pos hz
  rw [formula hr hp hu j hd he, formula hr hp hu i hd he]
  by_cases h : p.spect u d e b = 0
  · simp [h]
  obtain ⟨k,hk,eq⟩ := eye_spec hr hp hu he h χ
  rw [eq, show χ + 2*K.pi*k = χ+K.pi*(k+k) by ring, sub_mul, KC.phase_sub,
    wind_add _ _ (hk.add hk), wind_add _ _ (hk.add hk), ← KC.phase_sub, mul_smul_comm,
    mul_smul_comm, ← mul_assoc, ← KC.phase_add, ← add_assoc,
    sub_add_cancel]

omit hr hp hu in
theorem phase_pointOn (θ d e b χ : K) :
    KSpin.phase θ (pointOn p ℓ d e b χ) = pointOn p ℓ d e b (θ+χ) :=
  (KSpin.phase_add ..).symm

theorem ray_phase (j : Fin 2) (θ : K) (z : Sp) :
    p.ray ℓ j u (KSpin.phase θ z) = KC.phase (winding j * θ) * p.ray ℓ j u z := by
  by_cases hz : z = 0
  · simp [hz, ray_at_zero, (kOrth_phase θ).linear.map_zero]
  obtain ⟨d,e,b,χ,hd,he,rfl⟩ := cover (p:=p) hr.pos hz
  rw [phase_pointOn, formula hr hp hu j hd he, formula hr hp hu j hd he]
  simp only [mul_smul_comm, mul_add, add_assoc, KC.phase_add, mul_assoc]

omit hr hp hu in
theorem shot_at_zero (j : Fin 2) (θ : K) (v : Taper) : p.shot ℓ j θ v u 0 = 0 := by
  simp [shot, ray_at_zero]

theorem shot_phase (j : Fin 2) (v : Taper) (δ θ : K) (z : Sp) :
    p.shot ℓ j (θ+δ) v u (KSpin.phase δ z) =
      KC.phase (winding j * δ) * p.shot ℓ j θ v u z := by
  by_cases hz : z = 0
  · simp [hz, shot_at_zero, (kOrth_phase δ).linear.map_zero]
  obtain ⟨d,e,b,χ,hd,he,rfl⟩ := cover (p:=p) hr.pos hz
  rw [phase_pointOn, cap hr hp hu _ _ _ hd he, cap hr hp hu _ _ _ hd he,
    ← phase_pointOn, ray_phase hr hp hu, show δ+χ-(θ+δ) = χ-θ by ring, mul_left_comm]

omit hr hp hu

def advance (p : Post) (δ : K) : Post := { p with α := p.α + δ }

def motor (p : Post) (δ : K) : KS3 := p.L.frm * KS3.az δ * p.L.frm⁻¹

theorem spin_cone (δ E φ v χ : K) :
    spin (motor p δ) (cone p.L.frm E φ v χ) = cone p.L.frm E (φ+δ) v χ := by
  unfold cone polarPt
  rw [spin_phase, (kOrth_spin _).linear.map_smul, motor, spin_mul, spin_inv_spin,
    spin_mul, spin_az_lonSp]

theorem spin_pointOn (δ d e b χ : K) :
    spin (motor p δ) (pointOn p ℓ d e b χ) = pointOn (advance p δ) ℓ d e b χ := by
  rw [pointOn, spin_cone, add_right_comm]; rfl

include hr hp hu

theorem ray_shift (j : Fin 2) (δ : K) (z : Sp) :
    (advance p δ).ray ℓ j u (spin (motor p δ) z) = p.ray ℓ j u z := by
  by_cases hz : z = 0
  · rw [hz, (kOrth_spin _).linear.map_zero, ray_at_zero, ray_at_zero]
  obtain ⟨d,e,b,χ,hd,he,rfl⟩ := cover (p:=p) hr.pos hz
  have hq : (advance p δ).Mild m := ⟨hp.valid,hp.freq⟩
  have he' : 0 < F (advance p δ) ℓ e := he
  rw [spin_pointOn, formula hr hq hu j hd he', formula hr hp hu j hd he]
  rfl

theorem shot_shift (j : Fin 2) (v : Taper) (δ θ : K) (z : Sp) :
    (advance p δ).shot ℓ j θ v u (spin (motor p δ) z) = p.shot ℓ j θ v u z := by
  by_cases hz : z = 0
  · rw [hz, (kOrth_spin _).linear.map_zero, shot_at_zero, shot_at_zero]
  obtain ⟨d,e,b,χ,hd,he,rfl⟩ := cover (p:=p) hr.pos hz
  have hq : (advance p δ).Mild m := ⟨hp.valid,hp.freq⟩
  have he' : 0 < F (advance p δ) ℓ e := he
  rw [spin_pointOn, cap hr hq hu _ _ _ hd he', cap hr hp hu _ _ _ hd he,
    ← spin_pointOn, ray_shift hr hp hu]

end

/-!
## Polar rows

Local inversion of polar coordinates centered at the patch. Highlight
the two complex linear combinations ("rows") whose arguments are the
sum and difference of fiber phase and half-longitude. The rows yield
explicit analytic formulas with convenient Taylor expansions.
-/

open Pack ZoomCalc

variable [Zoom]

/-- A row (sign `h = ±1`); here we include an overall half. -/
def row (h : K) (x : Sp) : KC :=
  KC.mk ((x 0 - h*x 3)/2) ((x 2 + h*x 1)/2)

theorem by_rows {x y : Sp} (e : ∀ h, h = 1 ∨ h = -1 → row h x = row h y) : x = y := by
  have p := e 1 (.inl rfl)
  have m := e (-1) (.inr rfl)
  have a := congrArg KC.re p
  have b := congrArg KC.im p
  have c := congrArg KC.re m
  have d := congrArg KC.im m
  simp [row] at a b c d
  ext i
  fin_cases i
  · change x 0 = y 0; linarith
  · change x 1 = y 1; linarith
  · change x 2 = y 2; linarith
  · change x 3 = y 3; linarith

theorem row_smul (h c : K) (x : Sp) : row h (c • x) = c • row h x := by
  ext <;> simp [row] <;> ring

theorem row_phase (h χ : K) (x : Sp) :
    row h (KSpin.phase χ x) = KC.phase χ * row h x := by
  ext <;> simp [row, KSpin.phase, KSpin.asSpin, KSpin.asReal] <;> ring

theorem row_lon {h v : K} (hh : h = 1 ∨ h = -1) (hv : |v| < 1) (φ : K) :
    row h (lonSp φ v) = (K.sqrt (1-h*v)/2) • KC.phase (h*(φ/2)) := by
  let s := K.sqrt (1-v^2)
  let g := K.sqrt ((1+s)/2)
  let k := v/(2*g)
  have hs : 0 < 1-v^2 := sub_pos.mpr (by
    simpa using pow_lt_pow_left₀ hv (abs_nonneg _) (by decide : 2 ≠ 0))
  have sp : 0 < s := K.sqrt_pos.mpr hs
  have gp : 0 < g := K.sqrt_pos.mpr (by positivity)
  have se : s^2 = _ := K.sq_sqrt hs.le
  have ge : g^2 = _ := K.sq_sqrt (by positivity)
  have ke : k^2 = (1-s)/2 := by
    unfold k
    field_simp
    rw [ge]
    linarith only [se]
  have cross : k*(2*g) = v := div_mul_cancel₀ _ (by positivity)
  have root : K.sqrt (1-h*v) = g-h*k := by
    have norm : (g-h*k)^2 = 1-h*v := by
      rcases hh with rfl|rfl <;> linarith only [ge,ke,cross]
    rw [← norm, K.sqrt_sq]
    refine sub_nonneg.mpr (le_of_sq_le_sq ?_ gp.le)
    rcases hh with rfl|rfl <;> linarith only [ge,ke,sp]
  obtain ⟨hv₁,hv₂⟩ := abs_lt.mp hv
  unfold lonSp
  rw [max_eq_right hv₁.le, min_eq_right hv₂.le, root]
  change row h (arr4 (_*g) (_*g) (_*k) (_*k)) = _
  rcases hh with rfl|rfl <;> ext <;> simp [row] <;> ring

variable {p : Post} {ℓ : K}

theorem axes_pointOn [PolarTheory] (d e b χ : K) :
    axes p (pointOn p ℓ d e b χ) =
    KSpin.phase χ ((2*K.sqrt (Ery p ℓ e)) • lonSp (ℓ*d) (ℓ*b)) := by
  rw [pointOn, cone, axes_phase]
  unfold polarPt
  rw [map_smul, axes_eq, frame, mul_inv_rev, spin_mul, spin_inv_spin, ← KS3.az_neg,
    spin_az_lonSp, add_right_comm, add_neg_cancel, zero_add]

theorem sqrt_Ery (hl : 0 < ℓ) (e : K) : ℓ*K.sqrt (Ery p ℓ e) = K.sqrt (F p ℓ e) := by
  calc
    _ = K.sqrt (ℓ^2 * Ery p ℓ e) := by rw [K.sqrt_mul (sq_nonneg _), K.sqrt_sq hl.le]
    _ = _ := by rw [Ery, mul_div_cancel₀ _ (pow_ne_zero _ hl.ne')]

theorem row_pointOn [PolarTheory] (hl : 0 < ℓ)
    {h : K} (hh : h = 1 ∨ h = -1) {e b : K} (he : 0 < F p ℓ e) (hb : |ℓ*b| < 1) (d χ : K) :
    row h (ℓ • axes p (pointOn p ℓ d e b χ)) =
    K.sqrt (F p ℓ e * (1-h*(ℓ*b))) • KC.phase (χ + h*(ℓ*d/2)) := by
  rw [axes_pointOn, row_smul, row_phase, row_smul, row_lon hh hb, smul_smul,
    mul_smul_comm, smul_smul, KC.phase_add, K.sqrt_mul he.le, ← sqrt_Ery hl]
  congr 1
  ring

section
variable (p : Post)

def rwA (x : Sp) (h : K) : K := (axes p x 0 - h*axes p x 3)/2

def rwB (x : Sp) (h : K) : K := (axes p x 2 + h*axes p x 1)/2

variable (ℓ : K) (x : Sp)

def origin : Sp := ℓ⁻¹ • p.Z + x

def ene : K := p.energy x + ℓ*erg x

def freq : K := F p ℓ (ene p ℓ x)

def cross : K :=
  C p * axes p x 3 + ℓ/2 * (axes p x 0 * axes p x 3 - axes p x 1 * axes p x 2)

def lat : K := cross p ℓ x / freq p ℓ x

def denom (h : K) : K := C p + ℓ * rwA p x h

/-- Tangent of a row angle. -/
def tang (h : K) : K := ℓ * rwB p x h / denom p ℓ x h

def phi (h : K) : K := K.arctan (tang p ℓ x h) / ℓ

def lng : K := phi p ℓ x 1 - phi p ℓ x (-1)

def rollIn : K := (phi p ℓ x 1 + phi p ℓ x (-1))/2

theorem row_origin (hl : ℓ ≠ 0) (h : K) :
    row h (ℓ • axes p (origin p ℓ x)) =
    KC.mk (denom p ℓ x h) (ℓ * rwB p x h) := by
  rw [origin, map_add, map_smul, smul_add, smul_inv_smul₀ hl, axes_Z]
  simp [row, denom, rwA, rwB]
  ring_nf

end

theorem atan_mk {a : K} (ha : 0 < a) (b : K) :
    K.sqrt (a^2+b^2) • KC.phase (K.arctan (b/a)) = KC.mk a b := by
  have hs : a^2+b^2 = a^2*(1+(b/a)^2) := by field_simp
  rw [hs, K.sqrt_mul (sq_nonneg _), K.sqrt_sq ha.le]
  have := K.sqrt_one_add_sq_pos (b/a)
  ext <;> simp [K.cos_arctan, K.sin_arctan] <;>
    generalize (1 + (b/a)^2).sqrt = c at * <;> field_simp

variable {m : ℝ}

theorem norm_peg (hp : p.Mild m) (x : Sp) {h : K} (hh : h = 1 ∨ h = -1)
    (hf : freq p ℓ x ≠ 0) :
    freq p ℓ x * (1-h*(ℓ*lat p ℓ x)) = (denom p ℓ x h)^2 + (ℓ * rwB p x h)^2 := by
  rw [lat, show ∀ a b : K, a * (1-h*(ℓ*b)) = a - h*ℓ*(a*b) by intros; ring,
    mul_div_cancel₀ _ hf]
  unfold freq F ene denom rwA rwB cross
  rw [e_eq, erg_eq, pair_axes p, ← C_sq hp]
  rcases hh with rfl|rfl <;> ring

theorem invert [PolarTheory] (hp : p.Mild m) (hl : 0 < ℓ) (x : Sp)
    (hf : 0 < freq p ℓ x)
    (hb : |ℓ*lat p ℓ x| < 1)
    (hd : ∀ h : K, h = 1 ∨ h = -1 → 0 < denom p ℓ x h) :
    origin p ℓ x = pointOn p ℓ (lng p ℓ x) (ene p ℓ x) (lat p ℓ x) (ℓ * rollIn p ℓ x) := by
  apply (axes p).injective
  apply smul_right_injective _ hl.ne'
  apply by_rows
  intro h hh
  have eq : ℓ * rollIn p ℓ x + h*(ℓ * lng p ℓ x/2) = K.arctan (tang p ℓ x h) := by
    calc
      _ = ℓ * phi p ℓ x h := by
        rcases hh with rfl|rfl <;> unfold rollIn lng <;> ring
      _ = _ := mul_div_cancel₀ _ hl.ne'
  rw [row_origin _ _ _ hl.ne', row_pointOn hl hh (e:=ene p ℓ x) hf hb, eq,
    ← freq, norm_peg hp x hh hf.ne', tang, atan_mk (hd h hh)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Post.Warp
