module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.PowerAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Tide.Expansion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Radial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Wide upgrade: the comparator

Combine mass and wave inputs to give a jointly regular profile family in
the far chart (and a high-regularity proxy on the middle ramp). They
support a model-accurate comparison at the strong decay rate.
Cf. CLK W5.

## Double null projection

Small symmetric row-preserving perturbations preserve DN gauge except for the
`dy` eikonal equation. Replace the `dt²` component to impose it exactly.
This implements the prescription of working in DN variables (lapse, shift,
screen metric): changing `dt²` does not change the components detailing those
variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Tide

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

section
open SmoothBranching.Extensions
open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

section
open Far _root_.Matrix

/-- Off-diagonal inverse optical component. -/
def red (x : V 4) (m : Mat 4 4) : ℝ :=
  bil m⁻¹ (dt x) (dy x)

def tint (x : V 4) (m : Mat 4 4) : ℝ :=
  bil m⁻¹ (dy x) (dy x) / red x m ^ 2

def project (x : V 4) (m : Mat 4 4) : Mat 4 4 :=
  m + tint x m • vecMulVec (dt x) (dt x)

variable {x : V 4} {m : Mat 4 4} {k : ℕ∞ω}

lemma fixed (h : DN m x) : project x m = m := by
  simp [project, tint, h.null_y]

lemma cd_red (h : DN m x) : ContDiffAt ℝ k (Function.uncurry red) (x, m) :=
  (contDiffAt_snd.matrix_inv h.det_ne).bil
    ((contDiffAt_dt h.sp_ne).comp (x, m) contDiffAt_fst)
    ((contDiffAt_dy h.sp_ne).comp (x, m) contDiffAt_fst)

lemma cd_outer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E → V 4} {p} (hv : ContDiffAt ℝ k v p) (hw : ContDiffAt ℝ k w p) :
    ContDiffAt ℝ k (fun p => vecMulVec (v p) (w p)) p :=
  contDiffAt_matrix.mpr fun i j =>
    (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hw j)

lemma cd_project (h : DN m x) : ContDiffAt ℝ k (Function.uncurry project) (x, m) := by
  have d : ContDiffAt ℝ k (dt ∘ Prod.fst) (x, m) :=
    (contDiffAt_dt h.sp_ne).comp (x, m) contDiffAt_fst
  have y : ContDiffAt ℝ k (dy ∘ Prod.fst) (x, m) :=
    (contDiffAt_dy h.sp_ne).comp (x, m) contDiffAt_fst
  exact contDiffAt_snd.add ((((contDiffAt_snd.matrix_inv h.det_ne).bil y y).div
    ((cd_red h).pow 2) (pow_ne_zero 2 h.pos.ne')).smul (cd_outer d d))

lemma scale_project {R} (hR : 0 < R) (hx : sp x ≠ 0) :
    pull (project (Static.dil R x) m) (D R) = project x (pull m (D R)) := by
  have t : tint (Static.dil R x) m = tint x (pull m (D R)) := by
    unfold tint red
    rw [Gate.dt_dil hR hx, Gate.dy_dil hR hx, bil_smul_smul, bil_smul_right,
      bil_inv_pull _ (D_det hR), bil_inv_pull _ (D_det hR),
      mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hR.ne')]
  rw [project, project, t, add_pull, smul_pull, pull_vecMulVec, ← Gate.dt_dil hR hx]

/-- Outgoing null-row constraint. -/
def Row (x : V 4) (m : Mat 4 4) : Prop :=
  ∀ v, dt x ⬝ᵥ v = 0 → bil m (Pi.single 0 1) v = 0

lemma null_dt (hx : sp x ≠ 0) (hl : Lorentz m) (hr : Row x m) :
    bil m⁻¹ (dt x) (dt x) = 0 := by
  have h := hr ((dt x ⬝ᵥ m⁻¹ *ᵥ dt x) • (m⁻¹ *ᵥ dy x) -
    (dt x ⬝ᵥ m⁻¹ *ᵥ dy x) • (m⁻¹ *ᵥ dt x)) (by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, mul_comm]
      exact sub_self _)
  rw [bil_sub_right, bil_smul_right, bil_smul_right,
    hl.bil_raise_right, hl.bil_raise_right, dotProduct_single_one, dotProduct_single_one,
    dy_zero hx, dt_zero hx, mul_zero, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _)

lemma bil_project (p q : V 4) :
    bil (project x m) p q =
      bil m p q + tint x m * (dt x ⬝ᵥ p * dt x ⬝ᵥ q) := by
  rw [project, add_bil, smul_bil, bil_vecMulVec]

lemma dn_aux (hx : sp x ≠ 0) (hl : Lorentz m) (hr : Row x m)
    (hp : 0 < red x m) (hl' : Lorentz (project x m)) :
    DN (project x m) x := by
  let n := project x m
  have resolvent (p q : V 4) :
      bil n⁻¹ p q = bil m⁻¹ p q - tint x m *
        (bil m⁻¹ (dt x) p * bil n⁻¹ (dt x) q) := by
    rw [hl.inv.bil_comm p q]
    unfold bil
    rw [← hl.bil_raise_left, ← hl'.bil_raise_right, eq_sub_iff_add_eq, bil_project]
  have same (q) : bil n⁻¹ (dt x) q = bil m⁻¹ (dt x) q := by
    rw [resolvent, null_dt hx hl hr, zero_mul, mul_zero, sub_zero]
  refine ⟨hl', hx, (same _).trans (null_dt hx hl hr), ?_, (same _).symm ▸ hp, ?_⟩
  · rw [resolvent, same, tint, ← sq]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')).symm
  · rw [← bil_single (project x m), bil_project,
      dotProduct_single_one, dt_zero hx, mul_zero, mul_zero, add_zero]
    exact hr _ (by rw [dotProduct_single_one, dt_zero hx])

lemma dn_project (h : DN m x) :
    ∀ᶠ p in 𝓝 (x, m), p.2.IsSymm → Row p.1 p.2 → DN (project p.1 p.2) p.1 := by
  have e := h.toLorentz.eventually_symm
  have c : Tendsto (Function.uncurry project) (𝓝 (x, m)) (𝓝 m) := by
    simpa [Function.uncurry, fixed h] using (cd_project (k := 0) h).continuousAt.tendsto
  filter_upwards [continuousAt_fst.eventually (Far.isOpen_domain.mem_nhds h.sp_ne),
    continuousAt_snd.eventually e,
    (cd_red (k := 0) h).continuousAt.eventually (lt_mem_nhds h.pos), c.eventually e]
    with p hx hl hp hl' hs hr
  apply dn_aux hx (hl hs) hr hp
  apply hl'
  exact hs.add (IsSymm.smul (transpose_vecMulVec ..) _)

/-- Identity derivative in any direction satisfying the incoming constraint. -/
lemma project_velocity (h : DN m x) (v : Mat 4 4) (hv : bil v (N m x) (N m x) = 0) :
    HasDerivAt (fun s : ℝ => project x (m + s • v)) v 0 := by
  let f := fun s : ℝ => m + s • v
  have e : f 0 = m := by simp [f]
  have d : HasDerivAt f v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add m
  have b (p q : V 4) : HasDerivAt (fun s => bil (f s)⁻¹ p q)
      (-bil v (m⁻¹ *ᵥ p) (m⁻¹ *ᵥ q)) 0 := by
    have h' := (d.matrix_inv (e.symm ▸ h.det_ne)).bil (hasDerivAt_const _ p)
      (hasDerivAt_const _ q)
    rw [bil_mulVec_left, bil_mulVec_right, h.toLorentz.inv.isSymm.eq]
    simpa only [e, neg_bil, bil_zero_left, bil_zero_right, add_zero] using h'
  have hv' : bil v (m⁻¹ *ᵥ dy x) (m⁻¹ *ᵥ dy x) = 0 := by
    rw [N, bil_smul_smul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (inv_ne_zero h.pos.ne'))
  have t : HasDerivAt (fun s => tint x (f s)) 0 0 := by
    have h' := (b (dy x) (dy x)).div ((b (dt x) (dy x)).pow 2) (by
      simp only [Pi.pow_apply, e]; exact pow_ne_zero _ h.pos.ne')
    simpa [e, hv', h.null_y] using! h'
  simpa only [zero_smul, add_zero] using! d.add (t.smul_const (vecMulVec (dt x) (dt x)))

end

open Far.Model
open Far.Model renaming rescale → down

/-! ## Static profile with detached entropy -/

section
open Static Static.Raw

-- In Static.h and the ramp bottom, detach -z log z using
-- p=(1/R, (log R)/R); now smooth through p=0.

def entropyInput (p : Param) (x : V 3) : ℝ :=
  2 * (p.2 - p.1 * (Real.log 2 - Real.log (rad x))) / rad x

def β (p : Param) (x : V 3) : ℝ :=
  profF (z p.1 x) (entropyInput p x)

def length (p : Param) (x : V 4) : ℝ :=
  profL (z p.1 (sp x)) (entropyInput p (sp x)) (x 0)

def lapse (p : Param) (x : V 4) : ℝ :=
  let t := z p.1 (sp x)
  alpha t * (1 - t * x 0 / length p x) / (1 - t * x 0)

def fund (p : Param) : Met := fun x =>
  lapse p x • (Matrix.vecMulVec (dt x) (dyScaled x) +
    Matrix.vecMulVec (dyScaled x) (dt x)) +
  (length p x ^ 2) • ((jacmat ang x)ᵀ * jacmat ang x)

def slide (G : ℝ) (p : Param) : Map4 := fun x =>
  tx ((1 - x 0) * β p (sp x) + x 0 * G) (sp x)

variable {G R : ℝ} {x : V 4} {p : Param}

lemma entropy_par (R : ℝ) (s : V 3) :
    entropyInput (par R) s = entropy (z R⁻¹ s) := by
  simp only [entropyInput, par]
  rw [z, ← div_eq_mul_inv, entropy_div, entropy_div, entropy]
  ring

lemma β_par (R : ℝ) : β (par R) = F R⁻¹ := by
  funext s
  rw [β, entropy_par]
  rfl

lemma length_par (R : ℝ) : length (par R) = Static.L R⁻¹ := by
  funext x
  rw [length, entropy_par]
  rfl

lemma fund_par (R : ℝ) : fund (par R) = h R⁻¹ := by
  unfold fund lapse
  rw [length_par]
  rfl

lemma slide_par (R : ℝ) : slide G (par R) = ramp R⁻¹ G := by
  unfold slide
  rw [β_par]
  rfl

lemma par_start : par 0 = 0 := by simp [par]

lemma length_zero : length 0 = Static.L 0 := by simpa [par_start] using length_par 0

lemma fund_zero : fund 0 = h 0 := by simpa [par_start] using fund_par 0

lemma slide_zero : slide G 0 = ramp 0 G := by simpa [par_start] using slide_par (G := G) 0

lemma z_down (hR : 0 < R) (s : V 3) :
    z p.1 (R • s) = z (down R p).1 s := by
  rw [z, z, rad_smul, abs_of_pos hR, down]
  dsimp only
  ring

lemma entropy_down (hR : 0 < R) (s : V 3) :
    entropyInput p (R • s) = entropyInput (down R p) s := by
  rw [entropyInput, entropyInput, rad_smul, abs_of_pos hR]
  by_cases hs : rad s = 0
  · simp [hs]
  rw [Real.log_mul hR.ne' hs, down]
  dsimp only
  ring

lemma slide_down (hR : 0 < R) :
    slide G p ∘ dil R = dil R ∘ slide G (down R p) := by
  funext y
  simp only [Function.comp_apply, slide, dil_tx, dil_zero, sp_dil, β,
    z_down hR, entropy_down hR]

lemma length_down (hR : 0 < R) :
    length p (dil R x) = length (down R p) x := by
  simp only [length, sp_dil, z_down hR, entropy_down hR, dil_zero]

lemma lapse_down (hR : 0 < R) :
    lapse p (dil R x) = lapse (down R p) x := by
  simp only [lapse, sp_dil, z_down hR, length_down hR, dil_zero]

lemma fund_bil (hx : sp x ≠ 0) (v w : V 4) :
    bil (fund p x) v w =
      lapse p x * ((Far.dt x ⬝ᵥ v) * (rad (sp x) * (Far.dy x ⬝ᵥ w)) +
        (rad (sp x) * (Far.dy x ⬝ᵥ v)) * (Far.dt x ⬝ᵥ w)) +
      length p x ^ 2 * (fderiv ℝ ang x v ⬝ᵥ fderiv ℝ ang x w) := by
  simp only [fund, add_bil, smul_bil, bil_vecMulVec, dt_dot hx, dyScaled_dot hx, bil_ang]

lemma fund_row (hx : sp x ≠ 0) : Row x (fund p x) := by
  intro v e
  rw [fund_bil hx, e]
  simp [Far.dt_zero hx, show fderiv ℝ ang x (Pi.single 0 1) = 0 from da_v hx]

lemma fund_symm (hx : sp x ≠ 0) : (fund p x).IsSymm := by
  refine isSymm_iff_bil.mpr fun v w => ?_
  rw [fund_bil hx, fund_bil hx, dotProduct_comm (fderiv ℝ ang x v)]
  ring

lemma fund_down (hR : 0 < R) (hx : sp x ≠ 0) :
    Coord.pullback (dil R) (fund p) x = fund (down R p) x := by
  refine bil_ext fun v w => ?_
  rw [pull_bil, fund_bil (ne_dil hR.ne' hx), fund_bil hx]
  simp only [lapse_down hR, length_down hR, dt_dil hR hx, dy_dil hR hx, da_dil hR hx,
    sp_dil, rad_smul, abs_of_pos hR]
  field_simp

lemma cd_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {a b : E → ℝ}
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (h : RootRange (a p) (b p)) :
    ContDiffAt ℝ ∞ (fun q => root (a q) (b q)) p :=
  h.cd.comp (g := Function.uncurry root) p (ha.prodMk hb)

lemma cd_static (G : ℝ) (hx : Zone 0 x) :
    ContDiffAt ℝ ∞ (Function.uncurry fund) (0, x) ∧
    ContDiffAt ℝ ∞ (Function.uncurry (slide G)) (0, x) := by
  let o : Param × V 4 := (0, x)
  have ns := (rad_pos_iff.mpr hx.sp_ne).ne'
  have s : ContDiffAt ℝ ∞ (fun q => sp q.2) o := contDiffAt_snd.sp
  have Y : ContDiffAt ℝ ∞ (fun q => q.2 0) o := contDiffAt_pi.mp contDiffAt_snd 0
  have dr := (contDiffAt_rad hx.sp_ne).comp o s
  have a : ContDiffAt ℝ ∞ (fun q => z q.1.1 (sp q.2)) o :=
    (contDiffAt_const.mul contDiffAt_fst.fst).div dr ns
  have b : ContDiffAt ℝ ∞ (fun q => entropyInput q.1 (sp q.2)) o :=
    (contDiffAt_const.mul (contDiffAt_fst.snd.sub
      (contDiffAt_fst.fst.mul (contDiffAt_const.sub (dr.log ns))))).div dr ns
  have tiny : Tiny (z o.1.1 (sp o.2)) := hx.outer.tiny
  have eb : entropyInput o.1 (sp o.2) = entropy (z o.1.1 (sp o.2)) := by
    simp [o, entropyInput, z, entropy_zero]
  have one : ContDiffAt ℝ ∞ (fun _ => (1 : ℝ)) o := contDiffAt_const
  have t : ContDiffAt ℝ ∞ (fun q => tort (z q.1.1 (sp q.2)) (entropyInput q.1 (sp q.2))) o := by
    have g := (one.add (a.div_const 4)).pow 2
    exact (g.add (a.mul ((g.sub a).log (by simp [o, z])))).add b
  constructor
  · have ay := a.mul Y
    have hy := one.sub ay
    have ny := (tiny.one_sub_Y_pos hx.2).ne'
    have l : ContDiffAt ℝ ∞ (Function.uncurry length) o :=
      ay.add (cd_root ay (hy.add (Y.mul ((t.div_const 2).add (a.mul (hy.log ny))))) (by
        rw [eb]; exact tiny.L_range hx.2))
    have α := ((one.add (a.div_const 4)).pow 3).div (one.sub (a.div_const 4))
      tiny.one_sub_quarter_pos.ne'
    have lp : ContDiffAt ℝ ∞ (Function.uncurry lapse) o :=
      (α.mul (one.sub (ay.div l (show length 0 x ≠ 0 by
        rw [length_zero]; exact hx.L_pos.ne')))).div hy ny
    have dc := ang_cd hx.sp_ne
    have dt' : ContDiffAt ℝ ∞ (fun q => dt q.2) o :=
      contDiffAt_const.tx ((dr.inv ns).neg.smul (dc.comp (g := ang) o contDiffAt_snd))
    have dy : ContDiffAt ℝ ∞ (fun q => dyScaled q.2) o :=
      contDiffAt_const.add (Y.smul dt')
    have j := (dc.jacmat (by simp : ∞+1 ≤ ∞)).comp o contDiffAt_snd
    exact (lp.smul ((cd_outer dt' dy).add (cd_outer dy dt'))).add
      ((l.pow 2).smul (j.matrix_transpose.matrix_mul j))
  · have r := cd_root a (((t.div_const 2).sub b).sub a) (by
      rw [eb]; exact tiny.F_range)
    have g : ContDiffAt ℝ ∞ (fun q => β q.1 (sp q.2)) o :=
      (a.add r).inv (by rw [eb]; exact tiny.F_denom_pos.ne')
    exact (((one.sub Y).mul g).add (Y.mul contDiffAt_const)).tx s

end

/-! ## Sharp and coarse comparisons

`transfer` brings far profile pairs into the physical ramp.
`rise` compares static profiles, yielding the `Unison` estimate.
-/

section

variable {k : ℕ∞ω} {w : ℝ → ℝ} {x : V 4} {G : ℝ}

lemma middle_zone (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) : Static.Zone 0 x :=
  ⟨Static.outer_zero.mpr hx.2, by
    have h := hx.1
    constructor
    · linarith [h.1, hG.2]
    · linarith [h.2, hG.2]⟩

lemma transfer [Static.API] (hk : k ≤ ∞) (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G)
    {r s : ℝ → Map4} {u v : ℝ → Met}
    (hr : Pair (k+1) atTop w r s (ramp 0 G) x)
    (hu : Pair (k+1) atTop w u v (Static.h 0) (ramp 0 G x)) :
    Pair k atTop w
      (fun R => Coord.pullback (r R) (Far.phys (u R)))
      (fun R => Coord.pullback (s R) (Far.phys (v R)))
      (rampMet 0 G) x := by
  have a := ramp_flat hG.1 hG.2.le hx
  let c := fun x => (Far.y x)⁻¹ ^ 2
  have p : ContDiffAt ℝ (k+1) c (ramp 0 G x) :=
    ((Far.contDiffAt_y a.zone.sp_ne).inv (Far.y_pos.mpr a.zero_pos).ne').pow 2
  exact hr.pullMetric (((Pair.refl p.tendsCAt).prod hu).post (contDiffAt_fst.smul contDiffAt_snd)
    (add_le_add_left hk 1)) hk

variable {q : ℝ → Param}

lemma rise {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Param → V 4 → E} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (0, x))
    (hq : Small atTop w1 q) :
    Pair ∞ atTop w1 (fun _ => f 0) (fun R => f (q R)) (f 0) x where
  left := (tendsCAt_fixed.prodMk tendsCAt_id).post hf
  right := ((tendsCAt_const hq.1).prodMk tendsCAt_id).post hf
  track := first (by decide) hf hq.1 hq.2

lemma rise_slide (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) (hq : Small atTop w1 q) :
    Pair ∞ atTop w1 (fun _ => ramp 0 G) (fun R => slide G (q R)) (ramp 0 G) x := by
  rw [← slide_zero]
  exact rise (cd_static G (middle_zone hG hx)).2 hq

lemma rise_fund (hx : Static.Zone 0 x) (hq : Small atTop w1 q) :
    Pair ∞ atTop w1 (fun _ => Static.h 0) (fun R => fund (q R)) (Static.h 0) x := by
  rw [← fund_zero]
  exact rise (cd_static 0 hx).1 hq

end

public theorem makeUnison [Static.API] : Unison := by
  constructor
  intro m G hm hG x hx j
  have a := ramp_flat hG.1 hG.2.le hx
  have s : Small atTop w1 (fun R => par (R / m)) := by
    have t : Tendsto (fun R => R / m) atTop atTop := tendsto_id.atTop_div_const hm
    refine ⟨par_limit.comp t, ?_⟩
    convert (par_thin.comp t).const_smul (√m) using 1
    · funext R
      rw [w1, Function.comp_apply, smul_smul, ← Real.sqrt_mul hm.le, mul_div_cancel₀ _ hm.ne']
    · rw [smul_zero]
  have p := transfer (k := ∞) le_rfl hG hx (rise_slide hG hx s) (rise_fund a.zone s)
  refine (p.track.of_le (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).congr
    (.of_forall fun _ => rfl) ?_
  filter_upwards [a.at_scale hm.le tendsto_id, tendsto_fst.eventually (eventually_gt_atTop 0)]
    with ⟨R, y⟩ b (hR : 0 < R)
  change OnRamp (m / R) G y at b
  rw [slide_par, fund_par, inv_div]
  simpa only [mul_div_cancel₀ _ hR.ne'] using! (b.scale_ramp hR).symm

abbrev Knobs := Param × ℝ

def mix (m : ℝ) (p : Param) : Knobs := (m • p, p.1)
def run (m R : ℝ) : Knobs := mix m (par R)

lemma coarse (m : ℝ) : Small atTop w1 (fun R => (run m R).1) :=
  (show Small atTop w1 par from ⟨par_limit, par_thin⟩).mass m

lemma run_limit (m : ℝ) : Tendsto (run m) atTop (𝓝 0) :=
  (coarse m).1.prodMk_nhds par_limit.fst_nhds

/-- Combine exact comparison on static knobs and comparison of first
variations in the pulse knob, to track at joint knobs. -/
lemma sharp {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {k : ℕ∞ω} {x : X} {g f : Knobs → X → E} {v : X → E}
    (hk : k ≠ ω)
    (hg : ContDiffAt ℝ (k+1+1) (Function.uncurry g) (0, x))
    (hf : ContDiffAt ℝ (k+1+1) (Function.uncurry f) (0, x))
    (ha : ∀ᶠ p : ℝ × X in atTop ×ˢ 𝓝 x, f (par p.1, 0) p.2 = g (par p.1, 0) p.2)
    (hb : ∀ᶠ y in 𝓝 x, f 0 y = g 0 y ∧
      HasDerivAt (fun t => f (0, t) y - g (0, t) y) (v y) 0)
    (m : ℝ) :
    Tracks k atTop w3 (fun R => g (run m R) + R⁻¹ • v)
      (fun R => f (run m R)) x := by
  have hp : Small atTop (fun R => √(w3 R)) par := ⟨par_limit, par_decay⟩
  have h := blend (f := fun q y => f q y - g q y) (v := v) (r := fun R => R⁻¹) hk
    (hf.sub hg) hp ⟨hp.1.fst_nhds, hp.2.fst_nhds⟩
    (ha.mono fun _ e => sub_eq_zero.mpr e)
    (hb.mono fun _ e => ⟨sub_eq_zero.mpr e.1, e.2⟩) m
  refine h.congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0)]
    with ⟨R, y⟩ (hR : 0 < R)
  dsimp only
  rw [Real.sq_sqrt (by unfold w3; positivity), sub_sub]
  rfl

lemma atZone {x : V 4} (hx : Static.Zone 0 x) :
    ∀ᶠ p : ℝ × V 4 in atTop ×ˢ 𝓝 x, Static.Zone p.1⁻¹ p.2 := by
  have t : Tendsto (fun p : ℝ × V 4 => 20000 * p.1⁻¹)
      (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    simpa using! (tendsto_const_nhds (x := (20000 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp tendsto_fst)
  filter_upwards [tendsto_snd.eventually hx.eventually,
    t.eventually_lt (((continuous_rad.comp continuous_sp).tendsto x).comp tendsto_snd)
      hx.outer.rad_pos, tendsto_fst.eventually (eventually_gt_atTop 0)] with p a b c
  exact ⟨⟨(inv_pos.mpr c).le, b⟩, a.2⟩

/-! ## Combined DN profile -/

structure Song where
  b : Bass
  ν : Met
  ν' : Met
  trial : ℝ → Met
  h : Pulse b ν ν' trial

namespace Song

variable (s : Song) {x : V 4} {G : ℝ}

-- At knobs (p,t) add to the detached static profile either the wave
-- displacement itself (line) or its nonlinear trial (raw). Tuned is
-- line projected back to exact DN shape; specializes to form.

def line (q : Knobs) : Met := fund q.1 + q.2 • s.ν
def tuned (q : Knobs) : Met := fun x => project x (s.line q x)
def raw (q : Knobs) : Met := fund q.1 + (s.trial q.2 - s.trial 0)
def form : Form := s.tuned ∘ mix s.b.m
def path := run s.b.m
def rail (G R : ℝ) := slide G (s.path R).1

lemma line_zero : s.line 0 = Static.h 0 := by simp [line, fund_zero]
lemma raw_zero : s.raw 0 = Static.h 0 := by simp [raw, fund_zero]

lemma fixed_tuned [Static.API] (hx : Static.Zone 0 x) : s.tuned 0 x = Static.h 0 x := by
  rw [tuned, line_zero]
  exact fixed hx.zoneFacts.dn

lemma fixed_raw (hx : x ∈ channel) (t : ℝ) : s.raw (0, t) x = s.trial t x := by
  simp [raw, fund_zero, s.h.trial_zero hx, add_comm (Static.h 0 x)]

lemma cd_fund (hx : x ∈ pier) :
    ContDiffAt ℝ 800 (fun p : Knobs × V 4 => fund p.1.1 p.2) (0, x) :=
  ((cd_static 0 (zone_pier hx)).1.of_le (by decide)).comp ((0 : Knobs), x)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma cd_line (hx : x ∈ pier) :
    ContDiffAt ℝ 800 (Function.uncurry s.line) (0, x) :=
  (cd_fund hx).add (contDiffAt_fst.snd.smul ((s.h.cd hx).comp ((0 : Knobs), x) contDiffAt_snd))

lemma cd_tuned [Static.API] (hx : x ∈ pier) :
    ContDiffAt ℝ 800 (Function.uncurry s.tuned) (0, x) := by
  have d : Far.DN (s.line 0 x) x := by rw [line_zero]; exact (zone_pier hx).zoneFacts.dn
  exact (cd_project d).comp (g := Function.uncurry project) (0, x)
    (contDiffAt_snd.prodMk (s.cd_line hx))

lemma cd_raw (hx : x ∈ channel) :
    ContDiffAt ℝ 800 (Function.uncurry s.raw) (0, x) :=
  (cd_fund (channel_pier hx)).add
    (((s.h.trial_cd hx).comp ((0 : Knobs), x) (contDiffAt_fst.snd.prodMk contDiffAt_snd)).sub
      ((s.h.trial_cd hx).comp ((0 : Knobs), x) (contDiffAt_const.prodMk contDiffAt_snd)))

lemma dn [Static.API] (hx : x ∈ channel) :
    ∀ᶠ p in 𝓝 ((0 : Knobs), x), Far.DN (s.tuned p.1 p.2) p.2 := by
  have hy := channel_pier hx
  have d : Far.DN (s.line 0 x) x := by rw [line_zero]; exact (zone_pier hy).zoneFacts.dn
  filter_upwards [((contDiffAt_snd.prodMk (s.cd_line hy)).continuousAt).eventually
      (dn_project d), continuousAt_snd.eventually (isOpen_channel.mem_nhds hx)]
      with ⟨q, x⟩ h hx
  refine h ((fund_symm hx.1).add ((s.h.symm hx).smul q.2)) ?_
  intro v hv
  change bil (fund q.1 x + q.2 • s.ν x) _ _ = _
  rw [add_bil, smul_bil, fund_row hx.1 v hv, s.h.outgoing hx v hv, mul_zero, add_zero]

lemma down_mass (p : Param) (m R : ℝ) : down R (m • p) = m • down R p := by
  ext <;> simp [down] <;> ring

lemma line_down (hx : x ∈ channel) {R : ℝ} (hR : 0 < R) (q : Knobs) :
    Coord.pullback (Static.dil R) (s.line q) x =
      s.line (down R q.1, R⁻¹ * q.2) x := by
  have a := s.h.scale hx hR
  have b := fund_down (p := q.1) hR hx.1
  unfold Coord.pullback at *
  simp only [line, Pi.add_apply, Pi.smul_apply]
  rw [add_pull, smul_pull, a, b, smul_smul, mul_comm]

lemma form_down (hx : x ∈ channel) {R : ℝ} (hR : 0 < R) (p : Param) :
    Coord.pullback (Static.dil R) (s.form p) x = s.form (down R p) x := by
  have a := s.line_down hx hR (mix s.b.m p)
  rw [Coord.pullback, jac_dil] at a
  simp only [Coord.pullback, form, Function.comp_apply, tuned, jac_dil]
  rw [scale_project hR hx.1, a, mix, mix, down_mass]
  rfl

lemma channel_of_unit (hx : sp x ≠ 0) (hy : x 0 ∈ Ioo 0 1) : x ∈ channel :=
  ⟨hx, hy.1, hy.2.trans (by norm_num)⟩

lemma mix_zero (m : ℝ) : mix m 0 = 0 := by simp [mix]

lemma regular [Static.API] : Regular s.form where
  cd {x} hx hy := by
    have hp : x ∈ pier := ⟨hx, hy.1, hy.2.trans (by norm_num)⟩
    have c : ContDiffAt ℝ 800 (fun p : Param × V 4 => (mix s.b.m p.1, p.2)) (0, x) :=
      (((contDiffAt_const (c := s.b.m)).smul contDiffAt_fst).prodMk
        contDiffAt_fst.fst).prodMk contDiffAt_snd
    have d : ContDiffAt ℝ 800 (Function.uncurry s.tuned) (mix s.b.m 0, x) := by
      rw [mix_zero]; exact s.cd_tuned hp
    exact (d.comp ((0 : Param), x) c).of_le (show 100 ≤ (800 : ℕ∞ω) by decide)
  flat hx hy := by
    rw [form, Function.comp_apply, mix_zero]
    exact s.fixed_tuned (zone_pier (channel_pier (channel_of_unit hx hy)))
  scale hx hy hR := by
    filter_upwards [continuousAt_snd.eventually (isOpen_channel.mem_nhds (channel_of_unit hx hy))]
      with p hp
    exact s.form_down hp hR _

lemma tends_tuned [Static.API] (hx : x ∈ channel) :
    TendsCAt 800 atTop (s.tuned ∘ s.path) (Static.h 0) x := by
  have ht := ((tendsCAt_const (run_limit s.b.m)).prodMk tendsCAt_id).post
    (s.cd_tuned (channel_pier hx))
  exact ht.congr (.of_forall fun _ => rfl)
    ((zone_pier (channel_pier hx)).eventually.mono fun _ => s.fixed_tuned)

lemma tends_rail (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) :
    TendsCAt ∞ atTop (s.rail G) (ramp 0 G) x :=
  (rise_slide hG hx (coarse _)).right

lemma approach [Static.API] (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) :
    ∀ᶠ p : ℝ × V 4 in atTop ×ˢ 𝓝 x, s.rail G p.1 p.2 ∈ channel :=
  (s.tends_rail hG hx).tendsto.eventually
    (isOpen_channel.mem_nhds (ramp_channel hG hx))

lemma gauge [Static.API] (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) :
    ∀ᶠ p : ℝ × V 4 in atTop ×ˢ 𝓝 x,
      Far.DN (s.form (par p.1) (s.rail G p.1 p.2)) (s.rail G p.1 p.2) :=
  (((run_limit s.b.m).comp tendsto_fst).prodMk_nhds (s.tends_rail hG hx).tendsto).eventually
    (s.dn (ramp_channel hG hx))

/-! ## Metric comparisons in the sharp weight -/

lemma tuned_sharp [Static.API] (hx : x ∈ channel) :
    Tracks 301 atTop w3 (s.line ∘ s.path) (s.tuned ∘ s.path) x := by
  have hp := channel_pier hx
  apply sharp (g := fun q => fund q.1) (f := s.tuned) (v := s.ν)
    (by decide) ((cd_fund hp).of_le (by decide)) ((s.cd_tuned hp).of_le (by decide))
  · filter_upwards [atZone (zone_pier hp)] with ⟨R, x⟩ h
    simpa only [tuned, line, fund_par, zero_smul, add_zero] using fixed h.zoneFacts.dn
  · filter_upwards [isOpen_channel.mem_nhds hx] with y hy
    have h := zone_pier (channel_pier hy)
    constructor
    · simpa only [Prod.fst_zero, fund_zero] using s.fixed_tuned h
    · have v := project_velocity h.zoneFacts.dn (s.ν y) (by
        rw [h.zoneFacts.N, bil_neg_neg]
        exact s.h.incoming hy)
      simp only [tuned, line, Pi.add_apply, Pi.smul_apply, fund_zero]
      exact v.sub_const _

lemma raw_sharp (hx : x ∈ channel) :
    Tracks 301 atTop w3 (s.line ∘ s.path) (s.raw ∘ s.path) x := by
  apply sharp (g := fun q => fund q.1) (f := s.raw) (v := s.ν) (by decide)
    ((cd_fund (channel_pier hx)).of_le (by decide)) ((s.cd_raw hx).of_le (by decide))
  · exact .of_forall fun _ => by simp [raw]
  · filter_upwards [isOpen_channel.mem_nhds hx] with y hy
    constructor
    · simp [raw]
    · simp_rw [s.fixed_raw hy]
      exact (s.h.vel hy).sub_const _

def middle (G : ℝ) (q : Knobs) : Met :=
  Coord.pullback (slide G q.1) (Far.phys (s.raw q))

lemma comparison [Static.API] (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) :
    Pair 300 atTop w3 (s.middle G ∘ s.path) (target s.form (s.rail G)) (rampMet 0 G) x := by
  have y := ramp_channel hG hx
  have t : TendsCAt 800 atTop (s.raw ∘ s.path) (s.raw 0) (ramp 0 G x) :=
    ((tendsCAt_const (run_limit s.b.m)).prodMk tendsCAt_id).post (s.cd_raw y)
  rw [s.raw_zero] at t
  exact transfer (u := s.raw ∘ s.path) (v := s.tuned ∘ s.path) (by decide) hG hx
    (Pair.refl ((s.tends_rail hG hx).of_le (by decide)))
    ⟨t.of_le (by decide), (s.tends_tuned y).of_le (by decide),
      (s.raw_sharp y).symm.trans (s.tuned_sharp y)⟩

/-! ## High-regularity proxy

Use the high-regularity proxy of the wave and the same dilationally
covariant static component and ramp. -/

open Gate

def full (R : ℝ) : Met := fund (s.path R).1 + cloth R s.ν'

def proxy (G : ℝ) : Met :=
  Coord.pullback (s.rail G 1) (Far.phys (fund (s.path 1).1 + s.ν'))

lemma undress (R : ℝ) : down R (s.path 1).1 = (s.path R).1 := by
  rw [path, run, run, mix, mix, down_mass]
  simp [par, down]

/-- The proxy scaled is the scaled-coordinate ramp pullback with
static background and wave proxy scaled separately. -/
lemma status [Static.API] (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) :
    ∀ᶠ p : ℝ × V 4 in atTop ×ˢ 𝓝 x,
      Coord.pullback (s.rail G p.1) (Far.phys (s.full p.1)) p.2 = scale p.1 (s.proxy G) p.2 ∧
      (scale p.1 (s.proxy G) p.2).IsSymm := by
  filter_upwards [s.approach hG hx,
    (s.tends_rail hG hx).eventually_differentiableAt (by decide),
    tendsto_fst.eventually (eventually_gt_atTop 0)]
    with ⟨R, y⟩ hy (d : DifferentiableAt ℝ (s.rail G R) y) (hR : 0 < R)
  dsimp only at hy ⊢
  have e : s.rail G 1 ∘ Static.dil R = Static.dil R ∘ s.rail G R := by
    rw [rail, slide_down hR, undress]
    rfl
  have a : adapt R (s.rail G 1) = s.rail G R := by
    rw [adapt, e]; exact funext fun _ => inv_dil hR _
  have d₁ : DifferentiableAt ℝ (s.rail G 1) (Static.dil R y) := by
    have e₁ : s.rail G 1 = (Static.dil R ∘ s.rail G R) ∘ Static.dil R⁻¹ := by
      rw [← e]; funext; simp only [Function.comp_apply, dil_inv hR]
    rw [e₁]
    refine DifferentiableAt.comp _ ?_ (dil_diff _ _)
    rw [inv_dil hR]
    exact (dil_diff _ _).comp _ d
  have h := fund_down (p := (s.path 1).1) hR hy.1
  rw [undress] at h
  set z := s.rail G R y
  have E : cloth R (fund (s.path 1).1 + s.ν') z = s.full R z := by
    rw [full, Pi.add_apply, ← h]
    exact add_pull _ _ _
  rw [proxy, pull_adapt hR d₁, a, Coord.pullback, Coord.pullback, ← phys_cloth hR hy.1,
    Far.phys, Far.phys, E]
  refine ⟨rfl, ?_⟩
  have hf : (s.full R z).IsSymm :=
    (fund_symm hy.1).add ((s.h.symm' (dil_channel hR hy)).pull _)
  exact (hf.smul _).pull _

lemma full_high (hx : x ∈ channel) :
    Pair ((s.b.j : ℕ∞ω)+1) atTop w1 (fun _ => Static.h 0) s.full (Static.h 0) x := by
  have k : (s.b.j : ℕ∞ω)+1 ≤ ∞ := by exact_mod_cast le_top
  have h := (rise_fund (zone_pier (channel_pier hx)) (coarse s.b.m)).of_le k
  have t : Tracks ((s.b.j : ℕ∞ω)+1) atTop w1 (fun R => fund (s.path R).1) s.full x := by
    have l := (s.h.high hx).of_le (show (s.b.j : ℕ∞ω)+1 ≤ ↑(s.b.j+50) by
      exact_mod_cast Nat.add_le_add_left (by decide) _)
    simp only [Tracks, Pi.zero_apply, sub_zero] at l
    simp only [Tracks, full, Pi.add_apply, add_sub_cancel_left]
    exact l
  have w : Weight atTop w1 := by
    have a := Real.tendsto_sqrt_atTop
    exact ⟨(a.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne',
      0, a.inv_tendsto_atTop⟩
  exact ⟨h.left, t.tends w h.right, h.track.trans t⟩

lemma full_low [Static.API] (hx : x ∈ channel) :
    Pair 301 atTop w3 (s.tuned ∘ s.path) s.full (Static.h 0) x := by
  refine ⟨(s.tends_tuned hx).of_le (by decide), (s.full_high hx).right.of_le ?_,
    (s.tuned_sharp hx).symm.trans ?_⟩
  · exact_mod_cast (show 301 ≤ s.b.j + 1 from ((by decide : 301 ≤ 5000).trans s.b.hj).trans
      (Nat.le_succ _))
  · simp only [Tracks, full, Function.comp_apply, line, Pi.add_apply, add_sub_add_left_eq_sub]
    exact (s.h.low hx).of_le (by decide)

lemma high [Static.API] (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) :
    Tracks s.b.j atTop w1 (fun _ => rampMet 0 G) (fun R => scale R (s.proxy G)) x := by
  have k : (s.b.j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  exact (transfer k hG hx
    ((rise_slide hG hx (coarse s.b.m)).of_le (add_le_add_left k 1))
    (s.full_high (ramp_channel hG hx))).track.congr (.of_forall fun _ => rfl)
      ((s.status hG hx).mono fun _ => And.left)

lemma low [Static.API] (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) :
    Tracks 300 atTop w3 (target s.form (s.rail G)) (fun R => scale R (s.proxy G)) x :=
  (transfer (k := 300) (by decide) hG hx
    (Pair.refl ((s.tends_rail hG hx).of_le (by decide)))
    (s.full_low (ramp_channel hG hx))).track.congr (.of_forall fun _ => rfl)
      ((s.status hG hx).mono fun _ => And.left)

/-! ## Residuals

On the static parameter curve the residuals are exact; in the pulse
direction we know their first derivative. Thus by Taylor the raw family
meets the requirements. Transfer to the DN projection using the sharp
comparison.
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω} {p : E}

lemma pd_cd {f : E → V 4 → F} (h : ContDiffAt ℝ (k+1) (Function.uncurry f) (p, x)) (i) :
    ContDiffAt ℝ k (fun q => pd i (f q.1) q.2) (p, x) := by
  have d : ContDiffAt ℝ k (fun q => fderiv ℝ (f q.1) q.2) (p, x) :=
    ContDiffAt.fderiv (h.comp ((p, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd le_rfl
  exact d.clm_apply contDiffAt_const

-- cf. the joint slice-data calculation for launch boosts.

lemma slice_cd [SecondAPI] {g : E → Met} {z : V 3}
    (h : ContDiffAt ℝ (k+1) (Function.uncurry g) (p, tx 0 z))
    (hs : Sliced (g p (tx 0 z))) :
    ContDiffAt ℝ k (fun q => Coord.sliceData (g q.1) 0 q.2) (p, z) := by
  have ht : ContDiffAt ℝ k (fun q => (q.1, tx 0 q.2)) (p, z) :=
    contDiffAt_fst.prodMk (contDiffAt_const.tx contDiffAt_snd)
  have m := (h.of_le le_self_add).comp (p, z) ht
  have d i j k := ((pd_cd h i).comp (p, z) ht).matrix_elem j k
  refine m.sliceMetric.prodMk (contDiffAt_matrix.mpr fun i j => ?_)
  simp only [Coord.second, Matrix.of_apply, Coord.acc_tx]
  refine (m.bil (m.sliceNormal hs) (contDiffAt_pi.mpr fun a => ?_)).neg
  unfold Coord.christ
  refine contDiffAt_const.mul (ContDiffAt.sum fun l _ => ?_)
  exact ((m.matrix_inv hs.det_ne).matrix_elem a l).mul (((d _ _ _).add (d _ _ _)).sub (d _ _ _))

lemma pull_cd {r : E → Map4} {g : E → Met}
    (hr : ContDiffAt ℝ (k+1) (Function.uncurry r) (p, x))
    (hg : ContDiffAt ℝ k (Function.uncurry g) (p, r p x))
    (hz : r p x ∈ channel) :
    ContDiffAt ℝ k (fun q => Coord.pullback (r q.1) (Far.phys (g q.1)) q.2) (p, x) := by
  have j : ContDiffAt ℝ k (fun q => jacmat (r q.1) q.2) (p, x) :=
    contDiffAt_matrix.mpr fun i j => contDiffAt_pi.mp (pd_cd hr j) i
  have y := hr.of_le le_self_add
  have a := ((Far.contDiffAt_y (k := k) hz.1).inv (Far.y_pos.mpr hz.2.1).ne').pow 2
  have c := ((a.comp (p, x) y).smul (hg.comp (p, x) (contDiffAt_fst.prodMk y))).pull j
  unfold Coord.pullback Far.phys
  exact c

end

lemma middle_par (G R : ℝ) : s.middle G (par R, 0) = rampMet R⁻¹ G := by
  simp [middle, slide_par, raw, fund_par, rampMet]

lemma middle_zero (G : ℝ) : s.middle G 0 = rampMet 0 G := by
  simpa [par_start] using! s.middle_par G 0

variable [Static.API]

lemma cd_middle (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) :
    ContDiffAt ℝ 400 (Function.uncurry (s.middle G)) (0, x) := by
  have e := cd_static G (middle_zone hG hx)
  let r := fun q : Knobs => slide G q.1
  have hr : ContDiffAt ℝ 401 (Function.uncurry r) (0, x) :=
    (e.2.of_le (by decide)).comp ((0 : Knobs), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hz : r 0 x ∈ channel := by simpa [r, slide_zero] using ramp_channel hG hx
  unfold middle
  exact pull_cd (r := r) (g := s.raw) (k := 400) hr ((s.cd_raw hz).of_le (by decide)) hz

lemma middle_trial (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) (t : ℝ) :
    s.middle G (0, t) =ᶠ[𝓝 x] Coord.pullback (ramp 0 G) (Far.phys (s.trial t)) := by
  filter_upwards [(coneSlab_open _ _).mem_nhds hx] with y hy
  rw [middle, slide_zero, Coord.pullback, Coord.pullback, Far.phys,
    s.fixed_raw (ramp_channel hG hy)]
  rfl

lemma middle_sliced (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) :
    Sliced (s.middle G 0 x) := by
  rw [s.middle_zero]
  exact (ramp_flat hG.1 hG.2.le hx).sliced

omit [Static.API] in
lemma onto (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) :
    ∀ᶠ p : ℝ × V 4 in atTop ×ˢ 𝓝 x, OnRamp p.1⁻¹ G p.2 := by
  simpa [one_div] using (ramp_flat hG.1 hG.2.le hx).at_scale zero_le_one tendsto_id

lemma vacuum [CurvatureAPI] (hG : G ∈ Ioo 0 1) (hx : x ∈ tube G) :
    Tracks 298 atTop w3 0 (fun R => Coord.ricci (target s.form (s.rail G) R)) x := by
  let r := ramp_flat hG.1 hG.2.le hx
  refine Tracks.trans ?_ ((s.comparison hG hx).ricci r.sliced (by decide)).track
  have t := sharp (k := 298) (g := 0) (v := 0)
    (f := fun q => Coord.ricci (s.middle G q))
    (by decide) contDiffAt_const
    (ricci_cd ((s.cd_middle hG hx).of_le (by decide)) (s.middle_sliced hG hx).det_ne)
  refine (t ?_ ?_ s.b.m).congr (.of_forall fun _ => by simp) (.of_forall fun _ => rfl)
  · filter_upwards [onto hG hx] with ⟨R, y⟩ hy
    rw [middle_par]
    exact (hy.vac 2).ricci
  · filter_upwards [(coneSlab_open _ _).mem_nhds hx] with y hy
    refine ⟨?_, ?_⟩
    · rw [middle_zero]
      exact ((ramp_flat hG.1 hG.2.le hy).vac 2).ricci
    · simp_rw [Pi.zero_apply, sub_zero, Coord.ricci_congr (s.middle_trial hG hy _)]
      exact s.h.laws.ricci hG hy

variable [SecondAPI] {z : V 3}

lemma ramp_data {m : ℝ} (r : OnRamp m G (tx 0 z)) :
    Coord.sliceData (rampMet m G) 0 z = Data.schwarzschild m z := by
  have o : Static.Outer m z := by simpa using r.outer
  have i := Static.API.isoFacts (show |m| / 2 < rad (sp (tx 0 z)) by
    simpa only [coord_bottom G o] using r.coord_rad)
  rw [← Coord.sliceData_congr (r.eventually.mono fun _ h => h.coord_metric),
    Coord.sliceData_pullback (i.metric.of_le (by decide)) i.sliced
      (r.coord_cd.of_le (by decide))
      (o.eventually.mono fun _ => coord_bottom G) r.coord_pos]
  simpa using i.sliceData

-- Shifted subtraction: exact on the static curve, zero mass shift
-- along the joint path. Leaves the linear mass term in the derivative.

def shifted (q : Knobs) : Data := Data.schwarzschild (q.1.1 - s.b.m * q.2)

omit [Static.API] [SecondAPI] in
lemma shifted_vel (z : V 3) :
    HasDerivAt (fun t => s.shifted (0, t) z)
      ((Plane.data 0 s.b.B - Plane.data s.b.m s.b.B) z) 0 := by
  have h := ((((hasDerivAt_id' (0 : ℝ)).const_mul s.b.m).const_sub 0 |>.div_const (2 * rad z)
    |>.const_add 1).pow 4 |>.smul_const (1 : Mat 3 3)).prodMk
      (hasDerivAt_const _ (0 : Mat 3 3))
  convert! h using 1
  simp only [Plane.data, Pi.sub_apply, Prod.mk_sub_mk, sub_self, add_sub_add_right_eq_sub,
    ← sub_smul]
  ring_nf

omit [Static.API] [SecondAPI] in
lemma shifted_path (R : ℝ) : s.shifted (s.path R) = Data.euclidean := by
  funext z
  simp [shifted, path, run, mix, par, Data.schwarzschild, Data.euclidean]

omit [Static.API] [SecondAPI] in
lemma shifted_cd {k : ℕ∞ω} (hz : z ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry s.shifted) (0, z) := by
  have d : ContDiffAt ℝ k (fun q : Knobs × V 3 => 1 +
      (q.1.1.1 - s.b.m * q.1.2) / (2 * rad q.2)) (0, z) :=
    contDiffAt_const.add
      ((contDiffAt_fst.fst.fst.sub (contDiffAt_const.mul contDiffAt_fst.snd)).div
        (contDiffAt_const.mul ((contDiffAt_rad hz).comp (g := rad) ((0 : Knobs), z) contDiffAt_snd))
        (mul_ne_zero two_ne_zero (rad_pos_iff.mpr hz).ne'))
  exact ((d.pow 4).smul contDiffAt_const).prodMk contDiffAt_const

omit [Static.API] [SecondAPI] in
lemma tx_mem (hG : G ∈ Ioo 0 1) (hz : z ≠ 0) : tx 0 z ∈ tube G := by
  refine ⟨?_, by simpa⟩
  rw [tx_zero]
  constructor <;> linarith [hG.1]

lemma initial (hG : G ∈ Ioo 0 1) (hz : z ≠ 0) :
    Tracks 298 atTop w3 (fun R => Coord.sliceData (target s.form (s.rail G) R) 0)
      (fun R => s.b.d.zoom R) z := by
  have hx := tx_mem hG hz
  refine (((s.comparison hG hx).of_le (by decide)).sliceData
    (ramp_flat hG.1 hG.2.le hx).sliced (by decide)).track.symm.trans ?_
  refine Tracks.trans ?_ ((s.b.low hz).of_le (by decide))
  have t := sharp (k := 298) (f := fun q => Coord.sliceData (s.middle G q) 0)
    (v := Plane.data s.b.m s.b.B - Data.euclidean)
    (by decide) (s.shifted_cd hz)
    (slice_cd ((s.cd_middle hG hx).of_le (by decide)) (s.middle_sliced hG hx))
  refine ((t ?_ ?_ s.b.m).congr (.of_forall fun p => ?_) (.of_forall fun _ => rfl)).symm
  · filter_upwards [(tendsto_fst.prodMk
      (((continuous_const.tx continuous_id).tendsto z).comp tendsto_snd)).eventually
      (onto hG hx)] with ⟨R, z⟩ hy
    change OnRamp R⁻¹ G (tx 0 z) at hy
    rw [middle_par, ramp_data hy]
    simp only [shifted, par, mul_zero, sub_zero]
  · filter_upwards [eventually_ne_nhds hz] with y hy
    have hy' := tx_mem hG hy
    constructor
    · rw [middle_zero, ramp_data (ramp_flat hG.1 hG.2.le hy')]
      simp [shifted]
    · simp_rw [Coord.sliceData_congr (s.middle_trial hG hy' _)]
      simpa only [Pi.sub_apply, sub_sub_sub_cancel_left] using!
        (s.h.laws.trace hG hy).sub (s.shifted_vel y)
  · change (s.shifted (s.path p.1) + _) p.2 = _
    rw [shifted_path]
    rfl

lemma signal [CurvatureAPI] : Signal s.b.j s.b.d s.form where
  toRegular := s.regular
  tends hx hy := (s.tends_tuned (channel_of_unit hx hy)).of_le (by decide)
  reprise {G} hG := ⟨s.rail G, s.proxy G, {
    ramp_map hx := (s.tends_rail hG hx).of_le (by decide)
    ramp_trace _ _ := by simp [rail, slide]
    met hx := (s.comparison hG hx).right
    gauge := s.gauge hG
    ricci := s.vacuum hG
    trace := s.initial hG
    symmetry hx := (s.status hG hx).mono fun _ => And.right
    high := s.high hG
    low hx := (s.low hG hx).of_le (by decide)
  }⟩

end Song

public theorem makeComposer [Static.API] [ClockAPI] [SecondAPI] [CurvatureAPI] :
    Composer := by
  constructor
  intro b
  obtain ⟨ν, ν', trial, h⟩ := ClockAPI.pulse b
  exact ⟨_, Song.signal ⟨b, ν, ν', trial, h⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Middle.Model.Tide.makeComposer
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Middle.Model.Tide.makeUnison

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Tide
