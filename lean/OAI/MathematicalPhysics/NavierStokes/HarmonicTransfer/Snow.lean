module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.QuietBankFreezing
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Sheet
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.ElemJet

/-!
# The frozen rail

Verification for Paper II A14.4. In slot variables: the perturbed curve
is close in jets, we correct the arclength parameter on the fixed
circle, check arclength, axial bounds and embeddedness. Then we zoom
by 1/rStar; on the central neck in terminal variables both radius
and slope are near 1.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.MovingLoop.Freeze

open Analysis.AsymptoticField Set Meridian Sheet ChargingGeometry
open scoped FastCol

variable [Scale]

local notation "G(" x ")" => g (calm, x)
local notation "R(" x ")" => ‖r (calm, x)‖
local notation "X(" x ")" => xcap (calm, x)
local notation "B(" r ")" => Set.ofPred (fun v : 𝓡 => ‖v‖ ≤ r)
local notation "δ" => scalePowerNorm (-0.84)

variable [MovingLoop] [Wind]
variable [Params] [hr : Room] {h : 𝓡 → 𝓡} (i : Freeze h)
include hr i

/-! ## Speed -/

theorem regular_pos : Regular (icePos h) :=
  Sheet.regular_chart.after (.prod (.prod (.const _) .id) i.reg)

theorem period_pos : Function.Periodic (icePos h) 1 := by
  intro x
  simp only [icePos, chart, i.periodic x]
  rw [show (calm, x + 1) = (calm, x) + (0, 1) by simp, period_Y, Room.period_nu]

theorem radius_ok (x) : 0 < (icePos h x).1 ∧ ‖(icePos h x).1‖ = R(x) := by
  refine chart_ok ?_
  change ‖h x‖ < R(x)
  trop [(i.jet x).norm, r_norm_pos (calm, x)]

omit [Wind] [Params] hr i in
theorem jet_calm {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] {f : Plane → E} {A x}
    (j : JetBound (cap (calm, x)) f (calm, x) A) :
    JetBound X(x) (fun y => f (calm, y)) x A :=
  j.right (fun _ h => ⟨by simp, h⟩)

theorem jet_pos_sub (x) : JetBound X(x) (fun y => icePos h y - Y (calm, y)) x (δ * R(x)) := by
  simp only [icePos, chart, add_sub_cancel_left]
  exact ((i.jet x).smul (jet_calm (Room.jet_nu _))).mono (by simp)

theorem jet_pos (x) : JetBound X(x) (icePos h) x 1 := by
  have j := (i.jet_pos_sub x).add (jet_calm (Room.jet_Y _))
  simp only [sub_add_cancel] at j
  exact j.mono (by trop [Room.r_upper (calm, x)])

theorem jet_radius (x) : JetBound X(x) (fun y => (icePos h y).1) x R(x) := by
  change JetBound X(x) (fun y => r (calm, y) + h y * (nu (calm, y)).1) x _
  exact ((jet_calm (Room.jet_r _)).add ((i.jet x).mul
    (jet_calm (Room.jet_nu _)).fst)).mono (by trop)

theorem regular_vel : Regular (vel h) := (regular_right regular_inv_g _).smul
    (i.regular_pos.cd uniqueDiffOn_univ _)

theorem jet_vel_sub (x) : JetBound X(x) (fun y => vel h y - tangent (calm, y)) x δ := by
  have e y :
      vel h y - tangent (calm, y) =
      G(y)⁻¹ • dirDerivWithin univ 1 (fun z => icePos h z - Y (calm, z)) y := by
    rw [(i.regular_pos.atPoint (x := y)).cdr.dirDerivWithin_sub
      ((regular_right regular_Y calm).atPoint (x := y)).cdr,
      smul_sub, (regular_Y.atPoint (x := (calm, y))).dirDerivWithin_right]
    rfl
  simp_rw [e]
  have j := (i.jet_pos_sub x).dirDerivWithin_of_smul_mem (v := 1) (inv_ne_zero (g_pos (calm, x)).ne')
    (by simp [xcap])
  exact ((jet_calm (jet_inv_g _)).smul j).mono (by trop [Room.r_upper (calm, x)])

theorem jet_vel (x) : JetBound X(x) (vel h) x 1 := by
  have j := (i.jet_vel_sub x).add (jet_calm (jet_tangent _))
  simp only [sub_add_cancel] at j
  exact j.mono (by trop)

theorem jet_sq_sub (x) : JetBound X(x) (fun y => velSq h y - 1) x δ := by
  have e y : velSq h y - 1 =
      Meridian.dot (vel h y - tangent (calm, y)) (vel h y + tangent (calm, y)) := by
    rw [← Room.tangent_unit (calm, y)]
    simp [velSq, Meridian.dot]; ring
  simp_rw [e]
  exact (jet_dot (i.jet_vel_sub x) ((i.jet_vel x).add (jet_calm (jet_tangent _)))).mono (by simp)

omit [Params] hr i in
theorem sq_l (x) : iceL h x ^ 2 = velSq h x := sq_csqrt (dot_nonneg _)

theorem vel_sq_ok (x) : 0 < velSq h x ∧ ‖velSq h x‖ = 1 := by
  simpa using pos_norm (y := velSq h x) zero_lt_one (by trop [(i.jet_sq_sub x).norm])

theorem regular_l : Regular (iceL h) := by
  have j := i.regular_vel
  have r : Regular (velSq h) := (j.fst.mul j.fst).add (j.snd.mul j.snd)
  exact r.csqrt (fun _ _ => (i.vel_sq_ok _).1)

theorem period_l : Function.Periodic (iceL h) 1 := by
  intro x
  simp only [iceL, velSq, vel, periodic_dirDerivWithin i.period_pos 1 x]
  rw [show (calm, x + 1) = (calm, x) + (0, 1) by simp, period_g]

theorem jet_l (x) : JetBound X(x) (iceL h) x 1 := by
  have j : JetBound X(x) (velSq h) x 1 := (jet_dot (i.jet_vel x) (i.jet_vel x)).mono (by simp)
  obtain ⟨a, b⟩ := i.vel_sq_ok x
  unfold iceL
  simpa [norm_csqrt a.le, b] using j.csqrt a b.ge

theorem jet_l_sub (x) : JetBound X(x) (fun y => iceL h y - 1) x δ := by
  apply jet_sub_of_sq (i.jet_l x) (csqrt_nonneg _) zero_lt_one norm_one
  simpa only [sq_l, one_pow] using i.jet_sq_sub x

theorem l_ok (x) : 0 < iceL h x ∧ ‖iceL h x‖ = 1 := by
  simpa using pos_norm (y := iceL h x) zero_lt_one (by trop [(i.jet_l_sub x).norm])

/-! ## Corrected arclength -/

omit i in
theorem len_ok : ‖len calm‖ = 1 := Room.len_neck join_lt_calm.le

def speed (h : 𝓡 → 𝓡) (x) := iceL h x * G(x)

theorem regular_speed : Regular (speed h) := i.regular_l.mul (regular_right regular_g calm)

theorem c_close : ‖iceC h - 1‖ ≤ δ := by
  change ‖intervalIntegral 0 1 (speed h) / len calm - 1‖ ≤ _
  rw [div_sub_one (len_pos _).ne', norm_div, div_le_iff₀ (by rw [len_ok]; exact zero_lt_one)]
  have f := i.regular_speed.ni.mono (subset_univ (uIcc 0 1))
  have j := (regular_right regular_g calm).ni.mono (subset_univ (uIcc 0 1))
  rw [len, arc, ← intervalIntegral_sub f j]
  refine norm_intervalIntegral_le_norm_intervalIntegral (f.sub j) j
    (fun _ _ => (g_pos _).le) (by trop) (fun y _ => ?_)
  rw [speed, ← sub_one_mul]
  trop [(i.jet_l_sub y).norm]

theorem c_ok : 0 < iceC h ∧ ‖iceC h‖ = 1 := by
  simpa using pos_norm (y := iceC h) zero_lt_one (by trop [i.c_close])

theorem arc_add (x) : iceArc h (x + 1) = iceArc h x + len calm := by
  have p : Function.Periodic (speed h) 1 := by
    intro y
    simp only [speed, i.period_l y]
    rw [show (calm, y + 1) = (calm, y) + (0, 1) by simp, period_g]
  have e : intervalIntegral 0 1 (speed h) = iceC h * len calm :=
    (div_mul_cancel₀ _ (len_pos _).ne').symm
  change intervalIntegral 0 (x + 1) (speed h) / iceC h = _
  rw [prim_add i.regular_speed.ni p, add_div, e, mul_div_cancel_left₀ _ i.c_ok.1.ne']
  rfl

def slope (h : 𝓡 → 𝓡) (x) := speed h x / iceC h

theorem norm_slope (x) : ‖slope h x‖ = ‖G(x)‖ := by
  simp [slope, speed, i.c_ok.2, (i.l_ok x).2]

theorem stretch : ScalarLine.Road (iceArc h) (slope h) := by
  have e : iceArc h = fun x => intervalIntegral 0 x (slope h) := by
    funext x
    change intervalIntegral 0 x (speed h) / iceC h = _
    unfold slope
    simpa only [smul_eq_mul, div_eq_inv_mul] using
      (intervalIntegral_smul (i.regular_speed.ni.mono (subset_univ (uIcc 0 x))) (iceC h)⁻¹).symm
  rw [e]
  exact ScalarLine.road_prim (i.regular_speed.div_const _)
    (fun _ => div_pos (mul_pos (i.l_ok _).1 (g_pos _)) i.c_ok.1)
    (fun _ => by rw [i.norm_slope]; exact one_le_g _)

theorem jet_slope (x) : JetBound B(‖slope h x‖⁻¹) (slope h) x ‖slope h x‖ := by
  rw [i.norm_slope]
  exact (((i.jet_l x).mul (jet_calm (jet_g _))).div (.const _) i.c_ok.1.ne' le_rfl).mono
    (by simp [i.c_ok.2])

theorem jet_arc (x) : CJetOffset X(x) (iceArc h) x 1 := by
  have j := i.stretch.jetNorm_unit (i.jet_slope x)
  rw [i.norm_slope] at j
  exact j.toOffset zero_le_one

theorem jet_label (s) : CJetOffset B(1) (iceLabel h) s ‖G(iceLabel h s)‖⁻¹ := by
  rw [← i.norm_slope]
  have j := i.stretch.jetNorm_inv s (i.stretch.jetNorm_unit (i.jet_slope _))
  exact j.toOffset (by positivity)

theorem label_map (s) : PositiveOrderJetBound B(1) (iceLabel h) s X(iceLabel h s) :=
  (i.jet_label s).toMap

theorem regular_label : Regular (iceLabel h) := i.stretch.regular_inv

theorem arc_label (s) : iceArc h (iceLabel h s) = s := i.stretch.right s

theorem label_add (s) : iceLabel h (s + len calm) = iceLabel h s + 1 :=
  i.stretch.inv_add i.arc_add s

theorem dirDerivWithin_label (s) : dirDerivWithin univ 1
    (iceLabel h) s = iceC h / speed h (iceLabel h s) :=
  (congrFun i.stretch.inverse.dirDerivWithin_one s).trans (inv_div ..)

theorem label_zero : iceLabel h 0 = 0 := by
  simpa only [show iceArc h 0 = 0 by simp [iceArc], iceLabel] using i.stretch.left 0

/-! ## Geometry at slot scale -/

def bank (h : 𝓡 → 𝓡) (s) := icePos h (iceLabel h s)
def dir (h : 𝓡 → 𝓡) (s) := nu (calm, iceLabel h s)
def τ (h : 𝓡 → 𝓡) := dirDerivWithin univ 1 (bank h)

theorem regular_bank : Regular (bank h) := i.regular_pos.after i.regular_label
theorem regular_dir : Regular (dir h) := (regular_right Room.regular_nu calm).after i.regular_label

theorem period_bank : Function.Periodic (bank h) (len calm) := by
  intro s
  rw [bank, i.label_add, i.period_pos]; rfl

theorem period_dir : Function.Periodic (dir h) (len calm) := by
  intro s
  rw [dir, i.label_add]
  simpa [dir] using Room.period_nu (calm, iceLabel h s)

theorem jet_bank (s) : JetBound B(1) (bank h) s 1 :=
  (i.jet_pos _).comp (i.label_map s)

theorem jet_dir (s) : JetBound B(1) (dir h) s 1 :=
  (jet_calm (Room.jet_nu _)).comp (i.label_map s)

theorem jet_first (s) : JetBound B(1) (fun x => (bank h x).1) s R(iceLabel h s) :=
  (i.jet_radius _).comp (i.label_map s)

theorem tangent_eq (s) :
    τ h s = (iceC h / iceL h (iceLabel h s)) • vel h (iceLabel h s) := by
  have j := (((i.regular_label.atPoint (x := s)).cdat 1).after (icePos h) i.regular_pos.atPoint).eqn
  unfold τ bank vel
  rw [j, i.dirDerivWithin_label, smul_smul, speed]
  rw [← dirDerivWithin_smul_dir, smul_eq_mul, mul_one, div_mul_eq_mul_div]
  ring_nf

theorem tape (s) : (τ h s).1 ^ 2 + (τ h s).2 ^ 2 = iceC h ^ 2 := by
  rw [i.tangent_eq]
  generalize iceLabel h s = x
  have j := sq_l (h := h) x
  have a := (i.l_ok x).1.ne'
  simp only [velSq, Meridian.dot, ← sq] at j
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add, ← j]
  field_simp

theorem vel_ok (x) :
    0 < wedge (nu (calm, x)) (vel h x) ∧ ‖wedge (nu (calm, x)) (vel h x)‖ = 1 := by
  obtain ⟨a, b⟩ := d_ok (calm, x)
  rw [← b]
  refine pos_norm a ?_
  have j := (jet_wedge (jet_calm (Room.jet_nu _)) (i.jet_vel_sub x)).norm
  have e : wedge (nu (calm, x)) (vel h x) - Sheet.d (calm, x) =
      wedge (nu (calm, x)) (vel h x - tangent (calm, x)) := by
    simp [Sheet.d, wedge]; ring
  rw [e]
  trop [j, b]

theorem det_ok (s) :
    0 < wedge (dir h s) (τ h s) ∧ ‖wedge (dir h s) (τ h s)‖ = 1 := by
  rw [i.tangent_eq, wedge_smul_right, dir]
  generalize iceLabel h s = x
  obtain ⟨a, b⟩ := i.vel_ok x
  exact ⟨mul_pos (div_pos i.c_ok.1 (i.l_ok x).1) a, by simp [b, i.c_ok.2, (i.l_ok x).2]⟩

-- The axial tangent is near its maximum in the neck by arclength and orientation.
theorem jet_axial (s) :
    JetBound B(1) (fun x => (τ h x).2 - iceC h) s R(iceLabel h s) := by
  have j : JetBound B(1) (τ h) s 1 := (i.jet_bank s).cd (by simp)
  rcases (Room.r_upper (calm, iceLabel h s)).lt_or_eq with b | b
  swap
  · exact (j.snd.sub (.const _)).mono (by simp [b, i.c_ok.2])
  have r : JetBound B(1) (fun x => (τ h x).1) s R(iceLabel h s) := by
    refine ((i.jet_first s).cd (v := 1) (by simp)).congr (Filter.Eventually.of_forall fun x => ?_)
    exact ((i.regular_bank.atPoint (x := x)).cdr.dirDerivWithin_fst _).symm
  have p : 0 < (τ h s).2 := by
    simpa [dir, Room.nu_narrow b, wedge] using (i.det_ok s).1
  refine jet_sub_of_sq j.snd p.le i.c_ok.1 i.c_ok.2 ?_
  refine ((r.mul j.fst).neg.mono (by simp)).congr (Filter.Eventually.of_forall fun x => ?_)
  linear_combination i.tape x

/-! ## Chord property -/

-- If chord has subunit norm, the endpoints are on one local branch.
theorem same_branch {s d} (hl : |d| ≤ len calm / 2)
    (hs : ‖bank h (s + d) - bank h s‖ < 1) : ‖d‖ < 1 := by
  let x := iceLabel h s
  let y := iceLabel h (s + d)
  have n : ‖Y (calm, x) - Y (calm, y)‖ < 1 := by
    have : IsUltrametricDist Plane := ModelVectorSpace.ultraDist
    change ‖icePos h y - icePos h x‖ < 1 at hs
    have b z : ‖icePos h z - Y (calm, z)‖ < 1 := by
      trop [(i.jet_pos_sub z).norm, Room.r_upper (calm, z)]
    exact um_trans_lt (um_symm_lt (um_trans_lt hs (b x))) (b y)
  obtain ⟨k, hk, hxy⟩ := Room.neck_iso join_lt_calm.le n
  rw [sub_sub, norm_sub_rev] at hxy
  have a : iceArc h x = s := i.arc_label s
  have b : iceArc h y = s + d := i.arc_label _
  have m : ‖iceArc h (y + k) - s‖ < 1 := by
    obtain ⟨z, hz, e⟩ := i.stretch.mvt' x (y + k)
    rw [← a, e, norm_mul, i.norm_slope, norm_g_eq (p := (calm, x))
      (by simp) ((col_step hz).trans_lt hxy)]
    trop [hxy]
  -- This adjustment cannot skip a period: we took the shorter arc.
  have close : |iceArc h (y + k) - iceArc h y| < len calm := by
    refine (abs_sub_le _ s _).trans_lt ?_
    rw [b, abs_sub_comm s, add_sub_cancel_left]
    refine (add_lt_add_of_lt_of_le ?_ hl).trans_eq (add_halves _)
    exact col_abs_lt (half_pos (len_pos calm)).le (by rwa [col_norm_half, len_ok])
  have short : |y + k - y| < 1 := by
    simpa only [abs_sub_lt_iff, sub_lt_iff_lt_add', ← i.arc_add,
      i.stretch.strict.lt_iff_lt] using close
  have eq := cInt_eq_zero hk (by rwa [add_sub_cancel_left] at short)
  rwa [eq, add_zero, b, add_sub_cancel_left] at m

theorem norm_tangent (s) : ‖τ h s‖ = 1 := by
  have e : Meridian.dot (τ h s) (τ h s) = iceC h ^ 2 := by
    simpa [Meridian.dot, sq] using i.tape s
  have k := norm_plane_dot_self (τ h s)
  rw [e] at k
  trop [k, i.c_ok.2]

theorem chord (s) {d} (hl : |d| ≤ len calm / 2) :
    ‖bank h (s + d) - bank h s‖ = ‖d‖ := by
  have : IsUltrametricDist Plane := ModelVectorSpace.ultraDist
  have hd := norm_mono (abs_nonneg _) hl
  rw [norm_abs_eq_norm, col_norm_half, len_ok] at hd
  rcases hd.lt_or_eq with n | e
  · -- Unit derivative and quadratic Taylor error.
    have e : ‖bank h (s + d) - bank h s - d • τ h s‖ ≤ ‖d‖ ^ 2 := by
      simpa [τ] using i.regular_bank.dc_linearize (x := s) (t := d) (v := 1) uniqueDiffOn_univ
        (fun _ _ => mem_univ _) (fun _ _ => (((i.jet_bank _).cd (by simp)).cd (by simp)).norm)
    trop [n, e, i.norm_tangent s]
  · rw [e]
    exact le_antisymm (um_sub (i.jet_bank _).norm (i.jet_bank _).norm)
      (le_of_not_gt fun hs => (i.same_branch hl hs).ne e)

/-! ## Terminal scale -/

local notation "S" => Slot.rStar

abbrev lift (x : 𝓡) := S * x

omit [MovingLoop] [Wind] hr i in
theorem regular_lift : Regular lift := (RegularOn.const S).mul .id

omit [MovingLoop] [Wind] hr i in
theorem jet_lift (x) : PositiveOrderJetBound EmissionCurve.cap lift x B(1) :=
  (rail_scale_offset x).toMap

local notation "rad" => @EmissionCurve.r _ (rail h)
local notation "ax" => @EmissionCurve.z _ (rail h)
local notation "A(" x ")" => R(iceLabel h (lift x))

theorem norm_rad (x) : ‖rad x‖ = A(x) / ‖S‖ := by
  change ‖(icePos _ _).1 / _‖ = _
  rw [norm_div, (i.radius_ok _).2]

theorem regular_rad : Regular rad := (i.regular_bank.after regular_lift).fst.div_const S
theorem regular_ax : Regular ax := (i.regular_bank.after regular_lift).snd.div_const S

theorem jet_rad (x) : JetBound EmissionCurve.cap rad x ‖rad x‖ := by
  rw [i.norm_rad x]
  exact ((i.jet_first _).comp (jet_lift x)).div (.const S) Slot.rStar_pos.ne' le_rfl

theorem jet_ax (x) : JetBound EmissionCurve.cap ax x EmissionCurve.span :=
  ((((i.jet_bank _).comp (jet_lift x)).snd).div (.const S) Slot.rStar_pos.ne' le_rfl).mono (by trop)

theorem dirDerivWithin_rail (x) :
    dirDerivWithin univ 1 rad x = (τ h (lift x)).1 ∧
      dirDerivWithin univ 1 ax x = (τ h (lift x)).2 := by
  have j : HasRegularDerivAlongAt x 1 lift (S • (1 : 𝓡)) := by unfold lift; jets; simp
  have k := j.after _ i.regular_bank.atPoint
  rw [dirDerivWithin_smul_dir] at k
  refine ⟨(k.fst.div_const S).eqn.trans ?_, (k.snd.div_const S).eqn.trans ?_⟩
  · exact mul_div_cancel_left₀ _ Slot.rStar_pos.ne'
  · exact mul_div_cancel_left₀ _ Slot.rStar_pos.ne'

theorem jet_ax_dirDerivWithin (x) :
    JetBound EmissionCurve.cap (fun y => dirDerivWithin univ 1 ax y - iceC h) x A(x) := by
  simp_rw [(i.dirDerivWithin_rail _).2]
  exact (i.jet_axial _).comp (jet_lift x)

omit [MovingLoop] [Wind] hr i in
theorem jet_der {f : 𝓡 → 𝓡} {x b} (j : JetBound EmissionCurve.cap f x b) :
    JetBound EmissionCurve.cap (dirDerivWithin univ 1 f) x (b / EmissionCurve.span) := by
  simpa [EmissionCurve.span] using j.dirDerivWithin_of_smul_mem (v := 1)
    (inv_ne_zero Slot.rStar_pos.ne')
    (by simp [EmissionCurve.cap, EmissionCurve.span])

theorem jet_dd (x) :
    JetBound EmissionCurve.cap (dirDerivWithin univ 1 (dirDerivWithin univ 1 ax)) x
      (‖rad x‖ / EmissionCurve.span ^ 2) := by
  refine ((jet_der (i.jet_ax_dirDerivWithin x)).mono (by trop [i.norm_rad x])).congr
    (Filter.Eventually.of_forall fun y => ?_)
  rw [((i.regular_ax.cd uniqueDiffOn_univ _).atPoint (x := y)).cdr.dirDerivWithin_sub
    (RegularAt.const _).cdr]
  simp [dirDerivWithin]

local notation "N" => EmissionCurve.neck
local notation "E" => scalePowerNorm (-0.65)

variable [FarApart]

theorem center :
    ax 0 = 0 ∧ ‖rad 0 - 1‖ ≤ δ := by
  have r₀ : r (calm, 0) = S := by rw [r, Room.center]
  have n := Room.nu_narrow (p := (calm, 0)) (by rw [r₀]; trop)
  have b := (i.jet 0).norm
  rw [r₀] at b
  change (icePos h (iceLabel h (S * 0))).2 / S = 0 ∧
    ‖(icePos h (iceLabel h (S * 0))).1 / S - 1‖ ≤ δ
  simp only [mul_zero, i.label_zero, icePos, chart, Room.center, n, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, add_zero, zero_div, true_and]
  rw [div_sub_one Slot.rStar_pos.ne', add_sub_cancel_left]
  trop [b]

theorem norm_neck {x} (hx : ‖x‖ ≤ N) : ‖rad x‖ = 1 := by
  have e := i.regular_rad.norm_eq_of_cjet i.jet_rad (a := x) (b := 0) (by rw [sub_zero]; trop [hx])
  trop [e, i.center.2]

theorem scale_neck {x} (hx : ‖x‖ ≤ N) : A(x) = ‖S‖ := by
  trop [i.norm_neck hx, i.norm_rad x]

theorem dir_neck {x} (hx : ‖x‖ ≤ N) : dir h (lift x) = (1, 0) :=
  Room.nu_narrow (by rw [i.scale_neck hx]; trop)

omit [MovingLoop] [Wind] hr i in
theorem small_jet {f : 𝓡 → 𝓡} (hf : Regular f) (b : ‖f 0‖ ≤ δ)
    (j : ∀ x, ‖x‖ ≤ N → JetBound EmissionCurve.cap (dirDerivWithin univ 1 f) x δ)
    {x} (hx : ‖x‖ ≤ N) : JetBound B(N) f x E := by
  have a (y v) (hy : ‖y‖ ≤ N) (hv : ‖v‖ ≤ N) : JetBound B(N) (dirDerivWithin univ v f) y E := by
    have e : dirDerivWithin univ v f = fun z => v • dirDerivWithin univ 1 f z := by
      funext z; rw [← dirDerivWithin_smul_dir]; simp
    rw [e]
    refine (((JetBound.const v).smul (j y hy)).mono (by trop [hv])).mono_set ?_
    exact fun w hw => (show ‖w‖ ≤ N from hw).trans (by trop)
  have e : ‖f (0 + x) - f 0‖ ≤ E := by
    refine hf.ni.segment_le hf.diff (fun _ _ => mem_univ _) fun t ht => ?_
    exact (a _ _ (by trop [hx, norm_mono ht.1 ht.2]) hx).norm
  rw [zero_add] at e
  exact JetBound.of_dirDerivWithin (hf.atPoint (x := x)) (by trop [b, e]) (fun v => a x v hx)

theorem jet_rad_neck {x} (hx : ‖x‖ ≤ N) : JetBound B(N) (fun y => rad y - 1) x E := by
  refine small_jet (i.regular_rad.sub (.const 1)) i.center.2 (fun z hz => ?_) hx
  refine ((jet_der (i.jet_rad z)).mono (by trop [i.norm_neck hz])).congr
    (Filter.Eventually.of_forall fun y => ?_)
  rw [(i.regular_rad.atPoint (x := y)).cdr.dirDerivWithin_sub (RegularAt.const _).cdr]
  simp [dirDerivWithin]

theorem jet_ax_neck {x} (hx : ‖x‖ ≤ N) : JetBound B(N) (fun y => ax y - y) x E := by
  refine small_jet (i.regular_ax.sub .id) (by rw [i.center.1]; trop) (fun z hz => ?_) hx
  have j := (i.jet_ax_dirDerivWithin z).add (.const (iceC h - 1))
  refine (j.mono (by trop [i.c_close, i.scale_neck hz])).congr
    (Filter.Eventually.of_forall fun y => ?_)
  rw [(i.regular_ax.atPoint (x := y)).cdr.dirDerivWithin_sub RegularAt.id.cdr]
  simp [dirDerivWithin]

omit [FarApart] in
theorem chord_rail (x) {s} (hs : |s| ≤ (rail h).per / 2) :
    letI := rail h
    ‖EmissionCurve.pos (x + s) - EmissionCurve.pos x‖ = ‖s‖ := by
  have d := Slot.rStar_pos
  let := rail h
  have e y : EmissionCurve.pos y = S⁻¹ • bank h (lift y) :=
    Prod.ext (div_eq_inv_mul ..) (div_eq_inv_mul ..)
  rw [e, e, ← smul_sub, norm_smul, show lift (x + s) = lift x + S * s from mul_add ..]
  change |s| ≤ len calm / S / 2 at hs
  rw [div_right_comm, le_div_iff₀ d] at hs
  rw [i.chord _ (by rwa [abs_mul, abs_of_pos d, mul_comm]), norm_mul]
  trop

theorem props : letI := rail h; EmissionCurve.Props := by
  let := rail h
  have p x : lift (x + EmissionCurve.per) = lift x + len calm := by
    change S * (x + len calm / S) = _
    rw [mul_add, mul_div_cancel₀ _ Slot.rStar_pos.ne']
  have a x : bank h (lift (x + EmissionCurve.per)) = bank h (lift x) := by rw [p, i.period_bank]
  have b x : dir h (lift (x + EmissionCurve.per)) = dir h (lift x) := by rw [p, i.period_dir]
  have d x : EmissionCurve.g x = wedge (dir h (lift x)) (τ h (lift x)) := by
    rw [EmissionCurve.g, (i.dirDerivWithin_rail x).1, (i.dirDerivWithin_rail x).2]; rfl
  exact {
    per_pos := div_pos (len_pos _) Slot.rStar_pos
    norm_per := by
      change ‖len calm / S‖ = _
      trop [len_ok]
    periodic_r x := congrArg (fun v => v.1 / S) (a x)
    periodic_z x := congrArg (fun v => v.2 / S) (a x)
    periodic_nr x := congrArg Prod.fst (b x)
    periodic_nz x := congrArg Prod.snd (b x)
    regular_r := i.regular_rad
    regular_z := i.regular_ax
    regular_nr := (i.regular_dir.after regular_lift).fst
    regular_nz := (i.regular_dir.after regular_lift).snd
    r_pos x := div_pos (i.radius_ok _).1 Slot.rStar_pos
    one_le_r x := by rw [i.norm_rad]; trop [Room.r_lower (calm, iceLabel h (lift x))]
    r_le x := by rw [i.norm_rad]; trop [Room.r_upper (calm, iceLabel h (lift x))]
    jet_r := i.jet_rad
    jet_z := i.jet_ax
    jet_ddz := i.jet_dd
    jet_nr x := ((i.jet_dir _).comp (jet_lift x)).fst
    jet_nz x := ((i.jet_dir _).comp (jet_lift x)).snd
    g_pos x := by rw [d]; exact (i.det_ok _).1
    norm_g x := by rw [d]; exact (i.det_ok _).2
    c_small := i.c_close
    arclength x := by rw [(i.dirDerivWithin_rail x).1, (i.dirDerivWithin_rail x).2]; exact i.tape _
    chord := i.chord_rail
    z_zero := i.center.1
    neck_nr hx := congrArg Prod.fst (i.dir_neck hx)
    neck_nz hx := congrArg Prod.snd (i.dir_neck hx)
    neck_r := i.jet_rad_neck
    neck_z := i.jet_ax_neck }

/-! ## Assembly -/

public theorem frozen : Frozen h where
  regular_iceL := i.regular_l
  jet_iceL := i.jet_l_sub
  jet_iceL_self := i.jet_l
  norm_iceL x := (i.l_ok x).2
  norm_iceC := i.c_ok.2
  iceC_pos := i.c_ok.1
  iceL_pos x := (i.l_ok x).1
  iceC_close := i.c_close
  regular_iceArc := i.stretch.reg
  dirDerivWithin_iceArc := congrFun i.stretch.dirDerivWithin_one
  iceArc_zero := by simp [iceArc]
  iceArc_add := i.arc_add
  jet_iceArc := i.jet_arc
  regular_iceLabel := i.regular_label
  iceArc_iceLabel := i.arc_label
  iceLabel_iceArc := i.stretch.left
  iceLabel_add := i.label_add
  dirDerivWithin_iceLabel := i.dirDerivWithin_label
  jet_iceLabel := i.jet_label
  props := i.props
  norm_r := i.norm_rad

end HarmonicTransfer.MovingLoop.Freeze

end

end OAI.MathematicalPhysics.NavierStokes
