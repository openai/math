module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.AxisDensity
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Comparison of the axis distributions

Here we compare the *bulk* term coming from the particular metric solution
with the unitary *axis* term of `Density`, as distributions per branch on
the good set. Both are written in reduced form: three coefficients paired
against the transverse two-jet of the test, using the same transverse
field throughout.

By a direct calculation (with bulk coefficient values supplied by the
plane wave calculation) the coefficients agree on a canonical family.
This family need not be good! We propagate the agreement using the Ward identities,
leading to `kernel_zero`, used on the wall-subtracted kernel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Axis

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Function Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise CartVolume

sb_fix_matrix
open scoped FastComplex FastInstances.Normed

/-! ## The difference -/

abbrev Fn := Quad → ℂ

variable {f g : Fn} {X : Quad}

theorem dist_δn [DistAPI] (j) : DistOn good (δn j) :=
  sub_fault.distOn_delta _ _

theorem dist_δ [DistAPI] : DistOn good δ := dist_δn _

theorem δ_congr [SchAPI] (tf : Test good f) (tg : Test good g)
    (e : ∀ X, Good X → fault X = 0 → f X = g X) : δ f = δ g :=
  sub_fault.push_congr tf tg fun X h0 ↦ by
    by_cases h : X ∈ good
    · exact e X h h0
    · rw [tf.out h, tg.out h]

open Plane

section

variable [AlgAPI]

def bulk (s : Branch) (f : Fn) : ℂ :=
  ∑ j ∈ Finset.range 3, δn j (coeff (j+2) s * f)

def diff (s : Branch) (f : Fn) := bulk s f - axis s f

theorem test_coeff (tf : Test good f) (j s) : Test good (coeff j s * f) :=
  tf.mul_left fun _ ↦ smooth_coeff j s

theorem coeff_back (j s X) :
    coeff j (branchCompl s) (back X) = (-1)^j * coeff j s X := by
  simpa only [← back_flips, quadFlips_quadFlips] using AlgAPI.parity j s (quadFlips s X)

theorem diff_back [DistAPI] (tf : Test good f) (s) :
    diff (branchCompl s) (f ∘ back) = diff s f := by
  rw [diff, diff, axis_back tf]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e : coeff (j+2) (branchCompl s) * (f ∘ back) =
      (-1 : ℂ)^j • ((coeff (j+2) s * f) ∘ back) := by
    funext X
    have h := coeff_back (j+2) s (back X)
    rw [back_back] at h
    simp [h, pow_add, mul_assoc]
  have t := test_coeff tf (j+2) s
  rw [e, (dist_δn j).smul _ (test_back t), δn_back t,
    smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

end

/-! ## Calculus with the two vector fields -/

abbrev Smooth (v : Quad → ℂ) := ∀ X, Good X → ContDiffAt ℝ ∞ v X

theorem on_N : ContDiffOn ℝ ∞ N good :=
  fun _ h ↦ (smooth_N (Q_ne h)).contDiffWithinAt

theorem smooth_vfN (h : Smooth f) : Smooth (vf N f) :=
  fun _ hx ↦ vf_smooth (smooth_N (Q_ne hx)) (h _ hx)

theorem smooth_vfZ (h : Smooth f) : Smooth (vf Z f) :=
  fun _ hx ↦ vf_smooth smooth_Z.contDiffAt (h _ hx)

theorem test_N (tf : Test good f) : Test good (vf N f) :=
  tf.vf fun _ hx ↦ smooth_N (Q_ne hx)

theorem test_Z (tf : Test good f) : Test good (vf Z f) :=
  tf.vf fun _ _ ↦ smooth_Z.contDiffAt

section
variable [DistAPI]

theorem δn_N (tf : Test good f) (j) : δn (j+1) f = -δn j (vf N f) := by
  have e : vf N f = transD N f := by
    funext X
    rw [vf, transD]
    by_cases h : X ∈ good
    · rw [div_N (Q_ne h), zero_smul, add_zero]
    · rw [tf.out h, smul_zero, add_zero]
  rw [e]
  have k := sub_fault.delta_ibp tf on_N (contDiffOn_const (c := (1:ℝ)))
    (u := (0,1)) (fun _ hx ↦ (vf_N_fault (Q_ne hx)).trans (one_smul _ _).symm) j
  simp [k, δn]

theorem δ_Z (tf : Test good f) : δ (vf Z f) = 0 := by
  have e : vf Z f = transD Z f := by
    funext X
    rw [vf, transD, div_Z, zero_smul, add_zero]
  have k := sub_fault.delta_ibp tf smooth_Z.contDiffOn
    (contDiffOn_const (c := (0:ℝ))) (u := (0,1))
    (fun X _ ↦ (vf_Z_fault X).trans (zero_smul _ _).symm) 0
  simp only [zero_smul] at k
  rw [e]
  exact k.trans (show -δn 1 0 = 0 by rw [(dist_δn _).zero, neg_zero])

theorem δ_Z_shift [SchAPI] (hf : Smooth f) (tg : Test good g) :
    δ (f * vf Z g) = -δ (vf Z f * g) := by
  rw [← add_eq_zero_iff_eq_neg,
    ← dist_δ.add ((test_Z tg).mul_left hf) (tg.mul_left (smooth_vfZ hf)),
    ← δ_Z (tg.mul_left hf)]
  refine δ_congr (((test_Z tg).mul_left hf).add (tg.mul_left (smooth_vfZ hf)))
    (test_Z (tg.mul_left hf)) fun X hx _ ↦ ?_
  exact (vf_mul ((hf X hx).differentiableAt (by simp)) (tg.differentiable X)).symm

end

abbrev dn := vf (E := ℂ) N
abbrev ddn (f : Fn) := dn (dn f)

theorem dn_mul (hf : Smooth f) (hg : Smooth g) (hx : Good X) :
    dn (f * g) X = f X * dn g X + dn f X * g X :=
  vf_mul ((hf _ hx).differentiableAt (by simp)) ((hg _ hx).differentiableAt (by simp))

theorem ddn_mul (hf : Smooth f) (hg : Smooth g) (hx : Good X) :
    ddn (f * g) X = f X * ddn g X + 2 * dn f X * dn g X + ddn f X * g X := by
  have e : dn (f * g) =ᶠ[𝓝 X] f * dn g + dn f * g :=
    hx.eventually.mono fun _ hy ↦ dn_mul hf hg hy
  have kf := smooth_vfN hf
  have kg := smooth_vfN hg
  rw [ddn, show dn (dn (f * g)) X = dn (f * dn g) X + dn (dn f * g) X from
    (vf_congr e).trans (vf_add
      ((hf _ hx).mul (kg _ hx) |>.differentiableAt (by simp))
      ((kf _ hx).mul (hg _ hx) |>.differentiableAt (by simp))),
    dn_mul hf kg hx, dn_mul kf hg hx]
  unfold ddn
  ring

/-! ## Reduced coefficients -/

def helix (s : Branch) (X : Quad) : ℂ := w s X / Q X

def endSpin (s : Branch) : Fn := vf Z (vf Z (helix s))

section
variable [AlgAPI]

def d2 (s : Branch) (X : Quad) : ℂ :=
  coeff 4 s X - Q X * w s X

def d1 (s : Branch) (X : Quad) : ℂ :=
  -(coeff 3 s X - 2 * dn (coeff 4 s) X) + 8 * dep X * w s X

def d0 (s : Branch) (X : Quad) : ℂ :=
  (coeff 2 s X - dn (coeff 3 s) X + ddn (coeff 4 s) X) -
    (pot s X * w s X + endSpin s X)

def region : Set Quad :=
  zone ∩ {X | Q X ≠ 0} ∩ AlgAPI.domain

theorem open_region : IsOpen region :=
  (open_zone.inter (isOpen_ne_fun ((smooth_Q (n := 1)).continuous)
    continuous_const)).inter AlgAPI.isOpen

theorem region_good (h : Good X) : X ∈ region :=
  ⟨⟨zone_good h, Q_ne h⟩, AlgAPI.good_sub h⟩

theorem frac_c (j s) : Fractional region (coeff j s) :=
  (AlgAPI.fractional j s).mono fun _ h ↦ h.2

theorem frac_dn (hf : Fractional region f) : Fractional region (dn f) :=
  vf_frac open_region (frac_N fun _ h ↦ h.1.2) hf

theorem frac_wr (s) : Fractional region (w s) :=
  (frac_w s).mono fun _ h ↦ h.1.1

theorem frac_helix (s) : Fractional region (helix s) :=
  (frac_wr s).cdiv (.ofReal (.of_smooth smooth_Q))
    fun _ h ↦ Complex.ofReal_ne_zero.mpr h.1.2

theorem frac_endSpin (s) : Fractional region (endSpin s) :=
  vf_frac open_region (.of_smooth smooth_Z)
    (vf_frac open_region (.of_smooth smooth_Z) (frac_helix _))

theorem frac_d2 (s) : Fractional region (d2 s) :=
  (frac_c _ _).sub (.mul (.ofReal (.of_smooth smooth_Q)) (frac_wr _))

theorem frac_d1 (s) : Fractional region (d1 s) :=
  let h : Fractional region dep := .of_smooth (qua_depth.contDiff.comp Lin.fst.contDiff)
  ((frac_c _ _).sub (.mul (.const _) (frac_dn (frac_c _ _)))).neg.add
    (.mul (.mul (.const _) h.ofReal) (frac_wr _))

theorem frac_d0 (s) : Fractional region (d0 s) :=
  let h : Fractional region (pot s) := (frac_pot s).mono fun _ h ↦ h.1.1
  (((frac_c _ _).sub (frac_dn (frac_c _ _))).add
    (frac_dn (frac_dn (frac_c _ _)))).sub ((h.mul (frac_wr _)).add (frac_endSpin _))

theorem smooth_of_frac (h : Fractional region f) : Smooth f := fun _ hx ↦
  (h.contDiffAt (open_region.mem_nhds (region_good hx))).of_le le_top

theorem smooth_helix (s) : Smooth (helix s) := smooth_of_frac (frac_helix s)

theorem smooth_endSpin (s) : Smooth (endSpin s) := smooth_of_frac (frac_endSpin s)

def reduced (s : Branch) (f : Fn) : Fn :=
  d2 s * ddn f + d1 s * dn f + d0 s * f

theorem test_reduced (tf : Test good f) (s) : Test good (reduced s f) :=
  (((test_N (test_N tf)).mul_left (smooth_of_frac (frac_d2 s))).add
    ((test_N tf).mul_left (smooth_of_frac (frac_d1 s)))).add
    (tf.mul_left (smooth_of_frac (frac_d0 s)))

private def raw (s : Branch) (f : Fn) : Fn :=
  coeff 2 s * f - dn (coeff 3 s * f) + ddn (coeff 4 s * f)

private theorem test_raw (tf : Test good f) (s) : Test good (raw s f) :=
  ((test_coeff tf _ _).subtract (test_N (test_coeff tf _ _))).add
    (test_N (test_N (test_coeff tf _ _)))

private theorem bulk_eq [DistAPI] (tf : Test good f) (s) :
    bulk s f = δ (raw s f) := by
  have h j := test_coeff tf j s
  simp only [bulk, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [δn_N (h 3) 0, δn_N (h 4) 1, δn_N (test_N (h 4)) 0, neg_neg,
    raw, dist_δ.add ((h 2).subtract (test_N (h 3))) (test_N (test_N (h 4))),
    dist_δ.sub (h 2) (test_N (h 3)), sub_eq_add_neg]

private theorem pointwise (hf : ContDiff ℝ ∞ f) (s) (h : Good X) :
    (raw s f - sample s f) X =
      (reduced s f + (endSpin s * f - helix s * vf Z (vf Z f))) X := by
  have sf : Smooth f := fun _ _ ↦ hf.contDiffAt
  have sc j := smooth_of_frac (frac_c j s)
  simp only [raw, sample, reduced, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    d2, d1, d0, helix]
  rw [dn_mul (sc _) sf h, ddn_mul (sc _) sf h, lap_split hf (Q_ne h)]
  simp only [Complex.real_smul, ddn, dn]
  push_cast
  ring

variable [SchAPI] [DistAPI]

theorem diff_reduced (tf : Test good f) (s) :
    diff s f = δ (reduced s f) := by
  have ta := tf.mul_left (smooth_endSpin s)
  have tb := (test_Z (test_Z tf)).mul_left (smooth_helix s)
  have tr := test_reduced tf s
  rw [diff, bulk_eq tf, axis, ← dist_δ.sub (test_raw tf s) (test_sample tf s)]
  refine (δ_congr ((test_raw tf s).subtract (test_sample tf s))
    (tr.add (ta.subtract tb)) (fun _ hx _ ↦ pointwise tf.smooth s hx)).trans ?_
  rw [dist_δ.add tr (ta.subtract tb), dist_δ.sub ta tb,
    δ_Z_shift (smooth_helix s) (test_Z tf), δ_Z_shift (smooth_vfZ (smooth_helix s)) tf,
    neg_neg, endSpin, sub_self, add_zero]

private theorem dist_mul (hf : Fractional region f) :
    DistOn good (fun g ↦ δ (f*g)) :=
  dist_δ.mul isOpen_good fun _ hx ↦ (smooth_of_frac hf _ hx).contDiffWithinAt

theorem dist_diff (s) : DistOn good (diff s) := by
  apply (((((dist_mul (frac_d2 s)).vf isOpen_good on_N).vf isOpen_good on_N).op_add
    ((dist_mul (frac_d1 s)).vf isOpen_good on_N)).op_add (dist_mul (frac_d0 s))).congr
  intro v tv
  have h2 := (test_N (test_N tv)).mul_left (smooth_of_frac (frac_d2 s))
  have h1 := (test_N tv).mul_left (smooth_of_frac (frac_d1 s))
  have h0 := tv.mul_left (smooth_of_frac (frac_d0 s))
  rw [diff_reduced tv, reduced, dist_δ.add (h2.add h1) h0, dist_δ.add h2 h1]
  rfl

end

/-! ## Phase curves -/

open Lor

def turn (u : ℝ × ℝ) := tor (u, 0)

theorem br_turn (u X) : br (turn u X) = cis (u.1 + u.2) * br X :=
  bracket_phase ..

theorem Q_turn (u X) : Q (turn u X) = Q X := by
  rw [Q_val, Q_val, br_turn]
  simp [Complex.normSq_eq_norm_sq]

open Spin

theorem Z_eq (Y) : Z Y = J (-2 * br Y) Y := by
  rw [Z, ← bil_J.smul_left, ← bil_J.smul_left, ← bil_J.add_left]
  congr 1
  apply Complex.ext <;> simp [b1, b2, Complex.real_smul]

theorem bend_turn (c s t a) :
    bend (cis (s+t) * c) (phase t a) = phase s (bend c a) := by
  apply asSpin_injective
  rw [asSpin_bend, asSpin_phase_cis, star_smul, smul_smul,
    asSpin_phase_cis, asSpin_bend, smul_smul]
  congr 1
  rw [Complex.star_def, conj_cis, mul_right_comm, ← cis_add,
    add_neg_cancel_right]

theorem turn_eq (u Y) :
    turn u Y = ((phase u.1 Y.1.1, phase u.2 Y.1.2), Y.2) :=
  Prod.ext rfl (phases_zero _)

theorem Z_turn (u Y) : Z (turn u Y) = turn u (Z Y) := by
  rw [Z_eq, Z_eq, br_turn, mul_left_comm, turn_eq, J, J, turn_eq]
  simp only [bend_turn, (lin_phase _).map_neg]
  rw [add_comm u.1, bend_turn]

def curve (X : Quad) (u : ℝ × ℝ) (t : ℝ) := turn (t • u) X

@[simp] theorem curve_zero (u Y) : curve Y u 0 = Y := by
  rw [curve, zero_smul]
  exact tor_zero Y

variable {u : ℝ × ℝ}

theorem curve_flow (hv : Z X = Lor.vel (u,0) X) (t) :
    HasDerivAt (curve X u) (Z (curve X u t)) t := by
  have d0 : HasDerivAt (curve X u) (Z X) 0 := by
    change HasDerivAt (fun t ↦ tor (t • u, 0) X) _ _
    simpa only [Prod.smul_mk, smul_zero, zero_smul,
      show ((0,0) : Ang) = 0 from rfl, tor_zero, ← hv] using deriv_tor 0 (u,0) X
  have dt : HasDerivAt (fun s ↦ curve X u (s-t)) (Z X) t := by
    simpa only [Function.comp_def, one_smul] using
      (show HasDerivAt _ _ (t-t) from (sub_self t).symm ▸ d0).scomp t (h := (· - t))
        ((hasDerivAt_id' t).sub_const t)

  have hl : Lin (turn (t • u)) := (ortho_tor _).toLin
  have e (s) : turn (t • u) (curve X u (s-t)) = curve X u s := by
    simp only [curve, turn, ← tor_add, Prod.mk_add_mk, add_zero, ← add_smul, add_sub_cancel]
  rw [curve, Z_turn]
  simpa only [Function.comp_def, Lin.clm_apply, e] using
    hl.clm.hasFDerivAt.comp_hasDerivAt t dt

theorem curve_music (s X u t) :
    helix s (curve X u t) = cis (t * (4 * tone s.1 u)) * helix s X := by
  rw [curve, helix, Q_turn, turn, w_turn, tone_smul, ← cis_nat_mul, helix]
  norm_num
  rw [mul_left_comm (4:ℝ), mul_div_assoc]

private theorem curve_pitch (s X u t) :
    HasDerivAt (helix s ∘ curve X u)
      (helix s (curve X u t) * (Complex.I * (4 * tone s.1 u))) t := by
  have e := ((hasDerivAt_cis _).scomp t
    ((hasDerivAt_id' t).mul_const (4 * tone s.1 u))).mul_const (helix s X)
  simp only [Function.comp_def, one_mul, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat, ← curve_music] at e
  convert! e using 1
  rw [curve_music]
  ring

private theorem two_deriv {path : ℝ → Quad} {L : VF}
    (e : path 0 = X) (hp : ∀ᶠ t in 𝓝 0, HasDerivAt path (L (path t)) t)
    (hL : ContDiffAt ℝ ∞ L X) (hf : ContDiffAt ℝ ∞ f X) :
    vf L f X = deriv (f ∘ path) 0 ∧
      vf L (vf L f) X = deriv (deriv (f ∘ path)) 0 := by
  subst X
  have eq : deriv (f ∘ path) =ᶠ[𝓝 0] vf L f ∘ path := by
    have h1 : ContDiffAt ℝ 1 f (path 0) := hf.of_le (by simp)
    filter_upwards [hp, hp.self_of_nhds.continuousAt.eventually
      (h1.eventually (by simp))] with t ht hd
    exact ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t ht).deriv
  refine ⟨eq.eq_of_nhds.symm, ?_⟩
  rw [eq.deriv_eq]
  exact (((vf_smooth hL hf).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 hp.self_of_nhds).deriv.symm

theorem endSpin_curve (s) (h : ContDiffAt ℝ ∞ (helix s) X)
    (hv : Z X = Lor.vel (u,0) X) :
    endSpin s X = -(4 * tone s.1 u : ℂ)^2 * helix s X := by
  rw [endSpin, (two_deriv (curve_zero _ _) (Eventually.of_forall (curve_flow hv))
    smooth_Z.contDiffAt h).2, show deriv _ = _ from funext (fun t ↦ (curve_pitch s X u t).deriv)]
  have d := ((curve_pitch s X u 0).mul_const (Complex.I * (4 * tone s.1 u))).deriv
  simp only [Function.comp_def, curve_zero] at d
  rw [d]
  linear_combination helix s X * (4 * tone s.1 u : ℂ)^2 * Complex.I_sq

/-! ## Canonical geometry -/

open Plane.Can Matrix Sheet

def cut (a b : ℝ) (D : Pr) : Quad := ((a • m,b • n),D)

def speed (a b : ℝ) : ℝ × ℝ := (4*b^2, -4*a^2)

section

variable (a b : ℝ) (D : Pr)

theorem br_cut : br (cut a b D) = -2 * Complex.I * a * b := by
  have e : bracket m n = -2 * Complex.I := by
    apply Complex.ext <;> norm_num [bracket, m, n, wedge, asSpin]
  rw [br, cut, bil_bracket.smul_left, bil_bracket.smul_right, e,
    Complex.real_smul, Complex.real_smul]
  ring

theorem dep_cut : dep (cut a b D) = a^2 - b^2 := by
  change rad (a • m) + rad (b • n) = _
  simpa [axisCol, sub_eq_add_neg] using
    congrArg₂ (· + ·) (rad_axisCol a 0) (rad_axisCol 0 b)

theorem b1_cut : b1 (cut a b D) = 4*a*b := by simp [b1, br_cut]; ring

theorem b2_cut : b2 (cut a b D) = 0 := by simp [b2, br_cut]

theorem Q_cut : Q (cut a b D) = 16*a^2*b^2 := by rw [Q, b1_cut, b2_cut]; ring

theorem star_m : star (asSpin m) = asSpin n := by
  apply ext2 <;> apply Complex.ext <;> simp [m, n, asSpin]

theorem star_n : star (asSpin n) = asSpin m := by rw [← star_m, star_star]

theorem J1_cut :
    J1 (cut a b D) = ((b • m, -(a • n)), 0) := by
  refine Prod.ext (pr_ext ?_ ?_) rfl <;>
    simp [J1, J, cut, asSpin_bend, lin_asSpin.map_neg, asSpin_smul,
      star_smul, star_m, star_n]

theorem N_cut (ha : a ≠ 0) (hb : b ≠ 0) :
    N (cut a b D) = (((1/(4*a)) • m, (-1/(4*b)) • n), 0) := by
  rw [N, Q_cut, P, b1_cut, b2_cut, zero_smul, add_zero, J1_cut]
  simp only [Prod.smul_mk, smul_zero, ← neg_smul, smul_smul]
  congr 3 <;> field_simp <;> norm_num

theorem Z_cut : Z (cut a b D) = Lor.vel (speed a b,0) (cut a b D) := by
  rw [Z, b2_cut, b1_cut, neg_zero, zero_smul, zero_add]
  refine Prod.ext (pr_ext ?_ ?_) ?_
  · simp only [cut, J2, J, Prod.smul_mk, Lor.vel, vel2, speed, vel1]
    rw [asSpin_smul, asSpin_bend, asSpin_smul, star_smul, star_n,
      asSpin_smul, cact_scalar, asSpin_smul]
    funext i
    simp [Complex.real_smul]
    ring
  · simp only [cut, J2, J, Prod.smul_mk, Lor.vel, vel2, speed, vel1]
    rw [asSpin_smul, lin_asSpin.map_neg, asSpin_bend, asSpin_smul, star_smul, star_m,
      asSpin_smul, cact_scalar, asSpin_smul]
    funext i
    simp [Complex.real_smul]
    ring
  · simp [J2, J, Lor.vel, vel2, vel1]
    rfl

end

def root (t : ℝ) := Real.sqrt (canR t)
def outPair (t : ℝ) : Pr := (m + (2*t) • n, (-t) • m + (2:ℝ) • n)

section

variable (t : ℝ)

theorem root_pos : 0 < root t := Real.sqrt_pos.mpr (canR_pos _)

theorem root_sq : root t ^ 2 = canR t := Real.sq_sqrt (canR_pos _).le

theorem can_cut : canonical t 0 = cut (root t) (2 * root t) (outPair t) := by
  have e : Real.sqrt (bSq t 0) = 2 * root t := by
    simp only [bSq, zero_div, sub_zero]
    rw [Real.sqrt_mul (by norm_num)]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rfl
  simp [canonical, cut, outPair, aSq, e, root]

theorem d_can_old (B : ℝ) (ha : 0 < aSq t B) (hb : 0 < bSq t B) :
    HasDerivAt (canonical t) (N (canonical t B)) B := by
  have da := (hasDerivAt_const B (canR t)).add ((hasDerivAt_id' B).div_const 2)
  have db := (hasDerivAt_const B (4 * canR t)).sub ((hasDerivAt_id' B).div_const 2)
  have dm : HasDerivAt (fun x ↦ Real.sqrt (aSq t x)) (1/(4 * Real.sqrt (aSq t B))) B := by
    convert! da.sqrt ha.ne' using 1
    simp only [aSq, Pi.add_apply]
    ring
  have dn' : HasDerivAt (fun x ↦ Real.sqrt (bSq t x)) (-1/(4 * Real.sqrt (bSq t B))) B := by
    convert! db.sqrt hb.ne' using 1
    simp only [bSq, Pi.sub_apply]
    ring
  have k (x) : canonical t x = cut (Real.sqrt (aSq t x)) (Real.sqrt (bSq t x)) (outPair t) := rfl
  rw [k, N_cut _ _ _ (Real.sqrt_pos.mpr ha).ne' (Real.sqrt_pos.mpr hb).ne']
  exact ((dm.smul_const m).prodMk (dn'.smul_const n)).prodMk (hasDerivAt_const B (outPair t))

theorem d_can : ∀ᶠ t' in 𝓝 0, HasDerivAt (canonical t) (N (canonical t t')) t' :=
  (near_pos t).mono fun _ h ↦ d_can_old t _ h.1 h.2

theorem Q_can : Q (canonical t 0) = 64 * canR t ^ 2 := by
  rw [can_cut, Q_cut, mul_pow, root_sq]
  ring

theorem dep_can : dep (canonical t 0) = -3 * canR t := by
  rw [can_cut, dep_cut, mul_pow, root_sq]
  ring

theorem slope_root :
    slope t = (root t)⁻¹ • mat2 1 t (-t) 1 := slope_eq t

private theorem mix_raw (C : Pr) :
    mix C (mat2 1 t (-t) 1) = (C.1 + (-t) • C.2, t • C.1 + C.2) := by
  apply pr_ext
  · rw [mix_fst, mat2_00, mat2_10, one_smul, lin_asSpin.map_add, asSpin_smul,
      ← Complex.coe_smul, Complex.ofReal_neg]
  · rw [mix_snd, mat2_01, mat2_11, one_smul, lin_asSpin.map_add, asSpin_smul, Complex.coe_smul]

theorem mix_out : mix (outPair t) (slope t) = (root t • m, (2 * root t) • n) := by
  have h0 := (root_pos t).ne'
  rw [slope_root, bil_mix.smul_right, mix_raw, inv_smul_eq_iff₀ h0]
  rw [outPair, Prod.smul_mk, smul_smul, ← sq, root_sq, smul_smul, mul_left_comm _ 2,
    ← sq, root_sq, canR]
  exact Prod.ext (by dsimp; module) (by dsimp; module)

theorem can_seed : canonical t 0 = seed (outPair t) t := by
  rw [can_cut, seed, mix_out]
  rfl

theorem can_Q_ne : Q (canonical t 0) ≠ 0 := by
  rw [Q_can]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (canR_pos _).ne')

theorem out_det : (asPairMat (outPair t)).det ≠ 0 := by
  intro h0
  apply can_Q_ne t
  rw [Q_val, br, ← det_asPairMat, can_seed, seed, asPairMat_mix, det_mul, h0]
  simp

theorem via_can : via (canonical t 0) = slope t := by
  rw [can_seed, via_seed (out_det t)]

attribute [local simp] mat2_00 mat2_01 mat2_10 mat2_11

theorem z_can : z (canonical t 0) = s2 t := by
  rw [z, via_can, slope_root]
  simp [Complex.real_smul, s2]
  rw [← root_sq]
  ring

theorem spin_can (s : Branch) : Spec.Gate.spinOffset s.1 = (κ s : ℂ) := by
  rcases s with ⟨⟨_|_,_|_⟩,_⟩ <;> simp [Spec.Gate.spinOffset, Spec.sector, κ]

theorem speed_tone (s : Branch) :
    tone s.1 (speed (root t) (2 * root t)) = shift s * (8 * canR t) := by
  rcases s with ⟨⟨_|_,_|_⟩,_⟩ <;> simp [tone, speed, shift, mul_pow, root_sq] <;> ring

theorem highSpin_slope (i j) : highSpin (slope t) i j =
    ((if i = j then 1 / canR t^4 else t^8 / canR t^4 : ℝ) : ℂ) := by
  rw [highSpin, slope_root, ← root_sq]
  fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring

theorem lowSpin_slope (i j) : lowSpin (slope t) i j = if i = j then 1 else 0 := by
  simp [lowSpin, det_slope]

theorem weight_slope (s) : weight (slope t) s = (Plane.Can.h t s.1 s.2 : ℂ) := by
  rcases s with ⟨⟨_|_,_|_⟩,⟨_|_,_|_⟩⟩ <;>
    simp [weight, Spec.sector, Spec.pole, lowSpin_slope, highSpin_slope, Plane.Can.h, signsCompl]

theorem w_can (s) : Axis.w s (canonical t 0) = (Plane.Can.w t s : ℂ) := by
  rw [Axis.w, z_can, via_can, weight_slope, Plane.Can.w]
  push_cast
  rfl

end

section

variable [AlgAPI] {t : ℝ} (ht : Visible t)

include ht

theorem can_region : canonical t 0 ∈ region :=
  ⟨⟨⟨out_det t, by
      rw [z_can, s2]
      exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ht.pos.ne'))
        (pow_ne_zero _ (canR_pos t).ne')⟩, can_Q_ne t⟩,
    AlgAPI.canonical_mem ht⟩

theorem endSpin_can (s) :
    endSpin s (canonical t 0) = -16 * (shift s : ℂ)^2 * Axis.w s (canonical t 0) := by
  have h := ((frac_helix s).contDiffAt (open_region.mem_nhds (can_region ht)))
  rw [endSpin_curve s (h.of_le le_top)
      (u := speed (root t) (2*root t)) (by rw [can_cut]; exact Z_cut ..),
    helix, speed_tone, Q_can]
  push_cast
  have h0 : (canR t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (canR_pos t).ne'
  rw [← mul_div_assoc, div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ h0))]
  ring

theorem derivs_can (hf : Fractional region f) :
    dn f (canonical t 0) = deriv (fun B ↦ f (canonical t B)) 0 ∧
    ddn f (canonical t 0) = deriv (deriv (fun B ↦ f (canonical t B))) 0 :=
  two_deriv rfl (d_can t) (smooth_N (can_Q_ne t))
    ((hf.contDiffAt (open_region.mem_nhds (can_region ht))).of_le le_top)

theorem d2_can (s) : d2 s (canonical t 0) = 0 := by
  have e := (AlgAPI.values ht s).two
  rw [d2, e, Q_can, w_can, K2]
  push_cast
  ring

theorem d1_can (s) : d1 s (canonical t 0) = 0 := by
  have e := (AlgAPI.values ht s).one
  rw [d1, (derivs_can ht (frac_c _ _)).1, e, dep_can, w_can, K1]
  push_cast
  ring

theorem d0_can (s) : d0 s (canonical t 0) = 0 := by
  have e := (AlgAPI.values ht s).zero
  rw [d0, (derivs_can ht (frac_c _ _)).1, (derivs_can ht (frac_c _ _)).2, e,
    endSpin_can ht, w_can, pot, z_can, spin_can s, K0]
  push_cast
  ring

end

/-! ## Propagation

A fractional function vanishing on the canonical family vanishes
on the good sheet, provided it satisfies the infinitesimal relative
invariance furnished by the Ward identities. Indeed, join a canonical
point to a good point of its orbit by a path of matrices and phases (an
analytic path, not required to stay on the good set, or even in the
matrix group). Infinitesimal invariance near the good endpoint propagates
along the path by analytic continuation after denominators are cleared.
Now near the canonical endpoint use infinitesimal invariance to get
vanishing, by first-order ODE uniqueness. Propagate the vanishing back.
-/

def Vanishes (f : Fn) : Prop := ∀ X, Good X → fault X = 0 → f X = 0

def Relative (s : Branch) (k : ℕ) (f : Fn) : Prop :=
  ∀ X, Good X → fault X = 0 →
    ∀ M u, vf (gen M u) f X = rate s k M u * f X

private theorem ode {a y : ℝ → ℂ} (ha : ContinuousAt a 0) (hy : y 0 = 0)
    (h : ∀ᶠ t in 𝓝 0, HasDerivAt y (a t * y t) t) : y =ᶠ[𝓝 0] 0 := by
  let C : NNReal := ⟨‖a 0‖+1, by positivity⟩
  refine ODE_solution_unique_of_eventually (K := C) (s := fun _ ↦ Set.univ)
    (v := fun t z ↦ a t * z) ?_ (h.mono fun _ ht ↦ ⟨ht, Set.mem_univ _⟩) ?_ hy
  · filter_upwards [ha.norm.eventually (gt_mem_nhds (lt_add_one _))] with t ht
    apply LipschitzWith.lipschitzOnWith
    refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_
    rw [dist_eq_norm, ← mul_sub, norm_mul, dist_eq_norm]
    exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
  · refine Eventually.of_forall fun t ↦ ⟨?_, Set.mem_univ _⟩
    simp only [Pi.zero_apply, mul_zero]
    exact hasDerivAt_const t _

private theorem frequently_visible (t : ℝ) (ht : 0 < t) : ∃ᶠ r in 𝓝 t, Visible r := by
  have h (u : ℝ) : ∀ᶠ r in 𝓝[≠] t, r ≠ u := by
    by_cases e : t = u
    · subst u; exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds e).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ r in 𝓝[≠] t, Visible r := by
    filter_upwards [h (1/2), h 2,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with r h1 h2 h3
    exact ⟨h3,h1,h2⟩
  exact he.frequently.filter_mono nhdsWithin_le_nhds

section
variable [AlgAPI] {s : Branch} {k : ℕ}

attribute [local irreducible] Lor.rate

omit [AlgAPI] in
private theorem rate_cont (s k) {G : ℝ → CM 2} (hg : ContinuousAt G 0)
    (hd : (G 0).det ≠ 0) (B : CM 2) (a : Ang) :
    ContinuousAt (fun t ↦ rate s k (B * (G t)⁻¹) a) 0 := by
  have hi : ContinuousAt (fun t ↦ (G t)⁻¹) 0 := by
    refine (continuousAt_matrix_inv (G 0) ?_).comp hg
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext fun _ ↦ Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ hd
  have hu : ContinuousAt (fun t ↦ (B * (G t)⁻¹, a)) 0 :=
    (continuousAt_const.mul hi).prodMk continuousAt_const
  have he := (lin_rate s k).continuous.continuousAt.comp hu
  exact he

theorem propagate (hf : Fractional region f) (hr : Relative s k f)
    (hz : ∀ t, Visible t → f (canonical t 0) = 0) : Vanishes f := by
  refine fun X hx hx0 ↦ sheet_vanish
    (fun _ h ↦ (smooth_of_frac hf _ h).continuousAt.continuousWithinAt)
    frequently_visible ?_ hx hx0
  intro r h
  refine ⟨outPair r, out_det r, ?_⟩
  rw [← can_seed]
  intro A a _ hg
  let X₀ := canonical r 0
  change Good (cquad A (tor a X₀)) at hg
  change f (cquad A (tor a X₀)) = 0
  let B := A - 1
  let G (t : ℝ) := 1 + t • B
  let p (t : ℝ) := cquad (G t) (tor (t • a) X₀)
  let S := p ⁻¹' region
  have hG : ContDiff ℝ ω G := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hp : ContDiff ℝ ω p :=
    bil_cquad.contDiff.comp (hG.prodMk
      (contDiff_tor.comp ((contDiff_id.smul (contDiff_const (c := a))).prodMk
        (contDiff_const (c := X₀)))))
  have g0 : G 0 = 1 := by simp [G]
  have p0 : p 0 = X₀ := by simp [p, g0]
  have p1 : p 1 = cquad A (tor a X₀) := by simp [p, G, B]
  have h0 : 0 ∈ S := show p 0 ∈ region from by rw [p0]; exact can_region h
  have h1 : Good (p 1) := by rw [p1]; exact hg
  have hs : IsOpen S := open_region.preimage hp.continuous
  have hfault t : fault (p t) = 0 := by
    apply fault_cquad
    rw [fault_tor]
    exact (fault_canonical r).self_of_nhds
  have hm : Set.MapsTo p S region := fun _ h ↦ h
  have transport (M u t) (ht : t ∈ S) :
      vf (gen M u) f (p t) = rate s k M u * f (p t) := by
    have fd := vf_frac open_region (.of_smooth (lin_gen M u).contDiff) hf
    refine sub_eq_zero.mp
      (((fd.sub (.mul (.const (rate s k M u)) hf)).comp hp hm).vanish
        (hs.mem_nhds (show 1 ∈ S from region_good h1)) ?_ ht)
    filter_upwards [hp.continuous.continuousAt.eventually h1.eventually] with x hx
    exact sub_eq_zero.mpr (hr _ hx (hfault x) M u)
  rw [← p1]
  refine (hf.comp hp hm).vanish (hs.mem_nhds h0) ?_ (show 1 ∈ S from region_good h1)
  have hd : (G 0).det ≠ 0 := by rw [g0, det_one]; exact one_ne_zero
  have zero : f (p 0) = 0 := by rw [p0]; exact hz r h
  refine ode (rate_cont s k hG.continuous.continuousAt hd B a) zero ?_
  · filter_upwards [hs.mem_nhds h0,
      hG.continuous.matrix_det.continuousAt.eventually_ne hd] with t ht hi
    have dG : HasDerivAt G B t := by
      simpa only [one_smul, G] using (((hasDerivAt_id' t).smul_const B).const_add 1)
    rw [← transport _ _ t ht]
    have df := (hf.contDiffAt (open_region.mem_nhds (hm ht))).differentiableAt (by simp)
    exact df.hasFDerivAt.comp_hasDerivAt t (deriv_path dG hi a X₀)

end

/-! ## Extracting a single branch -/

variable {s : Branch}

/-- In the flipped coordinates: avoid sheets from all other
(non-complementary) branches. -/
def hall (s : Branch) : Set Quad :=
  good ∩ {X | ∀ t, t ≠ s → t ≠ branchCompl s → radial (quadFlips t (quadFlips s X)) ≠ 0}

theorem hall_open (s) : IsOpen (hall s) := by
  refine isOpen_good.inter ?_
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite (fun t ↦ isOpen_iInter_of_finite (fun _ ↦
    isOpen_iInter_of_finite (fun _ ↦ ?_)))
  exact isOpen_ne_fun ((qua_radial.contDiff (n := 1)).continuous.comp
    ((lin_quadFlips t).continuous.comp (lin_quadFlips s).continuous)) continuous_const

theorem hall_good (s) : hall s ⊆ good := Set.inter_subset_left

theorem hall_mem (s) (hx : Good X) (h0 : fault X = 0) : X ∈ hall s :=
  have hz : radial (quadFlips s (quadFlips s X)) = 0 := by
    rw [quadFlips_quadFlips]; exact congrArg Prod.snd h0
  ⟨hx, fun t h h' e ↦ ((hx.mirror s).branch_unique e hz).elim h h'⟩

theorem hall_sub (s) : Submerses (hall s) fault :=
  ⟨hall_open s, qua_fault.contDiff.contDiffOn, fun _ h ↦ surj_fault h.1⟩

private theorem dn_out (h : f =ᶠ[𝓝 X] 0) : dn f =ᶠ[𝓝 X] 0 := by
  filter_upwards [h.eventuallyEq_nhds] with Y hY
  rw [dn, vf_congr hY]
  simp [vf]

section

variable [AlgAPI]

def totalDiff (f : Fn) := ∑ t, diff t (f ∘ quadFlips t)

variable [SchAPI] [DistAPI]

omit [AlgAPI] in
private theorem δ_zero (tf : Test good f) (v : Vanishes f) : δ f = 0 :=
  (δ_congr tf Test.zero v).trans dist_δ.zero

theorem diff_out (s) (tf : Test good f)
    (h : ∀ X, fault X = 0 → f =ᶠ[𝓝 X] 0) : diff s f = 0 := by
  rw [diff_reduced tf]
  refine δ_zero (test_reduced tf s) fun X _ h0 ↦ ?_
  have e := h X h0
  simp [reduced, ddn, (dn_out (dn_out e)).eq_of_nhds, (dn_out e).eq_of_nhds, e.eq_of_nhds]

theorem isolate (tf : Test (hall s) f) :
    totalDiff (f ∘ quadFlips s) = 2 * diff s f := by
  have tg := tf.mono (hall_good s)
  let val (t) := diff t ((f ∘ quadFlips s) ∘ quadFlips t)
  have d : val s = diff s f := by simp [val, Function.comp_def]
  have ec (X) : quadFlips s (quadFlips (branchCompl s) X) = back X := by
    simp [back, quadFlips, branchCompl, flips, signsCompl, ← mirror_xor]
  have dc : val (branchCompl s) = diff s f := by
    rw [← diff_back tg s]; simp only [val, Function.comp_def, ec]
  have d0 : ∀ t ∈ Finset.univ, t ∉ ({s, branchCompl s} : Finset _) → val t = 0 := by
    intro t _ hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    refine diff_out _ (test_flips (test_flips tg s) t) fun X h0 ↦ ?_
    have out : quadFlips s (quadFlips t X) ∉ hall s := by
      intro hy
      apply hy.2 t hn.1 hn.2
      rw [quadFlips_quadFlips, quadFlips_quadFlips]
      exact congrArg Prod.snd h0
    exact (tf.eventually_out out).comp_tendsto
      ((lin_quadFlips s).continuous.comp (lin_quadFlips t).continuous).continuousAt
  have ne : s ≠ branchCompl s := (show ∀ t, t ≠ branchCompl t by decide) s
  rw [show totalDiff _ = ∑ t, val t from rfl,
    ← Finset.sum_subset (Finset.subset_univ _) d0,
    Finset.sum_insert (by simpa using ne), Finset.sum_singleton, d, dc, two_mul]

end

/-! ## Ward equation for a leading coefficient -/

def rho (X : Quad) := (radial X : ℂ)

theorem smooth_rho : Smooth rho := fun _ _ ↦
  (Complex.ofRealCLM.contDiff.comp qua_radial.contDiff).contDiffAt

theorem rho_zero (h0 : fault X = 0) : rho X = 0 := by
  rw [rho, show radial X = 0 from congrArg Prod.snd h0, Complex.ofReal_zero]

theorem test_box (tf : Test (hall s) f) (v) : Test (hall s) (boxOp v f) := by
  have e : boxOp v f = ∑ j : Col, signLeg j.1 • (fun X ↦
      fderiv ℝ (fun Y ↦ fderiv ℝ f Y (insertCol j v)) X (insertCol j v)) := by
    funext X; rw [Finset.sum_apply]; rfl
  rw [e]
  exact test_sum fun _ _ ↦ ((tf.fderiv_apply _).fderiv_apply _).smul _

section

variable [SchAPI] [DistAPI] {K : PairOp} {k : ℕ}

private theorem δ_gen (tf : Test good f) (M u) :
    δ (vf (gen M u) f) = (-4 * (M.trace.re : ℂ)) * δ f := by
  have e := sub_fault.push_vector tf (lin_gen M u) (bil_out.right M)
    (fun X _ ↦ d_fault_gen M u X) 0
  rw [(bil_out.right M).map_zero, map_zero, zero_add,
    trace_out, trace_gen, show 4 * M.trace.re - 8 * M.trace.re = -4 * M.trace.re by ring,
    Complex.real_smul] at e
  push_cast at e
  exact e

private theorem relative_aux (h : IsPairOp K) (sf : Smooth f) {b : ℂ} (hb : b ≠ 0)
    (hm : ∀ g, Test (hall s) g → moment (flipKernel K s) k g = b * δ (f*g))
    (tg : Test (hall s) g) (M u) :
    δ (f * vf (gen M u) g) =
      (-4 * (M.trace.re : ℂ) - rate s k M u) * δ (f*g) := by
  have zero (q : Fn) (tq : Test (hall s) q) :
      moment (flipKernel K s) (k+1) q = 0 := by
    have tr := tq.mul_left (fun _ hy ↦ smooth_rho _ hy.1)
    rw [show moment (flipKernel K s) (k+1) q = moment (flipKernel K s) k (rho*q) by
      simp [moment, pow_succ, Complex.real_smul, rho, mul_assoc]]
    rw [hm _ tr, δ_zero ((tr.mono (hall_good _)).mul_left sf) (fun X _ h0 ↦ by
      simp [rho_zero h0]), mul_zero]
  apply mul_left_cancel₀ hb
  rw [mul_left_comm b _ (δ (f*g)), ← hm _ tg,
    ← hm (vf (gen M u) g) (tg.vf (fun _ _ ↦ (lin_gen M u).contDiff.contDiffAt))]
  exact moment_gen h s k tg.rapid (fun v ↦ zero _ (test_box tg v)) M u

theorem relative_of_moment (h : IsPairOp K) (sf : Smooth f) {b : ℂ} (hb : b ≠ 0)
    (hm : ∀ g, Test (hall s) g → moment (flipKernel K s) k g = b * δ (f*g)) :
    Relative s k f := by
  intro X hx h0 M u
  let r := rate s k M u
  let a (Y) := vf (gen M u) f Y - r * f Y
  have sv : ∀ Y, ContDiffAt ℝ ∞ (gen M u) Y :=
    fun _ ↦ (lin_gen M u).contDiff.contDiffAt
  have sa : Smooth a := fun Y hy ↦
    (vf_smooth (sv Y) (sf Y hy)).sub (contDiffAt_const.mul (sf Y hy))
  refine sub_eq_zero.mp (((hall_sub s).delta_zero_exact
    (a := a) (fun _ hy ↦ (sa _ hy.1).contDiffWithinAt) (0,1)).mp ?_
    X (hall_mem s hx h0) h0)
  intro v tv
  have tg := tv.mono (hall_good _)
  have t1 := tg.mul_left sf
  have t2 : Test good (f * vf (gen M u) v) := (tg.vf fun _ _ ↦ sv _).mul_left sf
  have t3 : Test good (vf (gen M u) (f*v)) := t1.vf fun _ _ ↦ sv _
  have e : δ (a * v) =
      δ (vf (gen M u) (f*v) - f * vf (gen M u) v - r • (f*v)) := by
    refine δ_congr (tg.mul_left sa) ((t3.subtract t2).subtract (t1.smul _)) fun Y hy _ ↦ ?_
    have d := vf_mul (V := gen M u) ((sf Y hy).differentiableAt (by simp))
      (tv.differentiable Y)
    change vf _ (f*v) _ = _ at d
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, d]
    ring
  change δ (a*v) = 0
  rw [e, dist_δ.sub (t3.subtract t2) (t1.smul _), dist_δ.sub t3 t2,
    dist_δ.smul _ t1, δ_gen t1, relative_aux h sf hb hm tv]
  simp only [smul_eq_mul, r]
  ring

end

theorem dn_rho (hx : Good X) : dn rho X = 1 := by
  have d := vf_N_fault (Q_ne hx)
  rw [vf, d_fault] at d
  have de := congrArg Prod.snd d
  dsimp only at de
  rw [dn, vf, show rho = Complex.ofRealCLM ∘ radial from rfl,
    (Complex.ofRealCLM.hasFDerivAt.comp X
      (qua_radial.differentiable X).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, de]
  exact Complex.ofReal_one

/-! ## Descending through the three coefficients -/

variable [AlgAPI] [SchAPI] [DistAPI] {K : PairOp} (h : IsPairOp K)
  {c : ℂ} (hc : c ≠ 0)
  (eqn : ∀ g : Fn, Test good g → kernel K g = c * totalDiff g)

section
include h hc eqn

theorem lift_coeff (s : Branch) (k : ℕ)
    (ff : Fractional region f)
    (hz : ∀ t, Visible t → f (canonical t 0) = 0)
    (d : ℂ) (hd : d ≠ 0)
    (he : ∀ g, Smooth g → ∀ X, Good X → fault X = 0 →
      reduced s (rho^k * g) X = d * (f X * g X)) : Vanishes f := by
  have sf := smooth_of_frac ff
  refine propagate (s := s) (k := k) ff
    (relative_of_moment h sf (mul_ne_zero (mul_ne_zero hc (by norm_num : (2:ℂ) ≠ 0)) hd) ?_)
    hz
  intro v tv
  have tg := tv.mono (hall_good _)
  have tr := tv.mul_left (z := rho^k)
    (fun _ hy ↦ (smooth_rho _ hy.1).pow k)
  have tr' := tr.mono (hall_good _)
  have ta := tg.mul_left sf
  have re : δ (reduced s (rho^k * v)) = δ (d • (f*v)) :=
    δ_congr (test_reduced tr' _) (ta.smul d)
      (he v (fun _ _ ↦ tg.smooth.contDiffAt))
  rw [show moment (flipKernel K s) k v = kernel K ((rho^k * v) ∘ quadFlips s) by
      simp [moment, flipKernel, Function.comp_def, rho, Complex.real_smul],
    eqn _ (test_flips tr' _), isolate tr, diff_reduced tr', re,
    dist_δ.smul d ta, smul_eq_mul]
  ring

theorem vanishes_d2 (s) : Vanishes (d2 s) := by
  refine lift_coeff h hc eqn s 2 (frac_d2 s) (fun _ ht ↦ d2_can ht s)
    2 (by norm_num) ?_
  intro v sv X hx h0
  have sp : Smooth (rho*v) := fun _ hy ↦ (smooth_rho _ hy).mul (sv _ hy)
  simp only [reduced, sq, mul_assoc, Pi.add_apply, Pi.mul_apply]
  rw [ddn_mul smooth_rho sp hx, dn_mul smooth_rho sp hx, dn_mul smooth_rho sv hx,
    dn_rho hx, Pi.mul_apply, rho_zero h0]
  ring

theorem vanishes_d1 (s) : Vanishes (d1 s) := by
  refine lift_coeff h hc eqn s 1 (frac_d1 s) (fun _ ht ↦ d1_can ht s)
    1 one_ne_zero ?_
  intro v sv X hx h0
  simp only [reduced, pow_one, Pi.add_apply, Pi.mul_apply]
  rw [dn_mul smooth_rho sv hx, dn_rho hx, rho_zero h0, vanishes_d2 h hc eqn s X hx h0]
  ring

theorem vanishes_d0 (s) : Vanishes (d0 s) := by
  refine lift_coeff h hc eqn s 0 (frac_d0 s) (fun _ ht ↦ d0_can ht s)
    1 one_ne_zero ?_
  intro v _ X hx h0
  simp [reduced, vanishes_d2 h hc eqn s X hx h0, vanishes_d1 h hc eqn s X hx h0]

theorem diff_zero (tf : Test good f) (s) : diff s f = 0 := by
  rw [diff_reduced tf]
  refine δ_zero (test_reduced tf s) fun X hx h0 ↦ ?_
  simp [reduced, vanishes_d2 h hc eqn s X hx h0,
    vanishes_d1 h hc eqn s X hx h0, vanishes_d0 h hc eqn s X hx h0]

end

theorem dist_totalDiff : DistOn good totalDiff := by
  refine distOn_sum fun s _ ↦
    (dist_diff s).pre (ortho_quadFlips s).equiv fun X hx ↦ ?_
  have hd : Good (quadFlips s X) := hx
  change Good X
  simpa using hd.mirror s

include h eqn in
/-- The axis comparison. If a multiple of total bulk minus axis occurs
on the good region as the kernel of an intertwining operator, it
vanishes there. -/
theorem kernel_zero : SameOn good (kernel K) 0 := by
  intro v tv
  rw [Pi.zero_apply, eqn _ tv]
  by_cases h0 : c = 0
  · rw [h0, zero_mul]
  · rw [totalDiff, Finset.sum_eq_zero (fun _ _ ↦
      diff_zero h h0 eqn (test_flips tv _) _), mul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Axis
