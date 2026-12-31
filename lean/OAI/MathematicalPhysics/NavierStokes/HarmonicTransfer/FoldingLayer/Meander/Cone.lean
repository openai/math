module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DiskBasic
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
public import OAI.Analysis.AsymptoticField.ScalarLine
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Proper


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Meander

open Analysis.AsymptoticField Meridian Meridian.Disk
open scoped FastNormed FastCol FastAv

variable [Scale]

/-! ## Some scalar calculus -/

open ScalarLine Long

lemma prim_av {f : 𝓡 → 𝓡} (hf : AvReg f) : AvReg (fun x => intervalIntegral 0 x f) :=
  AvReg.ci (.const limited_zero) .id (hf.comp AvReg.id.snd)

/-- Diffeomorphism of the line from an ordinary positive lower bound on the derivative. -/
lemma road_above {f d} (h : Line f d) (hd : ∀ x, Above (d x)) : Road f d where
  toLine := h
  pos x := (hd x).pos
  surj := (h.reg.invertible_of_deriv zero_lt_one fun x => by
    rw [(h.hd x).deriv]
    simpa using Arch.norm_le (hd x).fat).1.2

/-! ## Standard clamp -/

/-- An even bump equal to one through radius 1/2, zero from radius 1. -/
def bump := ccut 1

@[simp] lemma bump_neg (x) : bump (-x) = bump x := ccut_neg _ _

lemma bump_one {x} (hx : |x| ≤ 1/2) : bump x = 1 := ccut_eq_one zero_lt_one hx

lemma bump_off {x} (hx : 1 ≤ |x|) : bump x = 0 := ccut_eq_zero zero_lt_one hx

lemma bump_zero {x} (hx : 1 ≤ x) : bump x = 0 := bump_off (hx.trans (le_abs_self _))

lemma bump_nonneg (x) : 0 ≤ bump x := ccut_nonneg _ _
lemma bump_le (x) : bump x ≤ 1 := ccut_le_one _ _

@[fun_prop] lemma regular_bump : Regular bump := regular_ccut _

lemma av_bump : AvReg bump := by
  unfold bump ccut
  simp only [div_one]
  fun_prop (disch := simp)

/-- Smooth clamp with derivative in [0, 1]. -/
def clamp (x : 𝓡) := intervalIntegral 0 x bump

lemma line_clamp : Line clamp bump := prim_line regular_bump

lemma av_clamp : AvReg clamp := prim_av av_bump

@[simp] lemma clamp_zero : clamp 0 = 0 := intervalIntegral_same _ _

@[simp] lemma clamp_neg (x) : clamp (-x) = -clamp x := line_clamp.odd clamp_zero bump_neg x

lemma clamp_eq {x} (hx : |x| ≤ 1/2) : clamp x = x := by
  have i : (Icc (-(1/2) : 𝓡) (1/2)).OrdConnected := ordConnected_Icc
  have e : EqOn bump (fun _ => 1) (uIcc 0 x) := fun y hy =>
    bump_one (abs_le.mpr (i.uIcc_subset (by constructor <;> norm_num) (abs_le.mp hx) hy))
  rw [clamp, intervalIntegral_congr e, intervalIntegral_const]; simp

lemma clamp_mono : Monotone clamp := line_clamp.mono bump_nonneg

lemma half_le_clamp_one : 1/2 ≤ clamp 1 :=
  (clamp_eq (by norm_num)).symm.trans_le (clamp_mono (by norm_num))

lemma clamp_top {x} (hx : 1 ≤ x) : clamp x = clamp 1 := by
  obtain ⟨y, hy, e⟩ := line_clamp.mvt hx
  simpa [bump_zero hy.1, sub_eq_zero] using e

lemma clamp_le_one (x) : clamp x ≤ clamp 1 := by
  rcases le_total x 1 with h|h
  · exact clamp_mono h
  · exact (clamp_top h).le

lemma clamp_le {x} (hx : 0 ≤ x) : clamp x ≤ x := by
  obtain ⟨y, -, e⟩ := line_clamp.mvt hx
  simp only [clamp_zero, sub_zero] at e
  exact e.trans_le (mul_le_of_le_one_left hx (bump_le _))

/-! ## Charts -/

/-- Ordinary-scale smooth germ with specified signed area factor. -/
structure Chart (f : Plane → Plane) (x : Plane) (a : 𝓡) : Prop where
  av : AvRegAt f x
  jac_eq : Meridian.jac f x = a

namespace Chart

variable {f g : Plane → Plane} {x : Plane} {a b : 𝓡}

lemma limited (h : Chart f x a) : Limited (f x) := h.av.limited

lemma diff (h : Chart f x a) : DifferentiableAt 𝓡 f x := h.av.reg.diff

lemma id (hx : Limited x) : Chart (fun y => y) x 1 := ⟨.id hx, jac_id x⟩

lemma congJac (h : Chart f x a) (e : a = b) : Chart f x b := e ▸ h

lemma congr (h : Chart f x a) (e : g =ᶠ[aNhd x] f) : Chart g x a :=
  ⟨h.av.congr e, (jac_congr (e.filter_mono (nhds_le_aNhd _))).trans h.jac_eq⟩

lemma comp (hg : Chart g (f x) b) (hf : Chart f x a) :
    Chart (fun y => g (f y)) x (b*a) :=
  ⟨hg.av.comp hf.av, by rw [jac_comp hg.diff hf.diff, hg.jac_eq, hf.jac_eq]⟩

/-- To show an outer function is ordinary-smooth with prescribed area
factor, it suffices to pull back by a regular parametrization. -/
lemma descend (hf : Chart f x a) (ha : 1 ≼ₐ a)
    (hc : Chart (fun y => g (f y)) x (b*a)) :
    Chart g (f x) b := by
  have hg := Asymptotic.AvMapAt.descend_plane hf.av.map (hf.jac_eq.symm ▸ ha) hc.av
  refine ⟨hg, mul_right_cancel₀ (ne_zero_arch_unit ha) ?_⟩
  rw [← hc.jac_eq, jac_comp hg.reg.diff hf.diff, hf.jac_eq]

lemma add_left {p} (hp : Limited p) (hf : Chart f x a) :
    Chart (fun y => p + f y) x a :=
  ⟨(AvRegAt.const hp).add hf.av, by rw [← hf.jac_eq]; simp [Meridian.jac]⟩

lemma sub_right {p} (hf : Chart f x a) (hp : Limited p) :
    Chart (fun y => f y - p) x a :=
  ⟨hf.av.sub (AvRegAt.const hp), by rw [← hf.jac_eq]; simp [Meridian.jac, sub_eq_add_neg]⟩

lemma negId (hx : Limited x) : Chart (fun y => -y) x 1 :=
  ⟨by fun_prop, by rw [Meridian.jac, fderiv_fun_neg (f := fun y => y)]; simp [wedge]⟩

end Chart

lemma rsq_neighbor {x : Plane} (hx : Limited x) {b} (h : Above (b - rsq x)) :
    ∀ᶠ y in aNhd x, rsq y ≤ b :=
  (h.along (x := x) ((AvMapAt.const b).sub (Asymptotic.AvRegAt.rsq (AvRegAt.id hx)).map)).mono
    fun _ k => (sub_pos.mp k.pos).le

/-! ## Cones -/

open Function

/-- An injective homogeneous map of the plane, ordinary-regular with
Jacobian one at ordinary distance from the origin. -/
structure Cone (f : Plane → Plane) : Prop where
  inj : Injective f
  hom {r : 𝓡} : 0 ≤ r → ∀ x, f (r • x) = r • f x
  chart {x} : Fat (rad x) → Chart f x 1

namespace Cone

/-! ### Squared polar coordinates -/

/-- Squared-radius/angle parametrization, with constant Jacobian at positive squared radius. -/
def spin (p : Plane) : Plane := csqrt p.1 • circ p.2

lemma spin_chart {p : Plane} (hp : Limited p) (hf : Fat p.1) : Chart spin p cpi := by
  refine ⟨?_, ?_⟩
  · exact (((AvRegAt.id hp).fst.csqrt hf.pos hf.unit).smul
      (Asymptotic.AvRegAt.circ (AvRegAt.id hp).snd))
  have e (v : Plane) :=
    ((HasRegularDerivAlongAt.id (x := p) (v := v)).fst.csqrt hf.pos).smul
      (Asymptotic.CDAt.circ HasRegularDerivAlongAt.id.snd)
  rw [Meridian.jac, ← dirDerivWithin_univ, ← dirDerivWithin_univ]
  unfold spin
  rw [(e _).eqn, (e _).eqn]
  simp [wedge_perp]
  field_simp [(csqrt_pos.mpr hf.pos).ne']

lemma spin_rsq {r} (hr : 0 ≤ r) (t) : rsq (spin (r, t)) = r := by simp [spin, sq_csqrt hr]

lemma spin_onto (x) : ∃ t ∈ Icc 0 1, spin (rsq x, t) = x := polar x

lemma spin_eq {R S} (hr : 0 ≤ R) (hs : 0 ≤ S) (t u) :
    spin (R, t) = spin (S, u) ↔ (R = 0 ∧ S = 0) ∨ (R = S ∧ circ t = circ u) := by
  constructor
  · intro e
    have a := congrArg rsq e
    rw [spin_rsq hr, spin_rsq hs] at a
    subst S
    rcases hr.eq_or_lt with rfl | l
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, smul_right_injective _ (csqrt_pos.mpr l).ne' e⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, e⟩)
    · simp [spin]
    · simp [spin, e]

/-! ### A cone acts by a circle map and a radial stretch -/

/-- Orbit around the input circle; angle is measured in turns. -/
def orbit (f : Plane → Plane) (t : 𝓡) := f (circ t)
/-- Forced angular speed. -/
def speed (f : Plane → Plane) (t : 𝓡) := (rsq (orbit f t))⁻¹

variable {f : Plane → Plane} (h : Cone f)
include h

lemma circ_chart (t) : Chart f (circ t) 1 := h.chart (by rw [rad_circ]; exact fat_one)

lemma av_orbit (t) : AvRegAt (orbit f) t := (h.circ_chart t).av.comp (avAt_circ t)

lemma euler {x} (hx : Fat (rad x)) : fderiv 𝓡 f x x = f x := by
  have d : HasDerivAt (fun r : 𝓡 => r • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : 𝓡)).smul_const x
  have df := (h.chart hx).diff.hasFDerivAt.comp_hasDerivAt_of_eq 1 d (one_smul _ x).symm
  exact df.unique (by
    simpa only [one_smul, comp_def] using
      ((hasDerivAt_id' (1 : 𝓡)).smul_const (f x)).congr_of_eventuallyEq
        ((lt_mem_nhds zero_lt_one).mono fun r hr => h.hom hr.le x))

lemma regular_orbit : Regular (orbit f) := by
  have hf : RegularOn f (range circ) :=
    regularOn_of_av (by rintro _ ⟨t, rfl⟩; exact (avAt_circ t).limited)
      (by rintro _ ⟨t, rfl⟩; exact (h.circ_chart t).av)
  exact hf.comp regular_circ fun t _ => mem_range_self t

/-- The area condition forces the angular velocity. -/
lemma orbit_spin (t) : wedge (orbit f t) (deriv (orbit f) t) = 2 * cpi := by
  have d := (h.circ_chart t).diff.hasFDerivAt.comp_hasDerivAt t
    (avAt_circ t).reg.diff.hasDerivAt
  change wedge (f (circ t)) (deriv (f ∘ circ) t) = _
  rw [d.deriv, ← h.euler (by rw [rad_circ]; exact fat_one), wedge_fderiv,
    (h.circ_chart t).jac_eq, deriv_circ]
  simp [wedge_perp]

lemma fat_orbit (t) : Fat (rad (orbit f t)) := by
  have d : Limited (deriv (orbit f) t) := (h.av_orbit t).map.fderiv limited_one
  refine ⟨?_, ?_, ?_⟩ <;> ptrop [h.orbit_spin t, d, (h.av_orbit t).limited]

lemma regular_speed : Regular (speed f) :=
  (Asymptotic.RegOn.rsq h.regular_orbit).inv fun t _ => by ptrop [(h.fat_orbit t).unit]

lemma av_speed : AvReg (speed f) :=
  fun t _ => (Asymptotic.AvRegAt.rsq (h.av_orbit t)).inv (by ptrop [(h.fat_orbit t).unit])

lemma fat_speed (t) : Fat (speed f t) := by
  rw [speed, ← sq_rad]; exact ((h.fat_orbit t).pow 2).inv

/-- Lift of the angular map; use the prescribed derivative and some initial value. -/
def angle (f : Plane → Plane) (t : 𝓡) :=
  (polar (orbit f 0)).choose + intervalIntegral 0 t (speed f)

lemma av_angle : AvReg (angle f) := by
  refine (AvReg.const ?_).add (prim_av h.av_speed)
  actrop [(polar (orbit f 0)).choose_spec.1.1, (polar (orbit f 0)).choose_spec.1.2]

lemma road_angle : Road (angle f) (speed f) := by
  have p := prim_line h.regular_speed
  exact road_above ⟨(RegularOn.const _).add p.reg, fun t => (p.hd t).const_add _⟩
    fun t => ⟨(h.fat_speed t).pos, (h.fat_speed t).unit⟩

/-- The lift has the correct values, by differentiating a cosine of the discrepancy. -/
lemma polar_angle (t) : rad (orbit f t) • circ (angle f t) = orbit f t := by
  let g (s) := Meridian.dot (orbit f s) (circ (angle f s)) / rad (orbit f s)
  have nr s := (h.fat_orbit s).ne
  have nz s := rad_eq_zero.not.mp (nr s)
  have hg : Regular g :=
    (Asymptotic.RegOn.dot_plane h.regular_orbit (Asymptotic.RegOn.circ h.road_angle.reg)).div
      (Asymptotic.RegOn.rad h.regular_orbit (fun s _ => nz s)) (fun s _ => nr s)
  have hd s : deriv g s = 0 := by
    have o : HasRegularDerivAlongAt s 1 (orbit f) (deriv (orbit f) s) :=
      ⟨h.regular_orbit.regAt univ_mem, dirDerivWithin_univ ..⟩
    have a : HasRegularDerivAlongAt s 1 (angle f) (speed f s) :=
      ⟨h.road_angle.reg.atPoint, congrFun h.road_angle.dirDerivWithin_one s⟩
    unfold g
    rw [← fderiv_apply_one_eq_deriv, ← dirDerivWithin_univ,
      ((Asymptotic.CDAt.dot_plane o (Asymptotic.CDAt.circ a)).div
        (Asymptotic.CDAt.rad o (nz s)) (nr s)).eqn, speed,
      ← h.orbit_spin s, dot_smul_right, ← sq_rad]
    field_simp [nr]
    rw [sq_rad]
    simp only [perp, Meridian.dot, wedge, rsq]
    ring
  have e0 : rad (orbit f 0) • circ (angle f 0) = orbit f 0 := by
    rw [angle, intervalIntegral_same, add_zero]
    exact (polar (orbit f 0)).choose_spec.2
  have e : g t = 1 := by
    rw [hg.ni.onSet.eq_of_deriv_zero (a := 0) (fun s _ =>
      (hg.atPoint.diff.hasDerivAt.congr_deriv (hd s)).hasDerivWithinAt)]
    unfold g
    nth_rw 1 [← e0]
    rw [dot_smul_left, dot_self, rsq_circ, mul_one, div_self (nr _)]
  have ed := (div_eq_one_iff_eq (nr t)).mp e
  symm
  rw [← sub_eq_zero, ← rsq_eq_zero, rsq_sub, dot_smul_right, ed,
    rsq_smul, rsq_circ, ← sq_rad]
  ring

/-- The cone in mixed coordinates (input angle, output squared radius). -/
lemma through {R} (hr : 0 ≤ R) (t) :
    f (spin (speed f t * R, t)) = spin (R, angle f t) := by
  rw [spin, spin, h.hom (csqrt_nonneg _)]
  change _ • orbit f t = _
  conv_lhs => rhs; rw [← h.polar_angle t]
  rw [smul_smul]
  congr 1
  rw [← sq_eq_sq₀ (mul_nonneg (csqrt_nonneg _) (rad_nonneg _)) (csqrt_nonneg _),
    mul_pow, sq_csqrt (mul_nonneg (h.fat_speed t).pos.le hr), sq_csqrt hr,
    speed, ← sq_rad]
  field_simp [(h.fat_orbit t).ne]

lemma polar_unique {t u} :
    circ (angle f t) = circ (angle f u) ↔ circ t = circ u := by
  calc
    _ ↔ spin (1, angle f t) = spin (1, angle f u) := by simp [spin]
    _ ↔ _ := by
      rw [← h.through zero_le_one, ← h.through zero_le_one, mul_one, mul_one, h.inj.eq_iff,
        spin_eq (h.fat_speed t).pos.le (h.fat_speed u).pos.le,
        or_iff_right (fun k => (h.fat_speed t).ne k.1), and_iff_right_iff_imp]
      intro c; simp [speed, orbit, c]

/-- The angle map lifts to a degree-one increasing diffeomorphism. -/
lemma turnLift : TurnLift (angle f) where
  reg := h.road_angle.reg
  pos t := (h.road_angle.hd t).deriv.symm ▸ (h.fat_speed t).pos
  step t := by
    -- An order isomorphism preserving equality mod 1 takes the
    -- first return (one turn) to the first return.
    have step {x y : 𝓡} (l : x < y) (e : circ y = circ x) : x + 1 ≤ y := by
      have := (cInt_succ_le_iff (zero_mem _) (circ_eq.mp e)).mpr (sub_pos.mpr l)
      linarith only [this]
    have s := h.road_angle.strict
    apply le_antisymm _ (step (s (lt_add_one t)) (h.polar_unique.mpr (circ_add_one t)))
    obtain ⟨u, e⟩ := h.road_angle.surj (angle f t + 1)
    rw [← e, s.le_iff_le]
    refine step (s.lt_iff_lt.mp ?_) (h.polar_unique.mp ?_) <;> simp [e]

lemma bij : Bijective f := by
  refine ⟨h.inj, ?_⟩
  intro x
  obtain ⟨t, -, e⟩ := spin_onto x
  obtain ⟨s, rfl⟩ := h.road_angle.surj t
  exact ⟨_, (h.through (rsq_nonneg x) s).trans e⟩

lemma speed_min : ∃ a, Fat a ∧ a ≤ 1 ∧ ∀ t, a ≤ speed f t := by
  obtain ⟨s, -, hs⟩ := kSet_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    h.regular_speed.ni.onSet
  refine ⟨_, fat_one.min (h.fat_speed s), min_le_left .., ?_⟩
  intro t
  obtain ⟨u, hu, e⟩ := exists_circ (rsq_circ t)
  have : speed f u = speed f t := by unfold speed orbit; rw [e]
  exact (min_le_right ..).trans ((hs hu).trans_eq this)

lemma size (x) : rad (f x) ≼ₐ rad x ∧ rad x ≼ₐ rad (f x) := by
  obtain ⟨t, -, ht⟩ := polar x
  have e : f x = rad x • orbit f t :=
    (congrArg f ht.symm).trans (h.hom (rad_nonneg x) _)
  rw [e, rad_smul]
  constructor <;> ctrop [(h.fat_orbit t).2]

end Cone

/-! ## Cone smoothing by generating function

Using angle and squared radius as canonically paired variables, our
function is
`t*R + (angle t - t)*b R`, where t is input angle, R is output squared
radius. Derivative in R gives output angle, derivative in t gives
input squared radius. For the mixed derivative to stay positive we
need tight control on the derivative of our smoothing function b.
-/

namespace Cone

/-- Choose a small but fat margin, based on the minimum angular speed. -/
structure Margin (f : Plane → Plane) (d : 𝓡) : Prop extends Cone f where
  fat : Fat d
  half : d ≤ 1/2
  bound (t) : d*2 ≤ speed f t

lemma margin {f} (h : Cone f) : ∃ d, Margin f d := by
  obtain ⟨a, ha, ha', hl⟩ := h.speed_min
  exact ⟨_, h, ha.div fat_two, by linarith, fun t => by linarith [hl t]⟩

def w (d : 𝓡) := (1+d)/d

/-- Smoothing profile: zero near zero, identity on the outside.
A difference of two clamps lets us tune this with derivative between
zero and one plus the margin. -/
def b (d R : 𝓡) := R + d * (clamp R - clamp (R * w d))
def b' (d R : 𝓡) := 1 + d * bump R - (1+d) * bump (R * w d)

/-- Prescription for input squared radius. -/
def rin (f : Plane → Plane) (d t R : 𝓡) := R + (speed f t - 1) * b d R
/-- Prescription for output angle. -/
def tout (f : Plane → Plane) (d R t : 𝓡) := t + (angle f t - t) * b' d R
/-- Mixed derivative of the generating function. -/
def mixed (f : Plane → Plane) (d t R : 𝓡) := 1 + (speed f t - 1) * b' d R

namespace Margin

variable {f d} (h : Margin f d)
include h

lemma w_fat : Fat (w d) := (fat_one.add h.fat).div h.fat

lemma w_ge : 2 ≤ w d := (le_div_iff₀ h.fat.pos).mpr (by linarith [h.half])

lemma av_b : AvReg (b d) :=
  AvReg.id.add ((AvReg.const h.fat.limited).mul
    (av_clamp.sub (av_clamp.comp (AvReg.id.mul (AvReg.const h.w_fat.limited)))))

lemma av_b' : AvReg (b' d) := by
  have hb := av_bump
  have h₁ := h.w_fat.limited
  have h₂ := h.fat.limited
  unfold b'
  fun_prop (disch := actrop [h₁, h₂])

lemma deriv_b (R) : HasDerivAt (b d) (b' d R) R := by
  have hd := (line_clamp.hd _).comp R ((hasDerivAt_id' R).mul_const (w d))
  convert! (hasDerivAt_id' R).add (((line_clamp.hd R).sub hd).const_mul d) using 1
  unfold b' w
  field_simp [h.fat.ne]
  ring

lemma b'_nonneg (R) : 0 ≤ b' d R := by
  unfold b'
  rcases le_total |R| (1/2) with u | l
  · rw [bump_one u, mul_one]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (by ctrop [h.fat.pos]) (bump_le _))
  · have g : 1 ≤ |R * w d| := by
      rw [abs_mul, abs_of_pos h.w_fat.pos]
      nlinarith only [l, h.w_ge]
    rw [bump_off g, mul_zero, sub_zero]
    exact add_nonneg zero_le_one (mul_nonneg h.fat.pos.le (bump_nonneg _))

lemma b'_upper (R) : b' d R ≤ 1+d := by
  unfold b'
  linear_combination
    (mul_nonneg (add_nonneg zero_le_one h.fat.pos.le) (bump_nonneg (R*w d))) +
    (mul_le_of_le_one_right h.fat.pos.le (bump_le R))

/-- Strict and ordinary-scale twist, making both prescriptions monotone
and invertible. -/
lemma mixed_fat (t R) : Fat (mixed f d t R) := by
  unfold mixed
  refine h.fat.mono (by
    actrop [h.b'_upper R, h.b'_nonneg R, (h.fat_speed t).limited, h.fat.limited]) ?_
  have p : 0 ≤ 1 - d*2 := by linarith [h.half]
  linear_combination
    mul_le_mul_of_nonneg_right (h.bound t) (h.b'_nonneg R) +
    mul_le_mul_of_nonneg_left (h.b'_upper R) p + 2 * sq_nonneg d

lemma deriv_tout (t R) : HasDerivAt (tout f d R) (mixed f d t R) t :=
  (hasDerivAt_id' t).add (((h.road_angle.hd t).sub (hasDerivAt_id' t)).mul_const _)

lemma turn (R) : TurnLift (tout f d R) where
  reg := RegularOn.id.add ((h.road_angle.reg.sub .id).mul (.const _))
  step t := by unfold tout; rw [h.turnLift.step]; ring
  pos t := by rw [(h.deriv_tout t R).deriv]; exact (h.mixed_fat t R).pos

lemma outer (t) {R} (hR : 1 ≤ R) :
    rin f d t R = speed f t * R ∧ tout f d R t = angle f t := by
  have g := one_le_mul_of_one_le_of_one_le hR (one_le_two.trans h.w_ge)
  unfold rin tout b b'
  rw [clamp_top hR, clamp_top g, bump_zero hR, bump_zero g]
  constructor <;> ring

lemma inner (t) {R} (hR : 0 ≤ R) (hl : R ≤ 1/2 / w d) :
    rin f d t R = R ∧ tout f d R t = t := by
  have a : R * w d ≤ 1 / 2 := (le_div_iff₀ h.w_fat.pos).mp hl
  have u : |R| ≤ 1 / 2 := by
    rw [abs_of_nonneg hR]
    exact (le_mul_of_one_le_right hR (one_le_two.trans h.w_ge)).trans a
  have v : |R*w d| ≤ 1 / 2 := by rwa [abs_of_nonneg (mul_nonneg hR h.w_fat.pos.le)]
  have z : b d R = 0 := by
    rw [b, clamp_eq u, clamp_eq v, w]
    field_simp [h.fat.ne]; ring
  exact ⟨by rw [rin, z, mul_zero, add_zero], by rw [tout, b', bump_one u, bump_one v]; ring⟩

omit h in
lemma rin_zero (t) : rin f d t 0 = 0 := by simp [rin, b]

lemma road (t) : Road (rin f d t) (mixed f d t) := by
  refine road_above ⟨?_, ?_⟩ fun R => ⟨(h.mixed_fat t R).pos, (h.mixed_fat t R).unit⟩
  · have c := line_clamp.reg
    unfold rin b
    fun_prop
  · exact fun R => (hasDerivAt_id' R).add ((h.deriv_b R).const_mul _)

lemma scale (t R) : ∃ a, Fat a ∧ rin f d t R = a*R := by
  obtain ⟨z, -, e⟩ := (h.road t).mvt' 0 R
  exact ⟨_, h.mixed_fat t z, by simpa [rin_zero] using e⟩

lemma fat_rin (t R) : Fat (rin f d t R) ↔ Fat R := by
  obtain ⟨a, ha, e⟩ := h.scale t R
  rw [e]
  exact ⟨fun z => by simpa [ha.ne] using ha.inv.mul z, ha.mul⟩

lemma nonneg (t R) : 0 ≤ rin f d t R ↔ 0 ≤ R := by
  simpa [rin_zero] using (h.road t).strict.le_iff_le (a := 0) (b := R)

end Margin

/-! ### Passing to the plane

Now parametrize *both* planes, on the left and right of the
transformation, by (R, t): output squared radius, input angle.
Both parametrizations cover, with the same ambiguities; matching
up therefore defines a bijection. And, away from zero, they have
matching (strictly positive) Jacobians.
-/

/-- Input point. -/
def left (f d) (p : Plane) := spin (rin f d p.2 p.1, p.2)
/-- Output point. -/
def right (f d) (p : Plane) := spin (p.1, tout f d p.1 p.2)

namespace Margin

variable {f d} (h : Margin f d)
include h

lemma left_onto (x) : ∃ R ≥ 0, ∃ t ∈ Icc 0 1, left f d (R, t) = x := by
  obtain ⟨t, ht, e⟩ := spin_onto x
  obtain ⟨R, r⟩ := (h.road t).surj (rsq x)
  exact ⟨_, (h.nonneg t R).mp (r.symm ▸ rsq_nonneg x), t, ht, by simpa [left, r]⟩

lemma right_onto (x) : ∃ t, right f d (rsq x, t) = x := by
  obtain ⟨u, -, e⟩ := spin_onto x
  obtain ⟨t, rfl⟩ := (h.turn (rsq x)).onto u
  exact ⟨_, e⟩

omit h in
lemma turn_circ {F} (g : TurnLift F) {t u} :
    circ (F t) = circ (F u) ↔ circ t = circ u := by
  rw [circ_eq, circ_eq]
  constructor <;> intro k <;> have e := g.add u k
  · rw [add_sub_cancel] at e
    rwa [← g.road.strict.injective e, add_sub_cancel_left]
  · rw [add_sub_cancel] at e
    rwa [e, add_sub_cancel_left]

lemma compatible {R S} (hr : 0 ≤ R) (hs : 0 ≤ S) (t u) :
    left f d (R, t) = left f d (S, u) ↔ right f d (R, t) = right f d (S, u) := by
  have z (v W) : rin f d v W = 0 ↔ W = 0 := by
    simpa [rin_zero] using (h.road v).strict.injective.eq_iff (a := W) (b := 0)
  rw [left, left, spin_eq ((h.nonneg ..).mpr hr) ((h.nonneg ..).mpr hs), z, z,
    right, right, spin_eq hr hs]
  refine or_congr Iff.rfl (Iff.trans (b := R = S ∧ circ t = circ u) ?_ ?_)
  · refine and_congr_left fun c => ?_
    rw [show rin f d t = rin f d u by unfold rin speed orbit; rw [c]]
    exact (h.road u).strict.injective.eq_iff
  · refine and_congr_right fun e => ?_
    subst S
    exact (turn_circ (h.turn R)).symm

lemma realize : ∃ F : Plane → Plane, ∀ R ≥ 0, ∀ t, F (left f d (R, t)) = right f d (R, t) := by
  choose R hR t _ e using h.left_onto
  exact ⟨fun x => right f d (R x, t x), fun _ hr _ =>
    (h.compatible (hR _) hr ..).mp (e _)⟩

lemma left_chart {p : Plane} (hp : Limited p) (hf : Fat p.1) :
    Chart (left f d) p (cpi * mixed f d p.2 p.1) := by
  let r (p : Plane) := rin f d p.2 p.1
  have av : AvRegAt r p :=
    (AvReg.id.fst.add (((h.av_speed.comp AvReg.id.snd).sub (.const limited_one)).mul
      (h.av_b.comp AvReg.id.fst))) hp
  have e : Chart (fun p => (r p, p.2)) p (mixed f d p.2 p.1) :=
    ⟨av.prod (AvRegAt.id hp).snd, by
      rw [Meridian.jac, (av.reg.diff.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
      simpa [wedge, dirDerivWithin_univ] using
        (hasDerivAt_dirDerivWithin_left av.reg.diff).unique ((h.road p.2).hd p.1)⟩
  exact (spin_chart e.limited ((h.fat_rin ..).mpr hf)).comp (f := fun p => (r p, p.2)) e

lemma right_chart {p : Plane} (hp : Limited p) (hf : Fat p.1) :
    Chart (right f d) p (cpi * mixed f d p.2 p.1) := by
  let t (p : Plane) := tout f d p.1 p.2
  have av : AvRegAt t p :=
    (AvReg.id.snd.add (((h.av_angle.sub AvReg.id).comp AvReg.id.snd).mul
      (h.av_b'.comp AvReg.id.fst))) hp
  have e : Chart (fun p => (p.1, t p)) p (mixed f d p.2 p.1) :=
    ⟨(AvRegAt.id hp).fst.prod av, by
      rw [Meridian.jac, (hasFDerivAt_fst.prodMk av.reg.diff.hasFDerivAt).fderiv]
      simpa [wedge, dirDerivWithin_univ] using
        (hasDerivAt_dirDerivWithin_right av.reg.diff).unique (h.deriv_tout p.2 p.1)⟩
  exact (spin_chart e.limited hf).comp (f := fun p => (p.1, t p)) e

variable {F : Plane → Plane}
  (impl : ∀ R ≥ 0, ∀ t, F (left f d (R, t)) = right f d (R, t))
include impl

lemma bij : Bijective F := by
  constructor
  · intro x y e
    obtain ⟨R, hR, t, -, rfl⟩ := h.left_onto x
    obtain ⟨S, hS, u, -, rfl⟩ := h.left_onto y
    rwa [impl R hR, impl S hS, ← h.compatible hR hS] at e
  · intro y
    obtain ⟨t, e⟩ := h.right_onto y
    exact ⟨_, (impl _ (rsq_nonneg y) t).trans e⟩

lemma outside {x} (hx : 1 ≤ rad (f x)) : F x = f x := by
  let R := rsq (f x)
  have a : 0 ≤ R := rsq_nonneg _
  have r : 1 ≤ R := by unfold R; rw [← sq_rad]; exact one_le_pow₀ hx
  obtain ⟨t, e⟩ := h.right_onto (f x)
  suffices left f d (R, t) = x by rw [← this, impl _ a, this]; exact e
  refine h.inj ((show f (left f d (R, t)) = right f d (R, t) from ?_).trans e)
  rw [left, right, (h.outer t r).1, (h.outer t r).2]
  exact h.through a t

lemma inside {x} (hx : rsq x ≤ 1/2 / w d) : F x = x := by
  obtain ⟨t, -, e⟩ := spin_onto x
  obtain ⟨a, b⟩ := h.inner t (rsq_nonneg x) hx
  simpa only [left, right, a, b, e] using impl _ (rsq_nonneg x) t

lemma impl_chart {x} (hx : Limited x) : Chart F x 1 := by
  let r := 1/2 / w d
  have hr : Fat r := (fat_one.div fat_two).div h.w_fat
  have hl := (Asymptotic.AvRegAt.rsq (AvRegAt.id hx)).limited
  have half := hr.div fat_two
  rcases le_total (rsq x) (r/2) with l | l
  · -- Identity near the center.
    have low : Above (r/2) := ⟨half.pos, half.unit⟩
    have gap : Above (r - rsq x) := low.mono (by linarith only [l])
    exact (Chart.id hx).congr ((rsq_neighbor hx gap).mono fun _ => h.inside impl)
  -- Ordinary radius: descend from mixed coordinates.
  obtain ⟨R, hR, t, ht, e⟩ := h.left_onto x
  have ex : rin f d t R = rsq x := by rw [← e, left, spin_rsq ((h.nonneg t R).mpr hR)]
  have rf : Fat R := by
    rw [← h.fat_rin t, ex]
    exact half.mono hl l
  have p : Limited (R, t) := rf.limited.prod (by actrop [ht.1, ht.2])
  rw [← e]
  refine (h.left_chart p rf).descend ?_ ?_
  · ptrop [(h.mixed_fat t R).unit]
  rw [one_mul]
  refine (h.right_chart p rf).congr ?_
  exact ((AvRegAt.id p).fst.tendsto.eventually rf.eventually).mono
    fun q hq => impl _ hq.pos.le q.2

lemma impl_size (x) : rad (F x) ≼ₐ rad x ∧ rad x ≼ₐ rad (F x) := by
  obtain ⟨R, hR, t, -, rfl⟩ := h.left_onto x
  rw [impl R hR t, left, right]
  obtain ⟨a, ha, e⟩ := h.scale t R
  constructor <;> ptrop [spin_rsq ((h.nonneg t R).mpr hR) t,
    spin_rsq hR (tout f d R t), e, ha.2]

end Margin

/-- Area-preserving rounding. Smoothness and unit Jacobian are specified
in the ordinary sense on limited points; bijectivity, two-sided radial size
control and agreement with the original outside the unit disk (in output)
are global. -/
structure Round (f F : Plane → Plane) : Prop where
  bij : Bijective F
  chart {x} : Limited x → Chart F x 1
  size (x) : rad (F x) ≼ₐ rad x ∧ rad x ≼ₐ rad (F x)
  outside {x} : 1 ≤ rad (f x) → F x = f x

/-- A cone can be rounded off at its tip. -/
lemma round {f} (h : Cone f) : ∃ F, Round f F := by
  obtain ⟨d, m⟩ := h.margin
  obtain ⟨F, i⟩ := m.realize
  exact ⟨_, m.bij i, m.impl_chart i, m.impl_size i, m.outside i⟩

end Cone
end HarmonicTransfer.FoldingLayer.Meander

end

end OAI.MathematicalPhysics.NavierStokes
