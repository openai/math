module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Plane
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Density

open Filter Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

section
variable (ρ : Plane → 𝓡) (x : Plane)

/-- Circle average. -/
def avg := intervalIntegral 0 1 fun t => ρ (rot t x)

/-- Disk average. -/
def diskAvg := intervalIntegral 0 1 fun t => 2 * t * avg ρ (t • x)

/-- A moment; angular derivative is the original minus the average. -/
def moment := intervalIntegral 0 1 fun t => (t - 1 / 2) * ρ (rot t x)

/-- Angular increment in density-flattening coordinates. -/
def phase := moment ρ x / avg ρ x

/-- Radial multiplier in density-flattening coordinates. -/
def factor := csqrt (diskAvg ρ x)

/-- Flatten a density on the plane by an explicit polar construction. -/
def map := factor ρ x • rot (phase ρ x) x

end

/-!
## Circle and disk averages

The basic linear quantities in the flattening. We use the disk average in
the sense of iterated polar coordinates (only interval integrals are needed).
-/

section
variable {ρ σ : Plane → 𝓡} (hρ : Regular ρ) (x : Plane)

section
variable {f g : 𝓡 → 𝓡} {a b : 𝓡}

private lemma intervalIntegral_join (hf : NearlyInternal f) (a b c : 𝓡) :
    intervalIntegral a b f + intervalIntegral b c f = intervalIntegral a c f :=
  intervalIntegral_add_adjacent hf.onSet hf.onSet

private lemma intervalIntegral_split (hf : NearlyInternal f)
    (hg : NearlyInternal g) {k : 𝓡 → 𝓡} (he : ∀ t, k t = f t + g t) :
    intervalIntegral a b k = intervalIntegral a b f + intervalIntegral a b g :=
  (intervalIntegral_congr fun _ _ => he _).trans
    (intervalIntegral_add hf.onSet hg.onSet)

private lemma intervalIntegral_primitive (hf : NearlyInternal f) (hd : ∀ t, HasDerivAt f (g t) t) :
    intervalIntegral a b g = f b - f a :=
  intervalIntegral_eq_sub hf.onSet fun t _ => (hd t).hasDerivWithinAt

lemma intervalIntegral_weight (r : 𝓡) : intervalIntegral 0 1 (fun t => 2 * t * r) = r := by
  rw [intervalIntegral_primitive (f := fun t => t ^ 2 * r) (by fun_prop)]
  · simp
  · intro t
    simpa using ((hasDerivAt_id' t).pow 2).mul_const r

private lemma intervalIntegral_center (r : 𝓡) :
    intervalIntegral 0 1 (fun t => (t - 1 / 2) * r) = 0 := by
  have e : intervalIntegral 0 1 (fun t => (t - 1 / 2) * r) =
      intervalIntegral 0 1 (fun t => 2 * t * (r / 2)) + intervalIntegral 0 1 (fun _ => -(r / 2)) :=
    intervalIntegral_split (by fun_prop) (NearlyInternalOn.const _) (fun t => by ring)
  rw [e, intervalIntegral_weight]
  simp

end

section
include hρ

lemma regular_avg : Regular (avg ρ) := RegularOn.intervalIntegral_const_open (by fun_prop) isOpen_univ

lemma regular_moment : Regular (moment ρ) :=
    RegularOn.intervalIntegral_const_open (by fun_prop) isOpen_univ

lemma regular_diskAvg : Regular (diskAvg ρ) := by
  have := regular_avg hρ
  exact RegularOn.intervalIntegral_const_open (by fun_prop) isOpen_univ

lemma ni_orbit : NearlyInternal (fun t => ρ (rot t x)) :=
  (hρ.after (by fun_prop)).ni

lemma ni_ray : NearlyInternal (fun t => 2 * t * avg ρ (t • x)) :=
  NearlyInternalOn.mul (by fun_prop) ((regular_avg hρ).ni.after (by fun_prop))

end

lemma avg_congr {x} (h : ∀ y, rsq y = rsq x → ρ y = σ y) :
    avg ρ x = avg σ x := intervalIntegral_congr fun _ _ => h _ (rsq_rot ..)

lemma moment_congr {x} (h : ∀ y, rsq y = rsq x → ρ y = σ y) :
    moment ρ x = moment σ x := intervalIntegral_congr fun _ _ => by rw [h _ (rsq_rot ..)]

lemma rsq_smul_le {t : 𝓡} (ht : t ∈ uIcc 0 1) : rsq (t • x) ≤ rsq x := by
  rw [uIcc_of_le zero_le_one] at ht
  rw [rsq_smul]
  exact mul_le_of_le_one_left (rsq_nonneg _) (pow_le_one₀ ht.1 ht.2)

lemma diskAvg_congr {x} (h : ∀ y, rsq y ≤ rsq x → ρ y = σ y) :
    diskAvg ρ x = diskAvg σ x :=
  intervalIntegral_congr fun _ ht => by rw [avg_congr fun _ he => h _
    (he.trans_le (rsq_smul_le x ht))]

@[simp] lemma avg_const (c : 𝓡) : avg (fun _ => c) x = c := by simp [avg]

@[simp] lemma diskAvg_const (c : 𝓡) : diskAvg (fun _ => c) x = c := by
  simp [diskAvg, intervalIntegral_weight]

lemma diskAvg_add (hρ : Regular ρ) (hσ : Regular σ) :
    diskAvg (fun y => ρ y + σ y) x = diskAvg ρ x + diskAvg σ x :=
  intervalIntegral_split (ni_ray hρ x) (ni_ray hσ x) fun t => by
    rw [← mul_add]
    exact congrArg _ (intervalIntegral_split (ni_orbit hρ _) (ni_orbit hσ _) (fun _ => rfl))

include hρ

lemma diskAvg_mul (c : 𝓡) :
    diskAvg (fun y => c * ρ y) x = c * diskAvg ρ x := by
  have e y : avg (fun y => c * ρ y) y = c * avg ρ y :=
    intervalIntegral_const_mul (ni_orbit hρ y).onSet c
  unfold diskAvg
  rw [← intervalIntegral_const_mul (ni_ray hρ x).onSet]
  exact intervalIntegral_congr (fun _ _ => by rw [e, mul_left_comm])

lemma diskAvg_scale (s : 𝓡) :
    s ^ 2 * diskAvg ρ (s • x) = intervalIntegral 0 s (fun r => 2 * r * avg ρ (r • x)) := by
  rw [intervalIntegral_unit (ni_ray hρ x).onSet, sub_zero, smul_eq_mul]
  rw [sq, mul_assoc]
  congr 1
  unfold diskAvg
  rw [← intervalIntegral_const_mul (ni_ray hρ _).onSet]
  exact intervalIntegral_congr (fun _ _ => by rw [zero_add, smul_smul]; ring)

omit hρ in
lemma avg_rot {x} (hc : NearlyInternal (fun t => ρ (rot t x))) (s : 𝓡) :
    avg ρ (rot s x) = avg ρ x := by
  have hp : Function.Periodic (fun t => ρ (rot t x)) 1 :=
    fun t => by simp only [rot, circ_add_one]
  unfold avg
  simpa only [add_comm s, rot_add] using intervalIntegral_shift_period hc hp s

lemma diskAvg_rot (s : 𝓡) : diskAvg ρ (rot s x) = diskAvg ρ x :=
  intervalIntegral_congr (fun _ _ => by rw [← rot_smul, avg_rot (ni_orbit hρ _)])

omit hρ

/-- In particular the moment differentiates angularly to ρ minus its average. -/
lemma moment_rot {x} (hc : NearlyInternal (fun t => ρ (rot t x))) (s : 𝓡) :
    moment ρ (rot s x) + s * avg ρ x =
      moment ρ x + intervalIntegral 0 s (fun t => ρ (rot t x)) := by
  let f t := ρ (rot t x)
  have hf : NearlyInternal f := hc
  have e t : f (1 + t) = f t := by unfold f rot; rw [add_comm, circ_add_one]
  let g t := (t - 1 / 2) * f t
  have hg : NearlyInternal g := by fun_prop
  have shift (r b : 𝓡) : intervalIntegral r (r + b) g =
    intervalIntegral 0 b (fun t => g (r + t)) := by
    rw [intervalIntegral_comp_add_left hg.onSet, add_zero]
  have h1 : intervalIntegral 1 (1 + s) g = intervalIntegral 0 s g + intervalIntegral 0 s f := by
    rw [shift]
    exact intervalIntegral_split hg hf (fun t => by unfold g; rw [e]; ring)
  have h2 : intervalIntegral s (1 + s) g = moment ρ (rot s x) + s * avg ρ x := by
    have hs : NearlyInternal (fun t => ρ (rot t (rot s x))) := by
      simp only [← rot_add]
      exact hf.after (by fun_prop)
    rw [add_comm 1, shift, ← avg_rot hc s, avg, ← intervalIntegral_const_mul hs.onSet, moment]
    refine intervalIntegral_split
      (NearlyInternalOn.mul (by fun_prop) hs) (NearlyInternalOn.mul (by fun_prop) hs) ?_
    intro t
    unfold g f
    rw [add_comm s, rot_add]
    ring
  rw [← h2]
  change _ = intervalIntegral 0 1 g + intervalIntegral 0 s f
  apply add_left_cancel (a := intervalIntegral 0 s g)
  rw [intervalIntegral_join hg, ← intervalIntegral_join hg 0 1, h1, add_left_comm]

lemma map_congr {x} (h : ∀ y, rsq y = rsq x → ρ y = σ y)
    (hd : diskAvg ρ x = diskAvg σ x) :
    map ρ x = map σ x := by
  simp only [map, factor, phase, hd, moment_congr h, avg_congr h]

/-- On a circle of constant density only radial stretching remains. -/
lemma map_on_circle {x} (c : 𝓡) (h : ∀ y, rsq y = rsq x → ρ y = c) :
    map ρ x = factor ρ x • x := by
  rw [map, phase, moment_congr (σ := fun _ => c) h,
    moment, intervalIntegral_center, zero_div, rot_zero]

lemma map_scale {x} (c : 𝓡) (h : ∀ y, rsq y = rsq x → ρ y = c)
    (hd : diskAvg ρ x = c) :
    map ρ x = csqrt c • x := by
  rw [map_on_circle c h, factor, hd]

lemma map_of_const {x} (c : 𝓡) (h : ∀ y, rsq y ≤ rsq x → ρ y = c) :
    map ρ x = csqrt c • x :=
  map_scale _ (fun _ e => h _ e.le)
    ((diskAvg_congr (σ := fun _ => c) h).trans (diskAvg_const ..))

lemma map_neg (h : ∀ y, ρ (-y) = ρ y) : map ρ (-x) = -map ρ x := by
  have ea y : avg ρ (-y) = avg ρ y := by simp [avg, h]
  simp [map, factor, diskAvg, phase, moment, ea, h]

@[simp] lemma map_zero : map ρ 0 = 0 := by simp [map]

end

/-! ## Polar Jacobians

The two factors of the map each have a simple Jacobian formula.
-/

section
variable {g : Plane → 𝓡} {x : Plane}

private theorem wedge_update (c : 𝓡) (l : Plane →L[𝓡] 𝓡) (z : Plane) :
    wedge (c • (1, 0) + l (1, 0) • z) (c • (0, 1) + l (0, 1) • z) =
      c ^ 2 + c * l z := by
  have h : z.1 • (1, 0) + z.2 • (0, 1) = z := by ext <;> simp
  have e := congrArg l h
  rw [map_add, map_smul, map_smul] at e
  rw [← e]
  simp [wedge]
  ring

lemma jac_angle (h : RegularAt g x) :
    jac (fun y => rot (g y) y) x = deriv (fun t => t + g (rot t x)) 0 := by
  have H (v) : fderiv 𝓡 (fun y => rot (g y) y) x v =
      rot (g x) ((1 : 𝓡) • v + (fderiv 𝓡 g x v) • ((2 * cpi) • perp x)) := by
    have D := Asymptotic.CDAt.rot (h.cdat v) HasRegularDerivAlongAt.id
    rw [one_smul, rot_add_right, rot_smul, rot_smul, rot_perp, smul_smul,
      mul_comm (fderiv 𝓡 _ _ _)]
    simpa only [dirDerivWithin_univ] using D.eqn
  rw [jac, H, H, wedge_rot, wedge_update, one_pow, one_mul]
  have t := HasRegularDerivAlongAt.id (x := (0 : 𝓡)) (v := 1)
  have d := (Asymptotic.CDAt.rot t (HasRegularDerivAlongAt.const x)).after _
    (show RegularAt g (rot 0 x) by rwa [rot_zero])
  simpa only [dirDerivWithin_univ, rot_zero, zero_add, mul_one] using (t.add d).hasDerivAt.deriv.symm

lemma jac_scale (h : RegularAt g x) :
    jac (fun y => g y • y) x = (g x) ^ 2 + g x * fderiv 𝓡 g x x := by
  have H (v) : fderiv 𝓡 (fun y => g y • y) x v =
      g x • v + (fderiv 𝓡 g x v) • x := by
    have D := (h.cdat v).smul HasRegularDerivAlongAt.id
    rw [add_comm]
    simpa only [dirDerivWithin_univ] using D.eqn
  rw [jac, H, H, wedge_update]

end

/-! ## The positive case -/

structure Positive (ρ : Plane → 𝓡) : Prop where
  reg : Regular ρ
  pos (x) : 0 < ρ x

namespace Positive

variable {ρ : Plane → 𝓡} (h : Positive ρ) (x : Plane)

include h

lemma avg_pos : 0 < avg ρ x :=
  intervalIntegral_pos zero_lt_one (ni_orbit h.reg _).onSet
    (fun _ _ => (h.pos _).le) ⟨0, left_mem_Icc.mpr zero_le_one, h.pos _⟩

lemma ray_pos {a b : 𝓡} (ha : 0 ≤ a) (hab : a < b) :
    0 < intervalIntegral a b (fun t => 2 * t * avg ρ (t • x)) :=
  intervalIntegral_pos hab (ni_ray h.reg _).onSet
    (fun _ ht => mul_nonneg (mul_nonneg zero_le_two (ha.trans ht.1)) (h.avg_pos _).le)
    ⟨b, right_mem_Icc.mpr hab.le, mul_pos (mul_pos zero_lt_two (ha.trans_lt hab)) (h.avg_pos _)⟩

lemma disk_pos : 0 < diskAvg ρ x := h.ray_pos x le_rfl zero_lt_one

lemma factor_pos : 0 < factor ρ x := csqrt_pos.mpr (h.disk_pos _)

lemma sq_factor : factor ρ x ^ 2 = diskAvg ρ x := sq_csqrt (h.disk_pos _).le

lemma regular_phase : Regular (phase ρ) :=
  (regular_moment h.reg).div (regular_avg h.reg) (fun _ _ => (h.avg_pos _).ne')

lemma regular_factor : Regular (factor ρ) := (regular_diskAvg h.reg).csqrt (fun _ _ => h.disk_pos _)

lemma regular_map : Regular (map ρ) := h.regular_factor.smul
    (Asymptotic.RegOn.rot h.regular_phase (by fun_prop))

lemma factor_rot (t : 𝓡) : factor ρ (rot t x) = factor ρ x := by
  rw [factor, diskAvg_rot h.reg, factor]

lemma radial {x y} (e : rsq x = rsq y) : factor ρ x = factor ρ y := by
  obtain ⟨s, rfl⟩ := exists_rot e
  rw [h.factor_rot]

omit h in
lemma rsq_map : rsq (map ρ x) = factor ρ x ^ 2 * rsq x := by simp [map]

def axis (r : 𝓡) : Plane := r • (1, 0)

omit h in
@[simp] lemma rsq_axis (r : 𝓡) : rsq (axis r) = r ^ 2 := by
  rw [axis, rsq_smul, rsq]; simp

lemma rsq_axis_map : rsq (map ρ x) = rsq (map ρ (axis (rad x))) := by
  rw [rsq_map, rsq_map, rsq_axis, sq_rad, h.radial (y := axis (rad x)) (by simp [sq_rad])]

lemma area_axis (r : 𝓡) :
    rsq (map ρ (axis r)) = intervalIntegral 0 r (fun t => 2 * t * avg ρ (axis t)) := by
  rw [rsq_map, h.sq_factor, rsq_axis, mul_comm]
  exact diskAvg_scale h.reg _ _

lemma radial_le (y : Plane) : rsq (map ρ x) ≤ rsq (map ρ y) ↔ rsq x ≤ rsq y := by
  have mono : StrictMonoOn (fun r => rsq (map ρ (axis r))) (Ici 0) := by
    intro a ha b _ hab
    dsimp
    rw [h.area_axis, h.area_axis]
    unfold axis
    rw [← intervalIntegral_join (ni_ray h.reg (1, 0)) 0 a b]
    exact lt_add_of_pos_right _ (h.ray_pos _ ha hab)
  rw [h.rsq_axis_map x, h.rsq_axis_map y, mono.le_iff_le (rad_nonneg _) (rad_nonneg _),
    ← sq_le_sq₀ (rad_nonneg _) (rad_nonneg _), sq_rad, sq_rad]

/-- Angle of the output on the circle through x (angle zero anchored at x). -/
def arg (ρ : Plane → 𝓡) (x : Plane) (s : 𝓡) := s + phase ρ (rot s x)

lemma arg_eq (s : 𝓡) :
    arg ρ x s = (moment ρ x + intervalIntegral 0 s (fun t => ρ (rot t x))) / avg ρ x := by
  rw [arg, phase, avg_rot (ni_orbit h.reg _), ← moment_rot (ni_orbit h.reg _), add_div,
    mul_div_cancel_right₀ _ (h.avg_pos _).ne', add_comm]

lemma deriv_arg (s : 𝓡) :
    deriv (arg ρ x) s = ρ (rot s x) / avg ρ (rot s x) := by
  rw [funext (h.arg_eq x), avg_rot (ni_orbit h.reg _)]
  exact (((hasDerivAt_intervalIntegral (ni_orbit h.reg x) 0 s).const_add _).div_const _).deriv

lemma stretch_jac : jac (fun y => factor ρ y • y) x = avg ρ x := by
  rw [jac_scale h.regular_factor.atPoint]
  -- Differentiate the disk integral in the upper radius.
  have t := HasRegularDerivAlongAt.id (x := (1 : 𝓡)) (v := 1)
  have f := (t.smul (HasRegularDerivAlongAt.const x)).after _ h.regular_factor.atPoint
  have d := ((t.pow 2).mul (f.pow 2)).hasDerivAt
  simp only [h.sq_factor, diskAvg_scale h.reg] at d
  have e := d.unique (hasDerivAt_intervalIntegral (ni_ray h.reg x) 0 1)
  norm_num [dirDerivWithin_univ] at e
  apply mul_left_cancel₀ two_ne_zero
  rw [mul_add, h.sq_factor, ← mul_assoc]
  exact e

lemma jac_eq : jac (map ρ) x = ρ x := by
  have s : Regular (fun y => factor ρ y • y) := h.regular_factor.smul (by fun_prop)
  have a : Regular (fun y => rot (phase ρ y) y) := Asymptotic.RegOn.rot h.regular_phase (by fun_prop)
  have e : map ρ = (fun y => factor ρ y • y) ∘ (fun y => rot (phase ρ y) y) :=
    funext fun y => by rw [Function.comp_apply, map, h.factor_rot]
  rw [e, Function.comp_def, jac_comp s.atPoint.diff a.atPoint.diff,
    h.stretch_jac, avg_rot (ni_orbit h.reg _), jac_angle h.regular_phase.atPoint]
  change avg ρ x * deriv (arg ρ x) 0 = _
  rw [h.deriv_arg, rot_zero, mul_div_cancel₀ _ (h.avg_pos _).ne']

end Positive

lemma map_joint {s : Set 𝓡} {F : 𝓡 → Plane → 𝓡} (hs : IsOpen s)
    (joint : RegularOn (fun p => F p.1 p.2) (s ×ˢ univ))
    (pos : ∀ t ∈ s, Positive (F t)) :
    RegularOn (fun p => map (F p.1) p.2) (s ×ˢ univ) := by
  let S := s ×ˢ (univ : Set Plane)
  have op : IsOpen S := hs.prod isOpen_univ
  have spin : RegularOn (fun p => F p.1.1 (rot p.2 p.1.2)) (S ×ˢ uIcc 0 1) :=
    joint.comp (show RegularOn (fun p => (p.1.1, rot p.2 p.1.2)) (S ×ˢ uIcc 0 1) by fun_prop)
      (fun _ h => ⟨h.1.1, trivial⟩)
  have a : RegularOn (fun p => avg (F p.1) p.2) S :=
    RegularOn.intervalIntegral_const_open spin op
  have m : RegularOn (fun p => moment (F p.1) p.2) S :=
    RegularOn.intervalIntegral_const_open (RegularOn.mul (by fun_prop) spin) op
  have dil := a.comp
    (show RegularOn (fun p => (p.1.1, p.2 • p.1.2)) (S ×ˢ uIcc (0 : 𝓡) 1) by fun_prop)
    (fun _ h => ⟨h.1.1, trivial⟩)
  have d : RegularOn (fun p => diskAvg (F p.1) p.2) S :=
    RegularOn.intervalIntegral_const_open (RegularOn.mul (by fun_prop) dil) op
  exact (d.csqrt (fun _ h => (pos _ h.1).disk_pos _)).smul
    (Asymptotic.RegOn.rot (m.div a (fun _ h => ((pos _ h.1).avg_pos _).ne')) (by fun_prop))

/-!
## Disk Jacobian integral via action

We need two Stokes calculations:
* the polar average of a Jacobian is determined by the boundary values;
* for a map F whose Jacobian is constant c on an annulus-like region,
  the difference between the action of the image loop and c times the action
  of the original loop is invariant under deformation within the region.

Here action uses the area primitive $x\,dy-y\,dx$ (twice area each turn).
-/

/-- Line integral on [0,1] of x dy - y dx. -/
def action (γ : 𝓡 → Plane) :=
  intervalIntegral 0 1 fun t => wedge (γ t) (deriv γ t)

lemma action_const (x : Plane) : action (fun _ => x) = 0 := by simp [action, wedge]

variable {F G : Plane → Plane}

private lemma jac_dirDerivWithin (x) : jac F x = wedge
    (dirDerivWithin univ (1, 0) F x) (dirDerivWithin univ (0, 1) F x) := by
  simp only [jac, dirDerivWithin_univ]

lemma regular_jac (hf : Regular F) : Regular (jac F) := by
  rw [funext (jac_dirDerivWithin (F := F))]
  exact Asymptotic.RegOn.wedge (hf.cd uniqueDiffOn_univ (1, 0)) (hf.cd uniqueDiffOn_univ (0, 1))

section
variable {W : Plane → Plane} (h : Regular W)

include h

private lemma action_slice (s) :
    action (fun t => W (s, t)) =
      intervalIntegral 0 1 (fun t => wedge (W (s, t)) (dirDerivWithin univ (0, 1) W (s, t))) :=
  intervalIntegral_congr fun t _ => congrArg _
    (hasDerivAt_dirDerivWithin_right (p := (s, t)) h.atPoint.diff).deriv

lemma regular_action : Regular (fun s => action (fun t => W (s, t))) := by
  simp only [action_slice h]
  apply RegularOn.intervalIntegral_const_open _ isOpen_univ
  exact (Asymptotic.RegOn.wedge h (h.cd uniqueDiffOn_univ _)).onSet

/-- First variation. For the form L pulled back by W, we compute
∂₁ L₂ = 2 jac W + ∂₂ L₁. The last term integrates to zero. -/
lemma slope_action (seam : ∀ s, W (s, 1) = W (s, 0)) (s : 𝓡) :
    HasDerivAt (fun r => action (fun t => W (r, t)))
      (intervalIntegral 0 1 fun t => 2 * jac W (s, t)) s := by
  convert! ((regular_action h).atPoint (x := s)).diff.hasDerivAt using 1
  let e : Plane := (1, 0)
  let v : Plane := (0, 1)
  let L d p := wedge (W p) (dirDerivWithin univ d W p)
  have hL d : Regular (L d) := Asymptotic.RegOn.wedge h (h.cd uniqueDiffOn_univ d)
  have dL a d p :
      dirDerivWithin univ a (L d) p =
        wedge (dirDerivWithin univ a W p) (dirDerivWithin univ d W p) + wedge (W p)
          (dirDerivWithin univ a (dirDerivWithin univ d W) p) :=
    let h0 := h.atPoint (x := p)
    (Asymptotic.CDAt.wedge (h0.cdat a) ((h0.cd d).cdat a)).eqn
  have z : intervalIntegral 0 1 (fun t => dirDerivWithin univ v (L e) (s, t)) = 0 := by
    rw [intervalIntegral_primitive (f := fun t => L e (s, t))
      ((hL e).ni.after (by fun_prop))
      (fun t => hasDerivAt_dirDerivWithin_right (p := (s, t)) (hL e).atPoint.diff)]
    unfold L
    have : dirDerivWithin univ e W (s, 1) = dirDerivWithin univ e W (s, 0) := by
      have a (t) : deriv (fun y => W (y, t)) s = dirDerivWithin univ e W (s, t) :=
        (hasDerivAt_dirDerivWithin_left (p := (s, t)) h.atPoint.diff).deriv
      rw [← a, ← a, funext seam]
    rw [seam, this, sub_self]
  have dAct := RegularOn.cds_intervalIntegral_const_open (a := 0)
    (b := 1) (f := fun s t => L v (s, t))
    (hL v).onSet isOpen_univ (mem_univ s) [1]
  simp only [action_slice h]
  change _ = deriv (fun s => intervalIntegral 0 1 (fun t => L v (s, t))) s
  simp only [cds, dirDerivWithin_univ] at dAct
  refine (dAct.trans ?_).symm
  refine Eq.trans ?_ ((congrArg (_ + ·) z).trans (add_zero _))
  have hn := (regular_jac h).ni
  refine intervalIntegral_split (NearlyInternalOn.mul (by fun_prop) (hn.after (by fun_prop)))
    (((hL e).cd uniqueDiffOn_univ v).ni.after (by fun_prop)) ?_
  intro t
  refine ((hasDerivAt_dirDerivWithin_left (p := (s, t)) (hL v).atPoint.diff).deriv).trans ?_
  rw [dL, dL, jac_dirDerivWithin,
    h.atPoint.dirDerivWithin_comm e v,
    wedge_comm (dirDerivWithin univ v W _) (dirDerivWithin univ e W _)]
  ring

variable (hf : Regular F)

include hf

lemma slope_action_comp (seam : ∀ s, W (s, 1) = W (s, 0)) (s : 𝓡) :
    HasDerivAt (fun r => action (fun t => F (W (r, t))))
      (intervalIntegral 0 1 fun t => jac F (W (s, t)) * (2 * jac W (s, t))) s := by
  convert! slope_action (hf.after h) (fun _ => congrArg F (seam _)) s using 1
  refine intervalIntegral_congr fun t _ => ?_
  rw [jac_comp hf.atPoint.diff h.atPoint.diff, mul_left_comm]

lemma action_homotopy (seam : ∀ s, W (s, 1) = W (s, 0)) (c : 𝓡)
    (hj : ∀ s ∈ uIcc 0 1, ∀ t ∈ uIcc 0 1, jac F (W (s, t)) = c) :
    action (fun t => F (W (1, t))) - c * action (fun t => W (1, t)) =
      action (fun t => F (W (0, t))) - c * action (fun t => W (0, t)) := by
  rw [← sub_eq_zero]
  have hn : NearlyInternal
    (fun s => action (fun t => F (W (s, t))) - c * action (fun t => W (s, t))) :=
    (regular_action (hf.after h)).ni.sub (NearlyInternalOn.mul (by fun_prop) (regular_action h).ni)
  rw [← intervalIntegral_eq_sub (f := fun _ => 0) (a := 0) (b := 1) hn.onSet]
  · simp
  · intro s hs
    apply HasDerivAt.hasDerivWithinAt
    convert! (slope_action_comp h hf seam s).sub ((slope_action h seam s).const_mul c) using 1
    have hb := (regular_jac h).ni
    rw [eq_comm, sub_eq_zero, ← intervalIntegral_const_mul
      (NearlyInternalOn.mul (by fun_prop) (hb.after (by fun_prop)))]
    exact intervalIntegral_congr (fun t ht => by rw [hj s hs t ht])

end

/-- Action around a circle from sweeping through the whole disk. -/
lemma action_rot (hf : Regular F) (x : Plane) :
    action (fun t => F (rot t x)) = (2 * cpi * rsq x) * diskAvg (jac F) x := by
  let W (p : Plane) := rot p.2 (p.1 • x)
  have h : Regular W := by unfold W; fun_prop
  have seam (s : 𝓡) : W (s, 1) = W (s, 0) := by simp [W, rot]
  have wedgeW (s t : 𝓡) : jac W (s, t) = 2 * cpi * rsq x * s := by
    have hcd (d : Plane) :=
      (Asymptotic.CDAt.rot (HasRegularDerivAlongAt.id (x := (s, t)) (v := d)).snd
      ((HasRegularDerivAlongAt.id (x := (s, t)) (v := d)).fst.smul
        (HasRegularDerivAlongAt.const x))).eqn
    unfold W
    rw [jac_dirDerivWithin, hcd, hcd]
    simp [wedge_perp]
    ring
  let k := 2 * cpi * rsq x
  have hj := regular_jac hf
  have hslope (s : 𝓡) :
      HasDerivAt (fun r => action (fun t => F (W (r, t))))
        (k * (2 * s * avg (jac F) (s • x))) s := by
    convert! slope_action_comp h hf seam s using 1
    rw [← mul_assoc, avg, ← intervalIntegral_const_mul (ni_orbit hj _).onSet]
    apply intervalIntegral_congr
    intro t _
    dsimp only
    rw [wedgeW]
    change _ = jac F (rot _ _) * (2 * (k * s))
    ring
  have e := intervalIntegral_primitive (a := 0) (b := 1) (regular_action (hf.after h)).ni hslope
  rw [intervalIntegral_const_mul (ni_ray hj x).onSet] at e
  simpa [W, action_const, k, diskAvg] using e.symm

lemma diskAvg_jac_eq_of_sphere (hf : Regular F) (hg : Regular G) {x} (hx : x ≠ 0)
    (he : ∀ y, rsq y = rsq x → F y = G y) :
    diskAvg (jac F) x = diskAvg (jac G) x := by
  have hk := mul_pos (mul_pos two_pos cpi_pos) (rsq_pos.mpr hx)
  apply mul_left_cancel₀ hk.ne'
  rw [← action_rot hf, ← action_rot hg, funext (fun t => he _ (rsq_rot x t))]

open scoped Topology in
lemma map_jac_eq_of_exterior (hf : Regular F) (hg : Regular G) {x}
    (he : ∀ y, rsq x ≤ rsq y → F y = G y) :
    map (jac F) x = map (jac G) x := by
  by_cases hx : x = 0
  · simp [hx]
  refine map_congr ?_ (diskAvg_jac_eq_of_sphere hf hg hx (fun _ h => he _ h.ge))
  intro y hy
  have lim : Tendsto (fun t : 𝓡 => t • y) (𝓝[>] 1) (𝓝 y) := by
    have h : Continuous (fun t : 𝓡 => t • y) := by fun_prop
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using (h.continuousAt (x := 1)).tendsto
  refine tendsto_nhds_unique_of_eventuallyEq
    ((regular_jac hf).atPoint.diff.continuousAt.tendsto.comp lim)
    ((regular_jac hg).atPoint.diff.continuousAt.tendsto.comp lim) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hr : rsq x < rsq (t • y) := by
    rw [rsq_smul, hy]
    exact lt_mul_of_one_lt_left (rsq_pos.mpr hx) (one_lt_pow₀ ht (by decide))
  apply jac_congr
  filter_upwards [regular_rsq.atPoint.diff.continuousAt.eventually (lt_mem_nhds hr)]
    with _ hz using he _ hz.le

end HarmonicTransfer.Meridian.Density

end

end OAI.MathematicalPhysics.NavierStokes
