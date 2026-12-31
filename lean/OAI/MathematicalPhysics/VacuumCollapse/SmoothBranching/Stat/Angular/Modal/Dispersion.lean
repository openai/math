module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Plot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Dispersion estimates and phase division

Geometry of angular division on the frequency plane. The triangle defect of
a signed norm is proportional, on a suitable branch, to the squared distance
of two directed unit vectors. We prove corresponding jet estimates, for plots in
which that difference is controlled. And we construct exact alignment by
projecting a side onto a nearby direction at fixed signed norm.

See `Modal.triangle`, which uses no symbols.

Then we apply this to prove the phase division bounds.

* `triangle`: the geometric estimate.
* Some reusable jet calculus, in particular `jet_taylor` with parameters.
* `plane_gain`: the null-form estimate.
* `balance`: the combination, including the alternative of damped modes.
* `core_and_residue`: result of phase division — both symbols gain
  the minimum frequency in angular jets. `heat` follows; `Window` and
  `Window.core_res` convenient versions.
* `paired`: a tangency estimate for derivatives of the division symbol. Used to
  implement this symbolic division as an actual normal form on the torus.

See `Stat.Angular.ModalAPI` for the overview.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow Ultra.JGrow

open Ultra Micro Filter
open scoped Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Euclidean signed radius. -/
def radius (τ : Bool) (u : V 3) : ℝ := sgn τ * eucl u

/-- The analogous signed root and directed unit vector using the
dispersion metric. -/
def speed (D : Disp) (τ : Bool) (u : V 3) : ℝ := sgn τ * rho D u

def ray (D : Disp) (τ : Bool) (u : V 3) : V 3 := (speed D τ u)⁻¹ • u

/-! ## Elementary identities -/

def form (D : Disp) (u v : V 3) : ℝ := u ⬝ᵥ (D.2 *ᵥ v)

section
variable {τ : Bool} {a : ℝ} {D : Disp} {u : V 3}

theorem sgn_square (τ : Bool) : sgn τ * sgn τ = 1 := by cases τ <;> simp [sgn]

theorem turn (τ : Bool) (u : V 3) : radius τ u • direction τ u = u := by
  rw [radius, ← smul_smul, length_direction, smul_smul, sgn_square, one_smul]

theorem dir_ray (h : 0 < sgn τ * a) (u : V 3) :
    direction τ (a • u) = direction true u := by
  have h' := abs_of_pos h
  rw [abs_mul, abs_sgn, one_mul] at h'
  unfold direction
  rw [eucl_smul, h', smul_smul, div_mul_eq_mul_div, ← div_div, div_self h.ne']
  rfl

theorem radius_branch (τ : Bool) (hu : u ≠ 0) : 0 < sgn τ * radius τ u := by
  rw [radius, ← mul_assoc, sgn_square, one_mul]; exact eucl_pos hu

theorem form_smul (D : Disp) (a : ℝ) (u : V 3) :
    form D (a • u) (a • u) = a ^ 2 * form D u u := by
  simp only [form, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    ← mul_assoc, sq]

theorem rho_smul (D : Disp) (a : ℝ) (u : V 3) :
    rho D (a • u) = |a| * rho D u := by
  change Real.sqrt (form D _ _) = _
  rw [form_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

theorem speed_dir (D : Disp) (τ : Bool) (u : V 3) :
    speed D τ u = radius τ u * rho D (direction τ u) := by
  have h := rho_smul D (radius τ u) (direction τ u)
  rw [turn, radius, abs_mul, abs_sgn, abs_of_nonneg (eucl_nonneg _), one_mul] at h
  rw [speed, h, ← mul_assoc]; rfl

theorem phase_dir (D : Disp) (τ : Bool) (u : V 3) :
    phase D τ u = radius τ u * phase D true (direction τ u) := by
  change _ + speed D τ u = _ * (_ + 1 * _)
  rw [one_mul, mul_add, speed_dir]
  congr 1
  rw [← smul_eq_mul, ← dotProduct_smul, turn]

theorem ray_dir (D : Disp) (τ : Bool) (hu : u ≠ 0) :
    ray D τ u = (rho D (direction τ u))⁻¹ • direction τ u := by
  have hn := right_ne_zero_of_mul (radius_branch τ hu).ne'
  rw [ray, speed_dir]
  conv_lhs => arg 2; rw [← turn τ u]
  rw [smul_smul, mul_inv_rev, inv_mul_cancel_right₀ hn]

theorem speed_sq (τ : Bool) (h : 0 < form D u u) :
    speed D τ u ^ 2 = form D u u := by
  rw [speed, mul_pow, sq (sgn τ), sgn_square, one_mul]; exact Real.sq_sqrt h.le

theorem speed_branch (τ : Bool) (h : 0 < form D u u) : 0 < sgn τ * speed D τ u := by
  rw [speed, ← mul_assoc, sgn_square, one_mul]; exact Real.sqrt_pos.2 h

theorem ray_turn (τ : Bool) (h : 0 < form D u u) :
    speed D τ u • ray D τ u = u :=
  smul_inv_smul₀ (right_ne_zero_of_mul (speed_branch τ h).ne') _

theorem dir_of_ray (τ : Bool) (h : 0 < form D u u) :
    direction true (ray D τ u) = direction τ u := by
  rw [← dir_ray (speed_branch τ h), ray_turn τ h]

theorem form_diff (D : Disp) (u v : V 3) :
    form D u u - form D v v = form D (u - v) u + form D v (u - v) := by
  simp only [form, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, sub_add_sub_cancel]

theorem form_unit (τ : Bool) (h : 0 < form D u u) :
    form D (ray D τ u) (ray D τ u) = 1 := by
  rw [ray, form_smul, inv_pow, speed_sq τ h, inv_mul_cancel₀ h.ne']

theorem form_chord (D : Disp) (e f : V 3) (he : form D e e = 1) (hf : form D f f = 1)
    (a b : ℝ) :
    form D (b • f - a • e) (b • f - a • e) - (b - a) ^ 2 =
      a * b * form D (e - f) (e - f) := by
  unfold form at *
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, he, hf]
  ring
end

/-! ## Jets for an elliptic dispersion metric -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {b : Budget} {p q r A B : Hy ℝ} {x : Hy X}

/-- Sharp ellipticity at a point is enough for jets. -/
structure Elliptic (b : Budget) (D : Hy (X → Disp)) (x : Hy X) : Prop where
  jet : AllJetAt b 1 D x
  root (u : Hy (V 3)) : ‖u‖ ≲[b] rho (D x) u

variable {D : Hy (X → Disp)} {u v : Hy (X → V 3)}

theorem jet_dot (hu : AllJetAt b A u x) (hv : AllJetAt b B v x) :
    AllJetAt b (A * B) (fun y => u y ⬝ᵥ v y) x :=
  AllJetAt.sum (f := fun i y => u y i * v y i) fun i _ => (hu.apply i).mul (hv.apply i)

theorem radius_jet (τ : Bool) (hu : Radial b q u x) :
    AllJetAt b q (fun y => radius τ (u y)) x := by
  unfold radius
  jgrow [hu.length]

theorem radius_size (τ : Bool) (hu : Radial b q u x) :
    radius τ (u x) ≐[b] q := by
  unfold radius
  ugrow [hu.size', abs_sgn τ]

theorem dir_rad (τ : Bool) (hu : Radial b q u x) :
    Radial b 1 (fun y => direction τ (u y)) x := by
  refine ⟨.of_forall one_ne_zero, ?_, hu.dir τ⟩
  have h : Ev (eucl (direction τ (u x)) = 1) := hu.ne.mono fun h => eucl_direction _ h
  ugrow [eucl_same (direction τ (u x)), h]

section

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Hy (X → Y)}

theorem jet_cont (h : AllJetAt b A f x) : Ev (ContinuousAt f x) :=
  (h 0).cd.mono fun h => h.continuousAt

theorem jet_pos {g : Hy (X → ℝ)} (h : AllJetAt b A g x) (hp : Ev (0 < g x)) :
    Ev (∀ᶠ y in 𝓝 x, 0 < g y) := by
  filter_upwards [jet_cont h, hp] with _ h hp
  exact h.eventually (lt_mem_nhds hp)

theorem jet_near (h : AllJetAt b A f x) (hp : Ev (f x ≠ 0)) :
    Ev (∀ᶠ y in 𝓝 x, f y ≠ 0) := by
  filter_upwards [jet_cont h, hp] with _ h hp
  exact h.eventually (compl_singleton_mem_nhds hp)

end

namespace Elliptic

variable (g : Elliptic b D x)
include g

theorem jet_form (hu : AllJetAt b A u x) (hv : AllJetAt b B v x) :
    AllJetAt b (A * B) (fun y => form (D y) (u y) (v y)) x := by
  have h : AllJetAt b 1 (fun y (i : Fin 3) => (D y).2 i) x := g.jet.snd
  have mv : AllJetAt b B (fun y => (D y).2 *ᵥ v y) x := by
    refine AllJetAt.pi fun i => ?_
    simpa only [one_mul, Matrix.mulVec] using jet_dot (h.apply i) hv
  exact jet_dot hu mv

theorem lower (u : Hy (V 3)) : ‖u‖ ^ 2 ≲[b] form (D x) u u := by
  have h : ‖u‖ ≲[b] Real.sqrt (form (D x) u u) := g.root u
  ugrow [h]

theorem pos (hu : Radial b q u x) : Ev (0 < form (D x) (u x) (u x)) := by
  have h : ‖u x‖ ≲[b] Real.sqrt (form (D x) (u x) (u x)) := g.root (u x)
  ugrow [h, hu.size, hu.nz]

theorem near (hu : Radial b q u x) : Ev (∀ᶠ y in 𝓝 x, 0 < form (D y) (u y) (u y)) :=
  jet_pos (g.jet_form hu.jet hu.jet) (g.pos hu)

theorem form_size (hu : Radial b q u x) : form (D x) (u x) (u x) ≐[b] q * q := by
  ugrow [(g.jet_form hu.jet hu.jet).val, g.lower (u x), hu.size]

theorem rho_size (hu : Radial b q u x) : rho (D x) (u x) ≐[b] q := by
  change Real.sqrt (form (D x) (u x) (u x)) ≐[b] q
  ugrow [g.form_size hu, g.pos hu]

theorem rho_pos (hu : Radial b q u x) : Ev (0 < rho (D x) (u x)) :=
  (g.pos hu).mono fun h => Real.sqrt_pos.2 h

theorem rho_jet (hu : Radial b q u x) :
    AllJetAt b q (fun y => rho (D y) (u y)) x :=
  (sqrt_jet ((g.jet_form hu.jet hu.jet).mono (g.form_size hu).2) (g.pos hu)).mono
    (g.rho_size hu).1

theorem rho_diff (hu : Radial b q u x) (hv : Radial b q v x)
    (hd : AllJetAt b B (fun y => u y - v y) x) :
    AllJetAt b B (fun y => rho (D y) (u y) - rho (D y) (v y)) x := by
  have hf : AllJetAt b (B*q) (fun y => form (D y) (u y) (u y) - form (D y) (v y) (v y)) x := by
    simp only [form_diff]
    exact (g.jet_form hd hu.jet).add (by simpa only [mul_comm] using g.jet_form hv.jet hd)
  have h : AllJetAt b B (fun y =>
      (form (D y) (u y) (u y) - form (D y) (v y) (v y)) /
        (rho (D y) (u y) + rho (D y) (v y))) x := by
    jgrow [hf, g.rho_jet hu, g.rho_jet hv, g.rho_size hu, g.rho_pos hu, g.rho_pos hv]
  refine h.congr ?_
  filter_upwards [g.near hu, g.near hv] with _ h1 h2
  filter_upwards [h1, h2] with y hy hz
  have a : rho (D y) (u y)^2 = form (D y) (u y) (u y) := Real.sq_sqrt hy.le
  have c : rho (D y) (v y)^2 = form (D y) (v y) (v y) := Real.sq_sqrt hz.le
  rw [← a, ← c, sq_sub_sq, mul_div_cancel_left₀]
  exact (add_pos (Real.sqrt_pos.2 hy) (Real.sqrt_pos.2 hz)).ne'

theorem speed_size (τ : Bool) (hu : Radial b q u x) :
    speed (D x) τ (u x) ≐[b] q := by
  unfold speed
  ugrow [g.rho_size hu, abs_sgn τ]

theorem speed_jet (τ : Bool) (hu : Radial b q u x) :
    AllJetAt b q (fun y => speed (D y) τ (u y)) x := by
  unfold speed
  jgrow [g.rho_jet hu]

theorem phase_jet (τ : Bool) (hu : Radial b q u x) :
    AllJetAt b q (fun y => phase (D y) τ (u y)) x := by
  have h := jet_dot g.jet.fst hu.jet
  simp only [one_mul] at h
  exact h.add (g.speed_jet τ hu)

theorem phase_diff (τ : Bool) (hu : Radial b q u x) (hv : Radial b q v x)
    (hd : AllJetAt b B (fun y => u y - v y) x) :
    AllJetAt b B (fun y => phase (D y) τ (u y) - phase (D y) τ (v y)) x := by
  simp only [phase, add_sub_add_comm, ← dotProduct_sub, ← mul_sub]
  jgrow [jet_dot g.jet.fst hd, g.rho_diff hu hv hd]

theorem ray_rad (τ : Bool) (hu : Radial b q u x) :
    Radial b 1 (fun y => ray (D y) τ (u y)) x := by
  unfold ray
  refine ⟨.of_forall one_ne_zero, ?_, ?_⟩
  · vgrow [g.speed_size τ hu, hu.nz, hu.size]
  · jgrow [g.speed_size τ hu, hu.nz, hu.jet, g.speed_jet τ hu]

omit g in
theorem dir_through_ray {D : Disp} (τ : Bool) {u : V 3} (hu : u ≠ 0)
    (hp : 0 < form D (direction τ u) (direction τ u)) :
    rho D (direction τ u) • ray D τ u = direction τ u := by
  rw [ray_dir _ _ hu, smul_inv_smul₀]
  exact (Real.sqrt_pos.2 hp).ne'

variable {τ ω : Bool}

theorem ray_diff (hu : Radial b q u x) (hv : Radial b r v x)
    (hd : AllJetAt b B (fun y => direction τ (u y) - direction ω (v y)) x) :
    AllJetAt b B (fun y => ray (D y) τ (u y) - ray (D y) ω (v y)) x := by
  have he := dir_rad τ hu
  have hf := dir_rad ω hv
  have h : AllJetAt b B
      (fun y => (rho (D y) (direction τ (u y)))⁻¹ •
        (direction τ (u y) - direction ω (v y) -
          (rho (D y) (direction τ (u y)) - rho (D y) (direction ω (v y))) •
            ray (D y) ω (v y))) x := by
    jgrow [hd, g.rho_diff he hf hd, (g.ray_rad ω hv).jet, g.rho_jet he, g.rho_size he]
  refine h.congr ?_
  filter_upwards [jet_near hu.jet hu.ne, jet_near hv.jet hv.ne, g.near he, g.near hf]
    with _ a c e f
  filter_upwards [a, c, e, f] with y hy hz he hf
  rw [sub_smul, dir_through_ray _ hz hf, sub_sub_sub_cancel_right, smul_sub,
    inv_smul_smul₀, ← ray_dir _ _ hy]
  exact (Real.sqrt_pos.2 he).ne'

theorem ray_lower (τ ω : Bool) (hu : Radial b q u x) (hv : Radial b r v x) :
    ‖direction τ (u x) - direction ω (v x)‖ ≲[b]
      ‖ray (D x) τ (u x) - ray (D x) ω (v x)‖ := by
  have h := ((g.ray_rad τ hu).center.dir_sub (g.ray_rad ω hv).center true
    (.const .rfl)).val
  have e : Ev (direction true (ray (D x) τ (u x)) - direction true (ray (D x) ω (v x)) =
      direction τ (u x) - direction ω (v x)) := by
    filter_upwards [g.pos hu, g.pos hv] with _ hu hv
    rw [dir_of_ray _ hu, dir_of_ray _ hv]
  vgrow [h, e]

end Elliptic

/-! ## Triangle -/

/-- Wave triangle defect. -/
def deficit (σ τ ω : Bool) (D : Disp) (u v : V 3) : ℝ :=
  speed D σ (v-u) - (speed D ω v - speed D τ u)

theorem deficit_phase (σ τ ω : Bool) (D : Disp) (u v : V 3) :
    deficit σ τ ω D u v =
      phase D σ (v-u) - (phase D ω v - phase D τ u) := by
  simp only [deficit, phase, dotProduct_sub, speed, add_sub_add_comm, sub_self, zero_add]

theorem deficit_factor (σ τ ω : Bool) (D : Disp) (u v : V 3)
    (hd : 0 < form D (v-u) (v-u)) (hu : 0 < form D u u) (hv : 0 < form D v v) :
    (speed D σ (v-u) + (speed D ω v - speed D τ u)) * deficit σ τ ω D u v =
      speed D τ u * speed D ω v * form D (ray D τ u - ray D ω v) (ray D τ u - ray D ω v) := by
  have h := form_chord _ _ _ (form_unit τ hu) (form_unit ω hv)
    (speed D τ u) (speed D ω v)
  rw [ray_turn τ hu, ray_turn ω hv] at h
  rw [deficit, ← sq_sub_sq, speed_sq _ hd, h]

/-- The exact alignment condition for angular cancellation. -/
def Aligned (σ τ ω : Bool) (u v : V 3) : Prop :=
  v - u ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧
    direction σ (v-u) = direction ω v ∧ direction τ u = direction ω v

theorem aligned_ray (σ τ ω : Bool) (D : Disp) (u v : V 3)
    (hu : 0 < form D u u) (hv : 0 < form D v v)
    (branch : 0 < sgn σ * (speed D ω v - speed D τ u)) :
    Aligned σ τ ω (speed D τ u • ray D ω v) v := by
  have nv : v ≠ 0 := by
    rintro rfl
    simp [form] at hv
  have nr : ray D ω v ≠ 0 := by
    rw [← ray_turn ω hv] at nv
    exact right_ne_zero_of_smul nv
  have e : v - speed D τ u • ray D ω v = (speed D ω v - speed D τ u) • ray D ω v := by
    rw [sub_smul, ray_turn _ hv]
  have t := speed_branch τ hu
  rw [Aligned, e, dir_ray branch, dir_ray t, dir_of_ray _ hv]
  exact ⟨smul_ne_zero (right_ne_zero_of_mul branch.ne') nr,
    smul_ne_zero (right_ne_zero_of_mul t.ne') nr, nv, rfl, rfl⟩

variable {σ τ ω : Bool}

attribute [irreducible] speed form ray

/-- The triangle estimate. The first side is a largest one; `small` selects
the branch. Then the defect behaves like `q*r/p` times angular separation
squared; upper bound in jet sense, for plots controlling this angular
separation. Also the second side can be aligned exactly. -/
theorem triangle (g : Elliptic b D x)
    (hd : Radial b p (fun y => v y - u y) x)
    (hu : Radial b q u x) (hv : Radial b r v x)
    (qp : q ≲[b] p) (rp : r ≲[b] p)
    (small : deficit σ τ ω (D x) (u x) (v x) ≺[b] p)
    (ang : AllJetAt b B (fun y => direction τ (u y) - direction ω (v y)) x) :
    AllJetAt b (q*r/p * B^2) (fun y => deficit σ τ ω (D y) (u y) (v y)) x ∧
    q*r/p * ‖direction τ (u x) - direction ω (v x)‖^2 ≲[b]
      deficit σ τ ω (D x) (u x) (v x) ∧
    ∃ u₀ : Hy (X → V 3),
      AllJetAt b (q * B) (fun y => u y - u₀ y) x ∧
      Ev (∀ᶠ y in 𝓝 x, Aligned σ τ ω (u₀ y) (v y)) := by
  let α : Hy (X → ℝ) := fun y => speed (D y) σ (v y - u y)
  let β : Hy (X → ℝ) := fun y => speed (D y) ω (v y) - speed (D y) τ (u y)
  let z : Hy (X → V 3) := fun y => ray (D y) τ (u y) - ray (D y) ω (v y)
  have fac : Ev (∀ᶠ y in 𝓝 x,
      (α y + β y) * deficit σ τ ω (D y) (u y) (v y) =
        speed (D y) τ (u y) * speed (D y) ω (v y) * form (D y) (z y) (z y)) := by
    filter_upwards [g.near hd, g.near hu, g.near hv] with _ a c e
    filter_upwards [a, c, e] with y a c e
    exact deficit_factor _ _ _ _ _ _ a c e
  have ha : α x ≐[b] p := g.speed_size σ hd
  change α x - β x ≺[b] p at small
  have hs : α x + β x ≐[b] p := by ugrow [ha, small]
  have hn : Ev (α x + β x ≠ 0) := by ugrow [hs, hd.nz]
  have jb : AllJetAt b p β x := ((g.speed_jet ω hv).mono rp).sub ((g.speed_jet τ hu).mono qp)
  have jz : AllJetAt b B z x := g.ray_diff hu hv ang
  refine ⟨?_, ?_, ?_⟩
  · have ja : AllJetAt b p (fun y => α y + β y) x := (g.speed_jet σ hd).add jb
    have j : AllJetAt b (q*r/p * B^2)
        (fun y => speed (D y) τ (u y) * speed (D y) ω (v y) * form (D y) (z y) (z y) /
          (α y + β y)) x := by
      jgrow [g.speed_jet τ hu, g.speed_jet ω hv, g.jet_form jz jz, ja, hs, hn]
    refine j.congr ?_
    filter_upwards [fac, jet_near ja hn] with _ e n
    filter_upwards [e, n] with y e n
    rw [← e, mul_div_cancel_left₀ _ n]
  · have le : ‖direction τ (u x) - direction ω (v x)‖^2 ≲[b] form (D x) (z x) (z x) :=
      ((g.ray_lower τ ω hu hv).pow 2).trans (g.lower (z x))
    ugrow [le, fac.mono fun h => h.self_of_nhds, g.speed_size τ hu, g.speed_size ω hv, hs]
  · refine ⟨fun y => speed (D y) τ (u y) • ray (D y) ω (v y), ?_, ?_⟩
    · refine ((g.speed_jet τ hu).smul jz).congr ((g.near hu).mono fun h => h.mono fun y hy => ?_)
      unfold z
      beta_reduce
      rw [smul_sub, ray_turn τ hy]
    · have pa : Ev (0 < sgn σ * α x) := (g.pos hd).mono fun h => speed_branch σ h
      have pb : Ev (0 < sgn σ * β x) := by ugrow [pa, small, ha]
      have jp : AllJetAt b p (fun y => sgn σ * β y) x := by jgrow [jb]
      filter_upwards [g.near hu, g.near hv, jet_pos jp pb] with _ a c e
      filter_upwards [a, c, e] with y a c e
      exact aligned_ray _ _ _ _ _ _ a c e

attribute [irreducible] deficit
attribute [local irreducible] phase rho

/-! ## Tools for symbol plots -/

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : Hy (X → Y)}

/-- All jets good for the centered increment. -/
def Steps (b : Budget) (A : Hy ℝ) (f : Hy (X → Y)) (x : Hy X) : Prop :=
  AllJetAt b A (fun y => f y - f x) x

namespace Steps

theorem step (hf : Steps b A f x) : AllJetAt b A (fun y => f y - f x) x := hf

theorem of (hf : AllJetAt b A f x) : Steps b A f x := hf.sub (.const hf.val)

theorem cont (hf : Steps b A f x) : Ev (ContinuousAt f x) :=
  (jet_cont hf.step).mono fun h => by simpa only [sub_add_cancel] using h.add_const (f x)

theorem mono (hf : Steps b A f x) (h : A ≲[b] B) : Steps b B f x := hf.step.mono h

theorem scaled (hf : Steps b A f x) : AllJetAt b 1 (fun y => A⁻¹ • (f y - f x)) x := by
  jgrow [hf.step]

theorem plus {g : Hy (X → Y)} (hf : Steps b A f x) (hg : Steps b A g x) :
    Steps b A (fun y => f y + g y) x := by
  unfold Steps
  simp only [add_sub_add_comm]
  exact hf.step.add hg.step

theorem sub {g : Hy (X → Y)} (hf : Steps b A f x) (hg : Steps b A g x) :
    Steps b A (fun y => f y - g y) x := by
  exact (hf.step.sub hg.step).congr (.of_forall (Eventually.of_forall fun _ =>
    sub_sub_sub_comm ..))

theorem const {c : Hy Y} : Steps b A (fun _ => c) x := by
  unfold Steps
  simp only [sub_self]
  exact .zero

protected theorem id : Steps b 1 (fun y => y) x := by
  unfold Steps
  simp only [sub_eq_neg_add]
  exact AllJetAt.comp_add_left (f := fun y => y) (-x) (.id (by simp only [neg_add_cancel]; vgrow []))

theorem fst {z : Hy (X × Y)} : Steps b 1 Prod.fst z :=
  (Steps.id (x := z)).step.fst

theorem snd {z : Hy (X × Y)} : Steps b 1 Prod.snd z :=
  (Steps.id (x := z)).step.snd

theorem pair {g : Hy (X → Z)} (hf : Steps b A f x) (hg : Steps b A g x) :
    Steps b A (fun y => (f y, g y)) x :=
  hf.step.prodMk hg.step

theorem jet (hf : Steps b A f x) (h : ‖f x‖ ≲[b] A) : AllJetAt b A f x := by
  simpa only [sub_add_cancel] using hf.step.add (.const h)

theorem pull {g : Hy (Y → Z)} (hf : Steps b 1 f x) (hg : AllJetAt b A g (f x)) :
    AllJetAt b A (fun y => g (f y)) x :=
  hg.comp_centered hf.step

theorem lift (hf : Steps b A f x) (t : Hy ℝ) :
    Steps b A (fun y => f y.1) (x,t) :=
  (Steps.fst (z := (x,t))).pull hf.step

end Steps

theorem jet_lift (t : Hy ℝ) (hf : AllJetAt b A f x) :
    AllJetAt b A (fun y => f y.1) (x,t) :=
  (Steps.fst (z := (x,t))).pull hf

/-! ## Taylor along one extra parameter -/

section

theorem jet_C1 (h : AllJetAt b A f x) : Ev (ContDiffAt ℝ 1 f x) := by
  simpa only [Nat.cast_one] using (h 1).cd

theorem jet_diff (h : AllJetAt b A f x) : Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :=
  (jet_C1 h).mono fun h => (h.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero

theorem vertical {f : X × ℝ → Y} {x : X} (h : DifferentiableAt ℝ f (x,0)) :
    HasDerivAt (fun t => f (x,t)) (fderiv ℝ f (x,0) (0,1)) 0 :=
  h.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id' _))

variable {f : Hy (X × ℝ → Y)}

theorem jet_vertical (h : AllJetAt b A f (x,0)) :
    AllJetAt b A (fun y => deriv (fun t => f (y,t)) 0) x := by
  have k := (Steps.pair Steps.id Steps.const).pull (h.fderiv.clm_apply_const
    (c := (0,1)) (.const _))
  simp only [one_mul] at k
  refine k.congr ((jet_diff h).mono fun h => ?_)
  have g := (continuousAt_id.prodMk_nhds continuousAt_const).eventually h
  exact g.mono fun _ h => (vertical h).deriv

private theorem segment_same {p q : Y} {a : X} {z : X × Y}
    (hz : z ∈ segment ℝ (a,p) (a,q)) : z.1 = a ∧ z.2 ∈ segment ℝ p q := by
  obtain ⟨s,t,hs,ht,h,rfl⟩ := hz
  exact ⟨by change s • a + t • a = a; rw [← add_smul, h, one_smul], s,t,hs,ht,h,rfl⟩

variable {t : Hy ℝ}

private theorem segment_jet (h : ∀ r : Hy ℝ, r ≲[b] t → AllJetAt b A f (x,r))
    (z : Hy (X × ℝ)) (hz : Ev (z ∈ segment ℝ (x,t) (x,0))) : AllJetAt b A f z := by
  have k : Ev (z.2 ≤ t ∧ 0 ≤ z.2 ∨ t ≤ z.2 ∧ z.2 ≤ 0) :=
    hz.mono fun hz => by
      have := (segment_same hz).2
      rw [segment_eq_uIcc, Set.mem_uIcc] at this
      exact this.elim Or.inr (fun e => Or.inl e.symm)
  have hz' : z.2 ≲[b] t := by ugrow [k]
  exact (h z.2 hz').congr_point (hz.mono fun e => Prod.ext (segment_same e).1.symm rfl)

variable [CompleteSpace Y]

/-- Jet estimate with linear gain for a short difference. -/
theorem jet_sub (h : ∀ r : Hy ℝ, r ≲[b] t → AllJetAt b A f (x,r)) :
    AllJetAt b (A*t) (fun y => f (y,t) - f (y,0)) x := by
  have hd : AllJetAt b t (fun y => (y,t) - (y,(0:ℝ))) x := by
    simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact .const (by vgrow [])
  exact hd.comp_sub_centered (Steps.id.pair .const).step (Steps.id.pair .const).step
    (segment_jet h)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] [CompleteSpace Y] in
theorem pair_tends {f : X → Y} {g : X → Z} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => (f y,g y)) x := hf.prodMk_nhds hg

/-- Jet estimate for the Taylor remainder on a chord. All estimates concern the
same plot in the background variables; only the last parameter moves. -/
theorem jet_taylor (h : ∀ r : Hy ℝ, r ≲[b] t → AllJetAt b A f (x,r)) :
    AllJetAt b (A*t^2)
      (fun y => f (y,t) - f (y,0) - t • deriv (fun s => f (y,s)) 0) x := by
  let g : Hy (X × ℝ → Y) := fun z => chord f (z, z.1, 0) (0,1)
  have hg (r : Hy ℝ) (hr : r ≲[b] t) : AllJetAt b A g (x,r) := by
    have hc : AllJetAt b A (chord f) ((x,r),x,0) :=
      .chord (segment_jet (fun _ hs => h _ (hs.trans hr)))
    have hh := (Steps.id.pair (Steps.fst.pair Steps.const)).pull
      (hc.clm_apply_const (c := (0,1)) (.const _))
    simpa only [one_mul] using hh
  have hj : AllJetAt b (A*t^2) (fun y => t • (g (y,t) - g (y,0))) x := by
    jgrow [jet_sub hg]
  have h1 : Ev (∀ z ∈ segment ℝ (x,t) (x,0), ContDiffAt ℝ 1 f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => jet_C1 (segment_jet h z hz)
  refine hj.congr ?_
  filter_upwards [h1, jet_diff (h 0 (by ugrow []))] with _ hc hd
  have k : ContinuousAt (fun y => y) x := continuousAt_id
  have kp : ContinuousAt (fun y => ((y,t),y,(0:ℝ))) x :=
    pair_tends (pair_tends k continuousAt_const) (pair_tends k continuousAt_const)
  have kc := kp.eventually (eventually_chord_apply_sub hc)
  filter_upwards [kc, (k.prodMk_nhds continuousAt_const).eventually hd] with y hc hd
  unfold g
  change chord f ((y,t),y,0) ((y,t) - (y,0)) = _ at hc
  rw [← hc, smul_sub, chord_diag, (vertical hd).deriv, sub_left_inj,
    ← map_smul]
  congr 1
  exact Prod.ext (by simp) (by simp)
end

/-! ## Generators -/

variable {t : Hy (X → ℝ)} {z : Hy (X → V 3)}

theorem gen_jet {g : Hy Gen} (hg : GenGood b p g) (hp : Ev (p ≠ 0))
    (ht : Steps b 1 t x) (hz : Steps b 1 z x) (hu : Steps b p u x) :
    AllJetAt b p (fun y => g (t y) (z y, u y)) x := by
  have h := hg.good (t x) (z x) (u x)
  unfold TGoodAt at h
  simp only [inv_one, one_mul, one_smul] at h
  have j := (ht.step.prodMk (hz.step.prodMk hu.scaled)).comp_left
    (h.congr_point (by simp; exact .of_forall rfl))
  refine j.congr (hp.mono fun hp => Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [smul_inv_smul₀ hp]
  simp

/-! ## Scales -/

variable [Freq]

structure Scales (b : Budget) (p q r : Hy ℝ) : Prop where
  budget : b ≤ subpow
  hp : High p
  hq : High q
  hr : Scale r
  large : 1 ≺[b] r
  order : Ev (q ≤ p)

namespace Scales
variable (s : Scales b p q r)
include s

theorem np : Ev (p ≠ 0) := s.hp.pos.mono fun h => h.ne'
theorem nq : Ev (q ≠ 0) := s.hq.pos.mono fun h => h.ne'
theorem nr : Ev (r ≠ 0) := s.hr.pos.mono fun h => h.ne'

theorem qp : q ≲[b] p := by ugrow [s.order, s.hq.pos]

theorem spos : Ev (0 < min q r) := by
  filter_upwards [s.hq.pos, s.hr.pos] with _ a c
  exact lt_min a c

theorem sq : (fun [UIdx] => min q r) ≲[b] q :=
  .of_le (s.spos.mono fun h => h.le) (.of_forall (min_le_left ..))

theorem sr : (fun [UIdx] => min q r) ≲[b] r :=
  .of_le (s.spos.mono fun h => h.le) (.of_forall (min_le_right ..))

theorem sp : (fun [UIdx] => min q r) ≲[b] p := s.sq.trans s.qp

omit s [Freq] in
private theorem cases (q r : Hy ℝ) : Ev (min q r = q) ∨ Ev (min q r = r) :=
  (ev_or.mp (.of_forall (min_choice _ _)))

theorem big : 1 ≺[b] min q r := by ugrow [cases q r, s.large, s.hq.large, s.budget]

theorem width_pos (τ ω : Bool) (u v : Hy (V 3)) :
    Ev (0 < width τ ω (min q r) u v) := by unfold width; ugrow [s.spos]

theorem width_le (τ ω : Bool) (u v : Hy (V 3)) :
    width τ ω (min q r) u v ≲[b] 1 := by
  have ang : Ev (‖direction τ u - direction ω v‖ ≤ 1+1) :=
    .of_forall ((norm_sub_le ..).trans (add_le_add (norm_dir ..) (norm_dir ..)))
  unfold width
  ugrow [s.big, ang, s.spos]

theorem plane {u v : Hy (V 3)} (hd : ‖v - u‖ ≐[b] p) (hu : ‖u‖ ≐[b] q)
    (hv : ‖v‖ ≐[b] r) :
    r ≲[b] p ∧ q*r/p ≐[b] min q r := by
  have rp : r ≲[b] p := by vgrow! [hd, hu, hv, s.qp]
  have high : p ≲[b] q ∨ p ≲[b] r := by vgrow [hd, hu, hv]
  exact ⟨rp, by ugrow [rp, s.qp, high, cases q r, s.sq, s.sr, s.np]⟩

end Scales

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {d : Hy (Triad I J K)} {a c : Mode}

theorem scales (h : Triad.Good b a c ω d A) : Scales b d.p d.q d.r :=
  ⟨h.budget, h.hp, h.hq, h.hr, h.large, h.order⟩

theorem m_jet (h : Triad.Good b a c ω d A) {ξ : Hy (X → V 3)}
    (ht : Steps b 1 t x) (hz : Steps b 1 z x) (hd : Steps b d.p ξ x)
    (hu : Steps b d.q u x) (hv : Steps b d.r v x) :
    AllJetAt b A (fun y => d.m (t y) (z y) (ξ y) (u y) (v y)) x := by
  have j := h.vertex.good (t x) (z x) (ξ x) (u x) (v x)
  have plot := ht.step.prodMk (hz.step.prodMk (hd.scaled.prodMk (hu.scaled.prodMk hv.scaled)))
  refine (plot.comp_left (j.congr_point (by simp; exact .of_forall rfl))).congr ?_
  filter_upwards [(scales h).np, (scales h).nq, (scales h).nr] with _ hp hq hr
  refine Eventually.of_forall fun y => ?_
  beta_reduce
  rw [smul_inv_smul₀ hp, smul_inv_smul₀ hq, smul_inv_smul₀ hr]
  simp

def plane (d : Triad I J K) (t : ℝ) (z u v : V 3) := d.m t z (v-u) u v

theorem plane_jet (h : Triad.Good b a c ω d A) (rp : d.r ≲[b] d.p)
    (ht : Steps b 1 t x) (hz : Steps b 1 z x)
    (hu : Steps b d.q u x) (hv : Steps b d.r v x) :
    AllJetAt b A (fun y => plane d (t y) (z y) (u y) (v y)) x :=
  m_jet h ht hz ((hv.mono rp).sub (hu.mono (scales h).qp)) hu hv

/-! ## The angular cancellation estimate -/

omit [Freq] in
private theorem cancels_line (d : Triad I J K) (hc : Cancels σ τ ω d.m)
    (t : ℝ) (z : V 3) {u v : V 3} (ha : Aligned σ τ ω u v) (w : V 3) :
    plane d t z u v = 0 ∧
    deriv (fun s : ℝ => plane d t z (u + s • w) v) 0 = 0 := by
  obtain ⟨hd,hu,hv,e,f⟩ := ha
  have h := hc t z (v-u) u hd hu
  rw [sub_add_cancel] at h
  refine ⟨(h hv e f).1, ?_⟩
  have hf : HasDerivAt (fun s : ℝ => u + s • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u
  have hm := (h hv e f).2
  have hk := (hf.const_sub v).prodMk hf
  have hc' := HasFDerivAt.comp_hasDerivAt_of_eq 0 hm hk (by simp)
  simp only [Function.comp_def, sub_add_cancel, zero_apply] at hc'
  exact hc'.deriv

/-- On a plot with nearby exact alignment, the numerator gains a squared width. -/
theorem plane_gain (h : Triad.Good b (.wave σ) (.wave τ) ω d A)
    (rp : d.r ≲[b] d.p)
    (ht : Steps b 1 t x) (hz : Steps b 1 z x)
    (hu : Steps b d.q u x) (hv : Steps b d.r v x)
    (hn : Ev (B ≠ 0)) (hb : B ≲[b] 1)
    {u₀ : Hy (X → V 3)} (hd : AllJetAt b (d.q * B) (fun y => u y - u₀ y) x)
    (ha : Ev (∀ᶠ y in 𝓝 x, Aligned σ τ ω (u₀ y) (v y))) :
    AllJetAt b (A * B^2) (fun y => plane d (t y) (z y) (u y) (v y)) x := by
  have hu₀ : Steps b d.q u₀ x := by
    simpa only [sub_sub_cancel] using hu.sub (.of (hd.mono (by ugrow [hb])))
  let w : Hy (X → V 3) := fun y => B⁻¹ • (u y - u₀ y)
  have hw : AllJetAt b d.q w x := by unfold w; jgrow [hd]
  let f : Hy (X × ℝ → TriMatrix I J K) :=
    fun y => plane d (t y.1) (z y.1) (u₀ y.1 + y.2 • w y.1) (v y.1)
  have hf (r : Hy ℝ) (hr : r ≲[b] B) : AllJetAt b A f (x,r) := by
    have hs : AllJetAt b 1 Prod.snd (x,r) := Steps.snd.jet (by ugrow [hr.trans hb])
    refine plane_jet h rp (ht.lift _) (hz.lift _) ((hu₀.lift _).plus (.of ?_)) (hv.lift _)
    jgrow [hs, jet_lift r hw]
  refine (jet_taylor hf).congr ?_
  filter_upwards [hn, ha, h.cancels σ τ rfl rfl] with _ hn ha hc
  filter_upwards [ha] with y hy
  have e := cancels_line _ hc (t y) (z y) hy (w y)
  unfold f
  rw [zero_smul, add_zero, e.1, e.2, smul_zero, sub_zero, sub_zero]
  unfold w
  rw [smul_inv_smul₀ hn, add_sub_cancel]

/-! ## Gap control -/

abbrev Medium := ℝ × V 3 → Disp

section
omit [Freq]

variable {D : Hy Medium} {g : Hy Gen}

def imag : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM

theorem norm_imag (z : ℝ) : ‖imag z‖ = |z| := by
  change ‖Complex.I * (z : ℂ)‖ = _
  simp

/-- Pull the coherence equality back along a plot. -/
theorem wave_germ (h : Coherent b (.wave τ) p D g (t x) (z x) (u x))
    (ht : Steps b 1 t x) (hz : Steps b 1 z x) (hu : Steps b p u x) :
    Ev (∀ᶠ y in 𝓝 x, g (t y) (z y,u y) = imag (phase (D (t y,z y)) τ (u y))) := by
  simp only [Coherent] at h
  filter_upwards [h, ht.cont, hz.cont, hu.cont] with _ h ht hz hu
  exact (pair_tends ht (pair_tends hz hu)).eventually h

theorem wave_real {t : Hy ℝ} {z u : Hy (V 3)}
    (h : Coherent b (.wave τ) p D g t z u) : Ev ((g t (z,u)).re = 0) := by
  simp only [Coherent] at h
  refine h.mono fun h => ?_
  have e : g t (z,u) = _ := h.self_of_nhds
  rw [e]
  simp

theorem generator_real {t : Hy ℝ} {z u : Hy (V 3)}
    (h : Coherent b a p D g t z u) : Ev ((g t (z,u)).re ≤ 0) := by
  cases a with
  | wave => exact (wave_real h).mono fun h => h.le
  | damp =>
    simp only [Coherent] at h
    exact h.1.mono fun h => h.le

def Wave (a : Mode) : Prop := a = .wave a.orient

/-- Replacing a damped mode by the wave formula costs at most the local
real-part scale. Thus we can use the same triangle identity as for waves. -/
theorem replacement (hg : GenGood b p g) (h : Coherent b a p D g (t x) (z x) (u x))
    (e : Elliptic b (fun y => D (t y,z y)) x)
    (ht : Steps b 1 t x) (hz : Steps b 1 z x) (hu : Radial b p u x)
    (real : (g (t x) (z x,u x)).re ≲[b] B) :
    AllJetAt b B (fun y =>
      g (t y) (z y,u y) - imag (phase (D (t y,z y)) a.orient (u y))) x ∧
    (B ≺[b] p → Wave a) := by
  cases a with
  | wave τ =>
    exact ⟨AllJetAt.zero.congr ((wave_germ h ht hz (.of hu.jet)).mono fun h =>
      h.mono fun _ e => sub_eq_zero.mpr e), fun _ => rfl⟩
  | damp =>
    simp only [Coherent] at h
    have le := h.2.trans real
    exact ⟨((gen_jet hg hu.nz ht hz (.of hu.jet)).sub
      ((e.phase_jet true hu).map imag)).mono le,
      fun h => (h le).elim⟩

end

def Active (d : Triad I J K) (t : ℝ) (z u v : V 3) : Prop :=
  (t,z,v-u,u,v) ∈ locus d.m

theorem context_at (h : Triad.Good b a c ω d A) {t : Hy ℝ} {z u v : Hy (V 3)}
    (ha : Ev (Active d t z u v)) :
    ∃ D : Hy Medium,
      Elliptic b D (t,z) ∧
      Coherent b a d.p D d.f t z (v-u) ∧
      Coherent b c d.q D d.g t z u ∧
      Coherent b (.wave ω) d.r D d.h t z v := by
  obtain ⟨D,hD,pos,f,g,k⟩ := h.agrees (t := t) (x := z) (ξ := v-u) (η := u)
    (by simpa only [sub_add_cancel, Active] using ha)
  simp only [sub_add_cancel] at k
  exact ⟨D, ⟨hD,pos⟩, f,g,k⟩

def cost (d : Triad I J K) (t : ℝ) (z u v : V 3) := 1 + ‖d.gap t z u v‖

/-- Gap versus the triangle defect. -/
theorem corrected (h : Triad.Good b a c ω d A)
    (ht : Steps b 1 t x) (hz : Steps b 1 z x)
    (hu : Radial b d.q u x) (hv : Radial b d.r v x)
    (hw : Radial b d.p (fun y => v y-u y) x)
    (ha : Ev (Active d (t x) (z x) (u x) (v x))) :
    let G : Hy ℝ := cost d (t x) (z x) (u x) (v x)
    (G ≺[b] d.s → Wave a ∧ Wave c) ∧
    ∃ D : Hy (X → Disp),
      Elliptic b D x ∧
      AllJetAt b G (fun y =>
        d.gap (t y) (z y) (u y) (v y) -
          imag (deficit a.orient c.orient ω (D y) (u y) (v y))) x := by
  intro G
  obtain ⟨D,e,f,g,k⟩ := context_at h ha
  have e' : Elliptic b (fun y => D (t y,z y)) x :=
    ⟨(ht.pair hz).pull e.jet, e.root⟩
  have hy : (d.gap (t x) (z x) (u x) (v x)).re ≲[b] G := by
    unfold G cost
    vgrow []
  simp only [Triad.gap, Complex.sub_re, Complex.add_re] at hy
  obtain ⟨rf,rg⟩ : (d.f (t x) (z x,v x-u x)).re ≲[b] G ∧
      (d.g (t x) (z x,u x)).re ≲[b] G := by
    ugrow [hy, generator_real f, generator_real g, wave_real k]
  obtain ⟨jf,wf⟩ := replacement h.fst f e' ht hz hw rf
  obtain ⟨jg,wg⟩ := replacement h.snd g e' ht hz hu rg
  obtain ⟨jk,-⟩ := replacement (B := G) h.out k e' ht hz hv (by ugrow [wave_real k])
  refine ⟨fun hG => ⟨wf ?_, wg ?_⟩, _, e', ?_⟩
  · unfold Triad.s at hG; ugrow [hG, (scales h).sp]
  · unfold Triad.s at hG; ugrow [hG, (scales h).sq]
  · refine ((jf.add jg).sub jk).congr (.of_forall (Eventually.of_forall fun y => ?_))
    beta_reduce
    rw [Triad.gap, deficit_phase, map_sub, map_sub, Mode.orient]
    abel

attribute [irreducible] imag
attribute [local irreducible] Triad.gap

/-- Smooth estimate at the gap scale `G = 1 + ‖gap‖`; numerator gains the
corresponding factor `G/s` in the small gap case, by angular cancellation. -/
theorem balance (h : Triad.Good b a c ω d A)
    (ht : Steps b 1 t x) (hz : Steps b 1 z x)
    (hu : Steps b d.q u x) (hv : Steps b d.r v x)
    (ha : Ev (Active d (t x) (z x) (u x) (v x)))
    (warm : Wave a → Wave c → WarmPlot b c.orient ω d.q d.r u v x) :
    let G : Hy ℝ := cost d (t x) (z x) (u x) (v x)
    AllJetAt b G (fun y => d.gap (t y) (z y) (u y) (v y)) x ∧
    AllJetAt b ((A/d.s)*G) (fun y => plane d (t y) (z y) (u y) (v y)) x := by
  unfold Triad.s
  intro G
  have s := scales h
  obtain ⟨w,us,vs⟩ := h.vertex.supp ha
  obtain ⟨rp,ratio⟩ := s.plane w us vs
  have hs := s.spos
  have hw := (hv.mono rp).sub (hu.mono s.qp)
  have coarse := plane_jet h rp ht hz hu hv
  by_cases high : d.p ≲[b] G
  · have jf := gen_jet h.fst s.np ht hz hw
    have jg := (gen_jet h.snd s.nq ht hz hu).mono s.qp
    have jh := (gen_jet h.out s.nr ht hz hv).mono rp
    unfold Triad.gap
    exact ⟨((jf.add jg).sub jh).mono high, coarse.mono (by ugrow [hs, s.sp.trans high])⟩
  have ur := Radial.of_var s.nq us hu.step
  have vr := Radial.of_var s.nr vs hv.step
  have wr := Radial.of_var (u := fun y => v y - u y) s.np w hw.step
  obtain ⟨waves,D,e,corr⟩ := corrected h ht hz ur vr wr ha
  let F : Hy (X → ℝ) := fun y => deficit a.orient c.orient ω (D y) (u y) (v y)
  have low : F x ≲[b] G := by
    have hy : ‖d.gap (t x) (z x) (u x) (v x)‖ ≲[b] G := by unfold G cost; ugrow []
    have hx : ‖d.gap (t x) (z x) (u x) (v x) - imag (F x)‖ ≲[b] G := corr.val
    have he : Ev (‖imag (F x)‖ = |F x|) := .of_forall (norm_imag _)
    vgrow! [hy, hx, he]
  have branch : F x ≺[b] d.p := by ugrow [low, high]
  suffices stronger : AllJetAt b G F x ∧ AllJetAt b ((A/min d.q d.r)*G)
      (fun y => plane d (t y) (z y) (u y) (v y)) x by
    refine ⟨?_, stronger.2⟩
    simpa only [F, sub_add_cancel] using corr.add (stronger.1.map imag)
  by_cases middle : min d.q d.r ≲[b] G
  · have ang := (ur.dir c.orient).sub (vr.dir ω)
    have j := (triangle e wr ur vr s.qp rp branch ang).1
    exact ⟨j.mono (by ugrow [ratio.1.trans middle]), coarse.mono (by ugrow [middle, hs])⟩
  obtain ⟨wa,wc⟩ := waves middle
  obtain ⟨j,k,u₀,diff,aligned⟩ :=
    triangle e wr ur vr s.qp rp branch (warm wa wc).directions
  let W : Hy ℝ := width c.orient ω (min d.q d.r) (u x) (v x)
  have one : 1 ≲[b] G := by unfold G cost; ugrow []
  have gain : min d.q d.r * W^2 ≲[b] G := by
    unfold W width
    ugrow [k.trans low, one, hs, ratio]
  have tg : Triad.Good b (.wave a.orient) (.wave c.orient) ω d A := by
    rwa [← wa, ← wc]
  have est := plane_gain tg rp ht hz hu hv
    ((s.width_pos ..).mono fun h => h.ne') (s.width_le ..) diff aligned
  unfold W at gain
  exact ⟨j.mono ((ratio.1.mul .rfl).trans gain), est.mono (by ugrow [gain, hs])⟩

/-! ## Phase division -/

section
omit [Freq]

variable [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]

theorem jet_scale {z : Hy (X → ℂ)} (hz : AllJetAt b A z x) (hf : AllJetAt b B f x) :
    AllJetAt b (A*B) (fun y => z y • f y) x :=
  hz.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) hf

def den (z : ℂ) : ℂ := ((1 + Complex.normSq z : ℝ) : ℂ)

theorem reg_error (z : ℂ) : 1 - z * Triad.regularize z = (den z)⁻¹ := by
  have hz : den z ≠ 0 := by
    unfold den
    rw [Complex.normSq_eq_norm_sq]
    exact_mod_cast (by positivity : 1 + ‖z‖^2 ≠ 0)
  change 1 - z * (conj z / den z) = _
  rw [← mul_div_assoc, Complex.mul_conj, one_sub_div hz, ← one_div]
  unfold den
  simp

theorem reg_jet {z : Hy (X → ℂ)} (hz : AllJetAt b (1 + ‖z x‖) z x)
    (hf : AllJetAt b (B*(1 + ‖z x‖)) f x) :
    AllJetAt b B (fun y => Triad.regularize (z y) • f y) x ∧
    AllJetAt b B (fun y => f y - z y • Triad.regularize (z y) • f y) x := by
  let G : Hy ℝ := 1 + ‖z x‖
  have hc : AllJetAt b G (fun y => conj (z y)) x :=
    hz.map Complex.conjCLE.toContinuousLinearMap
  have hd : AllJetAt b (G^2) (fun y => den (z y)) x := by
    simp only [den, Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj]
    unfold G at *
    jgrow [hz, hc]
  have le : 1 ≲[b] G := by unfold G; ugrow []
  have size : G^2 ≲[b] ‖den (z x)‖ := by
    simp only [G, den, Complex.norm_real, Real.norm_eq_abs, Complex.normSq_eq_norm_sq]
    ugrow []
  have hi : AllJetAt b (G^2)⁻¹ (fun y => (den (z y))⁻¹) x := by jgrow [hd, le, size]
  constructor
  · have hr := (jet_scale (hc.mul hi) hf).mono (B := B) (by unfold G; ugrow [])
    simpa only [Triad.regularize, den, div_eq_mul_inv] using hr
  · refine ((jet_scale hi hf).mono (B := B) (by unfold G; ugrow [])).congr ?_
    exact .of_forall (Eventually.of_forall fun y => by
      beta_reduce
      rw [← reg_error, sub_smul, one_smul, mul_smul])

end

abbrev Quad := ℝ × V 3 × V 3 × V 3
abbrev Symbol (Y : Type) := ℝ → V 3 → V 3 → V 3 → Y

def test {Y : Type} (c : Symbol Y) (q : Quad) : Y := c q.1 q.2.1 q.2.2.1 q.2.2.2

def residue (d : Triad I J K) : Symbol (TriMatrix I J K) :=
  fun t z u v => plane d t z u v - d.gap t z u v • d.core t z u v

omit [Freq] [Fintype I] [Fintype J] [Fintype K] in
theorem dark {d : Triad I J K} {t : ℝ} {z u v : V 3}
    (h : ¬Active d t z u v) :
    test d.core =ᶠ[𝓝 (t,z,u,v)] 0 ∧ test (residue d) =ᶠ[𝓝 (t,z,u,v)] 0 := by
  have f := continuousAt_fst (p := (t,z,u,v))
  have s := continuousAt_snd (p := (t,z,u,v))
  have w := s.snd
  have e := pair_tends f (pair_tends s.fst (pair_tends (w.snd.sub w.fst) w))
  have k : test (plane d) =ᶠ[𝓝 (t,z,u,v)] 0 :=
    e.eventually (notMem_tsupport_iff_eventuallyEq.mp h)
  simp only [test, plane, residue, Triad.core, EventuallyEq, Pi.zero_apply] at k ⊢
  exact ⟨k.mono fun _ h => by rw [h, smul_zero],
    k.mono fun _ h => by rw [h, smul_zero, smul_zero, sub_zero]⟩

/-- Local version of the angular symbol estimate. The `warm` argument,
controlling the direction difference, is needed only in the all-wave case
on active frequencies. -/
theorem core_and_residue (h : Triad.Good b a c ω d A)
    (ht : Steps b 1 t x) (hz : Steps b 1 z x)
    (hu : Steps b d.q u x) (hv : Steps b d.r v x)
    (warm : Ev (Active d (t x) (z x) (u x) (v x)) → Wave a → Wave c →
      WarmPlot b c.orient ω d.q d.r u v x) :
    AllJetAt b (A/d.s) (fun y => d.core (t y) (z y) (u y) (v y)) x ∧
    AllJetAt b (A/d.s) (fun y => residue d (t y) (z y) (u y) (v y)) x := by
  by_cases ha : Ev (Active d (t x) (z x) (u x) (v x))
  · unfold residue Triad.core
    obtain ⟨gap,m⟩ := balance h ht hz hu hv ha (warm ha)
    exact reg_jet gap m
  have ct : Ev (ContinuousAt (fun y => (t y, z y, u y, v y)) x) := by
    filter_upwards [ht.cont, hz.cont, hu.cont, hv.cont] with _ a c e f
    exact pair_tends a (pair_tends c (pair_tends e f))
  refine ⟨AllJetAt.zero.congr ?_, AllJetAt.zero.congr ?_⟩
  · filter_upwards [ct, ev_not.mpr ha] with _ c n
    exact c.eventually (dark n).1
  · filter_upwards [ct, ev_not.mpr ha] with _ c n
    exact c.eventually (dark n).2

theorem heat (h : Triad.Good b a c ω d A) :
    Warm b c.orient ω d.q d.r (A/d.s) d.core := by
  intro _ _ _ _ t z u v x ht hz hp
  exact (core_and_residue h ht hz (.of hp.good_u) (.of hp.good_v) (fun _ _ _ => hp)).1

/-! ## Tangency

To compose symbols we need control of linear combinations of
`∂u(core)` and `∂v(core)` along generator coefficients. We obtain
it by a joint deformation of the directions on warm plots.
-/

section
omit [Freq]

/-- Warm plot extended to arbitrary center frequencies (no angular test
unless both frequencies are at scale). -/
structure Window (b : Budget) (τ ω : Bool) (q r : Hy ℝ)
    (t : Hy (X → ℝ)) (z u v : Hy (X → V 3)) (x : Hy X) : Prop where
  ht : Steps b 1 t x
  hz : Steps b 1 z x
  hu : Steps b q u x
  hv : Steps b r v x
  angle : Radial b q u x → Radial b r v x →
    AllJetAt b (width τ ω (min q r) (u x) (v x)) (fun y => direction τ (u y) - direction ω (v y)) x

theorem Window.micro (ht : Steps b 1 t x) (hz : Steps b 1 z x)
    (hu : Steps b (B*q) u x) (hv : Steps b (B*r) v x)
    (hb : B ≲[b] (Real.sqrt (min q r))⁻¹) (hb' : B ≲[b] 1) :
    Window b τ ω q r t z u v x :=
  ⟨ht, hz, hu.mono (by ugrow [hb']), hv.mono (by ugrow [hb']),
    fun h k => (WarmPlot.microscopic h k hu.step hv.step hb).directions⟩

theorem Steps.chain {g : Hy (Y → Z)} (hf : Steps b 1 f x) (hg : Steps b A g (f x)) :
    Steps b A (fun y => g (f y)) x :=
  hf.pull hg.step

theorem Steps.center {y : Hy X} (hf : Steps b A f x) (e : Ev (x = y)) :
    Steps b A f y :=
  (hf.step.congr_point e).congr (e.mono fun e => by rw [e])

theorem rad_step (h : Steps b q u x) (hn : Ev (q ≠ 0)) (hs : ‖u x‖ ≐[b] q) :
    Radial b q u x := .of_var hn hs h.step

theorem Window.pull (h : Window b τ ω q r t z u v x) {g : Hy (Y → X)} {y : Hy Y}
    (hg : Steps b 1 g y) (e : Ev (x = g y)) :
    Window b τ ω q r (fun s => t (g s)) (fun s => z (g s))
      (fun s => u (g s)) (fun s => v (g s)) y := by
  refine ⟨hg.chain (h.ht.center e), hg.chain (h.hz.center e),
    hg.chain (h.hu.center e), hg.chain (h.hv.center e), fun hu hv => ?_⟩
  have us : ‖u x‖ ≐[b] q := by
    ugrow [hu.size, show Ev (‖u x‖ = ‖u (g y)‖) from e.mono fun e => by rw [e]]
  have vs : ‖v x‖ ≐[b] r := by
    ugrow [hv.size, show Ev (‖v x‖ = ‖v (g y)‖) from e.mono fun e => by rw [e]]
  have a := h.angle (rad_step h.hu hu.nz us) (rad_step h.hv hv.nz vs)
  refine (hg.pull (a.congr_point e)).mono ?_
  ugrow [show Ev (width τ ω (min q r) (u x) (v x) =
    width τ ω (min q r) (u (g y)) (v (g y))) from e.mono fun e => by rw [e]]

theorem Window.lift (h : Window b τ ω q r t z u v x) (r₀ : Hy ℝ) :
    Window b τ ω q r (fun y => t y.1) (fun y => z y.1)
      (fun y => u y.1) (fun y => v y.1) (x,r₀) :=
  h.pull .fst (.of_forall rfl)

theorem Steps.proj₁ {f : Hy (X → Y × Z)} (h : Steps b A f x) :
    Steps b A (fun y => (f y).1) x := h.step.fst

theorem Steps.proj₂ {f : Hy (X → Y × Z)} (h : Steps b A f x) :
    Steps b A (fun y => (f y).2) x := h.step.snd

end

theorem Scales.mini (s : Scales b p q r) :
    1 ≲[b] (Real.sqrt (min q r))⁻¹ * q ∧ 1 ≲[b] (Real.sqrt (min q r))⁻¹ * r ∧
    (Real.sqrt (min q r))⁻¹ ≲[b] 1 := by ugrow [s.spos, s.sq, s.sr, s.big]

theorem standard_plot (s : Scales b p q r) (x : Hy Quad) :
    Window b τ ω q r Prod.fst (fun y => y.2.1) (fun y => y.2.2.1) (fun y => y.2.2.2) x := by
  have k := (Steps.id (b := b) (x := x)).proj₂
  exact .micro .fst k.proj₁ (k.proj₂.proj₁.mono s.mini.1) (k.proj₂.proj₂.mono s.mini.2.1)
    .rfl s.mini.2.2

theorem Window.core_res (w : Window b c.orient ω d.q d.r t z u v x)
    (h : Triad.Good b a c ω d A) :
    AllJetAt b (A/d.s) (fun y => d.core (t y) (z y) (u y) (v y)) x ∧
    AllJetAt b (A/d.s) (fun y => residue d (t y) (z y) (u y) (v y)) x := by
  refine core_and_residue h w.ht w.hz w.hu w.hv fun ha _ _ => ?_
  obtain ⟨-,us,vs⟩ := h.vertex.supp ha
  have hu := rad_step w.hu (scales h).nq us
  have hv := rad_step w.hv (scales h).nr vs
  exact ⟨us,vs,hu.jet,hv.jet,w.angle hu hv⟩

theorem core_diff (h : Triad.Good b a c ω d A) : Ev (Differentiable ℝ (test d.core)) := by
  change Ev (∀ y, DifferentiableAt ℝ (test d.core) y)
  exact ev_forall.mpr fun y => (jet_C1 ((standard_plot (scales h) y).core_res h).1).mono
    fun k => k.differentiableAt one_ne_zero

def slope (d : Triad I J K) (t : ℝ) (z u v : V 3) := fderiv ℝ (test d.core) (t,z,u,v)

omit [Freq] in
theorem slope_line {d : Triad I J K} (h : Differentiable ℝ (test d.core))
    (t : ℝ) (z u v : V 3) (τ : ℝ) (e g : V 3) :
    HasDerivAt (fun s => d.core (t+s*τ) z (u+s • e) (v+s • g))
      (slope d t z u v (τ,0,e,g)) 0 := by
  have a : HasDerivAt (fun s : ℝ => (t,z,u,v) + s • (τ,(0:V 3),e,g)) (τ,0,e,g) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (τ,(0:V 3),e,g)).const_add (t,z,u,v)
  have k := (h (t,z,u,v)).hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp)
  rw [Function.comp_def] at k
  change HasDerivAt (fun s => d.core (t+s*τ) (z+s • 0) (u+s • e) (v+s • g)) _ _ at k
  simp only [smul_zero, add_zero] at k
  exact k

omit [Freq] in
theorem slope_both {d : Triad I J K} (h : Differentiable ℝ (test d.core))
    (t : ℝ) (z u v e g : V 3) :
    HasDerivAt (fun s : ℝ => d.core t z (u+s • e) (v+s • g)) (slope d t z u v (0,0,e,g)) 0 := by
  simpa only [mul_zero, add_zero] using slope_line h t z u v 0 e g

attribute [irreducible] slope

section
omit [Freq]

/-- The frequency motion induced by the wave generator, at a direction. -/
def flow (L : ℂ →L[ℝ] V 3) (D : Disp) (a : ℝ) (e : V 3) : V 3 :=
  e + a • L (imag (phase D true e))

variable (L : ℂ →L[ℝ] V 3)

theorem flow_dir {u : V 3} (hu : u ≠ 0) (D : Disp) (a : ℝ) :
    direction τ (u + a • L (imag (phase D τ u))) =
      direction true (flow L D a (direction τ u)) := by
  rw [← dir_ray (radius_branch τ hu), flow, smul_add, turn, phase_dir D τ u]
  rw [← smul_eq_mul, map_smul, map_smul, smul_comm a]

variable {D : Hy (X → Disp)} {n : Hy (X → ℝ)}
  (e : Elliptic b D x) (hn : AllJetAt b 1 n x) (n0 : Ev (n x = 0))
include e hn n0

theorem flow_rad (hu : Radial b 1 u x) :
    Radial b 1 (fun y => flow L (D y) (n y) (u y)) x := by
  refine ⟨hu.nz, ?_, ?_⟩
  · have h : Ev (flow L (D x) (n x) (u x) = u x) :=
      n0.mono fun h => by rw [flow, h, zero_smul, add_zero]
    vgrow [h, hu.size]
  · unfold flow
    jgrow [hu.jet, hn, ((e.phase_jet true hu).map imag).map L]

theorem flow_angle (hu : Radial b 1 u x) (hv : Radial b 1 v x)
    (diff : AllJetAt b B (fun y => u y - v y) x) :
    AllJetAt b B (fun y => direction true (flow L (D y) (n y) (u y)) -
      direction true (flow L (D y) (n y) (v y))) x := by
  have h : AllJetAt b B
      (fun y => flow L (D y) (n y) (u y) - flow L (D y) (n y) (v y)) x := by
    simp only [flow, add_sub_add_comm, ← smul_sub, ← map_sub]
    jgrow [diff, hn, ((e.phase_diff true hu hv diff).map imag).map L]
  simpa only [div_one] using (flow_rad L e hn n0 hu).dir_sub (flow_rad L e hn n0 hv) true h

end

variable {z' : Hy (X → V 3)}

theorem deformed (h : Triad.Good b a c ω d A) (L : ℂ →L[ℝ] V 3)
    (w : Window b c.orient ω d.q d.r t z u v x)
    (hz : Steps b 1 z' x) (same : Ev (z' x = z x))
    {n : Hy (X → ℝ)} (hn : AllJetAt b 1 n x) (n0 : Ev (n x = 0)) :
    AllJetAt b (A/d.s) (fun y => d.core (t y) (z y)
      (u y + n y • L (d.g (t y) (z' y, u y)))
      (v y + n y • L (d.h (t y) (z' y, v y)))) x := by
  let U : Hy (X → V 3) := fun y => u y + n y • L (d.g (t y) (z' y, u y))
  let R : Hy (X → V 3) := fun y => v y + n y • L (d.h (t y) (z' y, v y))
  have ue : Ev (U x = u x) := n0.mono fun h => by unfold U; rw [h, zero_smul, add_zero]
  have ve : Ev (R x = v x) := n0.mono fun h => by unfold R; rw [h, zero_smul, add_zero]
  have s := scales h
  have su : Steps b d.q U x := w.hu.plus (Steps.of (by
    jgrow [hn, (gen_jet h.snd s.nq w.ht hz w.hu).map L]))
  have sv : Steps b d.r R x := w.hv.plus (Steps.of (by
    jgrow [hn, (gen_jet h.out s.nr w.ht hz w.hv).map L]))
  refine (core_and_residue h w.ht w.hz su sv (fun ha _ cw => ?_)).1
  have ha' : Ev (Active d (t x) (z' x) (u x) (v x)) := by
    filter_upwards [same, ue, ve, ha] with _ s u v ha
    rwa [s, ← u, ← v]
  obtain ⟨-,us,vs⟩ := h.vertex.supp ha'
  obtain ⟨-,Usize,Rsize⟩ := h.vertex.supp ha
  refine ⟨Usize, Rsize, su.jet Usize.1, sv.jet Rsize.1, ?_⟩
  have hu := rad_step w.hu s.nq us
  have hv := rad_step w.hv s.nr vs
  have ang := w.angle hu hv
  obtain ⟨D,e,-,ug,vg⟩ := context_at h ha'
  replace ug : Coherent b (.wave c.orient) d.q D d.g (t x) (z' x) (u x) := by rwa [← cw]
  have e' : Elliptic b (fun y => D (t y,z' y)) x :=
    ⟨(w.ht.pair hz).pull e.jet, e.root⟩
  have fa := flow_angle L e' hn n0 (dir_rad c.orient hu) (dir_rad ω hv) ang
  refine (fa.mono ?_).congr ?_
  · have we : Ev (width c.orient ω (min d.q d.r) (U x) (R x) =
        width c.orient ω (min d.q d.r) (u x) (v x)) := by
      filter_upwards [ue,ve] with _ e f
      rw [e,f]
    ugrow [we]
  · filter_upwards [wave_germ ug w.ht hz w.hu, wave_germ vg w.ht hz w.hv,
      jet_near hu.jet hu.ne, jet_near hv.jet hv.ne] with _ a c f g
    filter_upwards [a,c,f,g] with y a c f g
    unfold U R
    rw [a,c, flow_dir _ f, flow_dir _ g]

theorem pairedReal (h : Triad.Good b a c ω d A) (L : ℂ →L[ℝ] V 3)
    (w : Window b c.orient ω d.q d.r t z u v x)
    (hz : Steps b 1 z' x) (same : Ev (z' x = z x)) :
    AllJetAt b (A/d.s) (fun y => slope d (t y) (z y) (u y) (v y)
      (0,0,L (d.g (t y) (z' y,u y)),L (d.h (t y) (z' y,v y)))) x := by
  have n : AllJetAt b 1 Prod.snd (x,(0 : ℝ)) := Steps.snd.jet (by change ‖(0:ℝ)‖ ≲[b] 1; ugrow [])
  have j := jet_vertical (deformed h L (w.lift 0) (hz.lift 0) same n (.of_forall rfl))
  exact j.congr ((core_diff h).mono fun h => Eventually.of_forall fun y =>
    (slope_both h ..).deriv.symm)

section
omit [Freq]

private theorem complex_pair [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    (M : Quad →L[ℝ] Y) (e : V 3) (a b : ℂ) :
    a • M (0,0,e,0) + b • M (0,0,0,e) =
    M (0,0,a.re • e,b.re • e) + Complex.I • M (0,0,a.im • e,b.im • e) := by
  have cast (a : ℝ) (x : Y) : (a : ℂ) • x = a • x := by
    have z : (a : ℂ) = a • (1 : ℂ) := by simp
    rw [z, smul_assoc, one_smul]
  have expand (a : ℂ) (x : Y) :
      a • x = a.re • x + Complex.I • (a.im • x) := by
    calc
      _ = ((a.re : ℂ) + Complex.I * a.im) • x := by rw [mul_comm, Complex.re_add_im]
      _ = _ := by rw [add_smul, mul_smul, cast, cast]
  have split (u v : ℝ) : M (0,0,u • e,v • e) = u • M (0,0,e,0) + v • M (0,0,0,e) := by
    rw [← M.map_smul, ← M.map_smul, ← map_add]
    congr 1
    simp
  rw [expand a, expand b, split, split, add_add_add_comm, smul_add]

end

/-- Tangency estimate. The two independent frequencies contribute with the
**same** sign. We allow a separate spatial variable in the coefficients (equal
to the other at the center only); thus can also differentiate in that variable. -/
theorem paired (h : Triad.Good b a c ω d A) (e : V 3)
    (w : Window b c.orient ω d.q d.r t z u v x)
    (hz : Steps b 1 z' x) (same : Ev (z' x = z x)) :
    AllJetAt b (A/d.s) (fun y =>
      d.g (t y) (z' y,u y) • slope d (t y) (z y) (u y) (v y) (0,0,e,0) +
      d.h (t y) (z' y,v y) • slope d (t y) (z y) (u y) (v y) (0,0,0,e)) x := by
  simp only [complex_pair]
  refine (pairedReal h (Complex.reCLM.smulRight e) w hz same).add ?_
  have j := pairedReal h (Complex.imCLM.smulRight e) w hz same
  exact j.map (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal
