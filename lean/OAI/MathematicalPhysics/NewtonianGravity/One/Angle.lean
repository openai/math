module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Code
public import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Angular costs

Coordinates along and perpendicular to an axis. Cost of constraints
on angular momentum, treating it as a linear function of velocities.
Cost of positions taking into account lever arms.

Also a shell area estimate via chords (`Code.chord`).
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Ul Module

namespace FastEntropy

-- The leaf instance for products involving vectors
scoped instance (priority := high) (d : ℕ) : Dim (V d) :=
  show FiniteDimensional ℝ (V d) from inferInstance

end FastEntropy

open scoped Gauge RealInnerProductSpace FastEntropy FastNormed

variable {d : ℕ}

namespace Axis

/-! ## Transverse coordinates

We choose transverse projection maps characterized here just by linearity
and Pythagoras. They exist by taking an orthonormal basis of the orthogonal
complement. No joint regularity needed as the axis varies; when we use these
coordinates the axis is fixed.
-/

open Submodule

private theorem exists_proj {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = d) (v : E) :
    ∃ p : E →L[ℝ] V (d-1), ‖v‖ = 1 → ∀ x, ‖x‖ ^ 2 = ⟪v, x⟫ ^ 2 + ‖p x‖ ^ 2 := by
  by_cases hv : v = 0
  · refine ⟨0, fun h => ?_⟩
    rw [hv, norm_zero] at h
    exact (zero_ne_one h).elim
  have dp : 0 < finrank ℝ E := finrank_pos_iff.mpr ⟨v, 0, hv⟩
  have : Fact (finrank ℝ E = d - 1 + 1) := ⟨by omega⟩
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d-1) hv).repr
  refine ⟨e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ℝ ∙ v)ᗮ.orthogonalProjectionOnto, fun h x => ?_⟩
  change _ = _ + ‖e _‖ ^ 2
  rw [e.norm_map, norm_sq_eq_add_norm_sq_starProjection x (ℝ ∙ v),
    starProjection_unit_singleton ℝ h, norm_smul, h, mul_one, Real.norm_eq_abs, sq_abs]
  rfl

@[no_expose]
def proj (v : V d) : V d →L[ℝ] V (d-1) :=
  (exists_proj finrank_euclideanSpace_fin v).choose

theorem proj_spec {v : V d} (h : ‖v‖ = 1) (x : V d) :
    ‖x‖ ^ 2 = ⟪v, x⟫ ^ 2 + ‖proj v x‖ ^ 2 :=
  (exists_proj finrank_euclideanSpace_fin v).choose_spec h x

end Axis

variable [World]

/-- A unit vector; we use longitudinal and transverse coordinates
relative to such a vector. -/
structure Axis (d : ℕ) where
  dir : Ul (V d)
  unit : un dir = 1

namespace Axis

variable (a : Axis d)

/-- Longitudinal coordinate. -/
@[ultra] def long (x : Ul (V d)) := inn a.dir x

/-- Transverse coordinates. -/
@[ultra] def tang (x : Ul (V d)) := std (fun v x => proj v x) a.dir x

theorem norm_sq (x : Ul (V d)) :
    un x ^ 2 = a.long x ^ 2 + un (a.tang x) ^ 2 := by
  transfer [a.unit]
  exact fun h => proj_spec h _

include a in
theorem pos : 0 < d := by
  rcases d with _ | d
  · have : a.dir = 0 := by transfer; exact Subsingleton.elim ..
    have hu := a.unit
    rw [this, un_zero] at hu
    exact (zero_ne_one hu).elim
  · exact Nat.succ_pos d

theorem long_le (x : Ul (V d)) : |a.long x| ≤ un x := by
  simpa only [a.unit, one_mul, long] using inn_abs_le a.dir x

theorem tang_le (x : Ul (V d)) : un (a.tang x) ≤ un x :=
  le_of_sq_le_sq (by rw [a.norm_sq x]; exact le_add_of_nonneg_left (sq_nonneg _)) (un_nonneg _)

@[trop_rule]
theorem unit_rule : Trop.Rule (un a.dir) (un a.dir = 1) := a.unit

@[trop_rule]
theorem long_rule (x : Ul (V d)) :
    Trop.Rule (a.long x) (|a.long x| ≤ un x) := a.long_le x

@[trop_rule]
theorem tang_rule (x : Ul (V d)) :
    Trop.Rule (un (a.tang x)) (un (a.tang x) ≤ un x) := a.tang_le x

theorem long_zero : a.long 0 = 0 := by
  transfer; exact inner_zero_right ..

theorem long_add (x y : Ul (V d)) : a.long (x + y) = a.long x + a.long y := by
  transfer; exact inner_add_right ..

theorem long_sub (x y : Ul (V d)) : a.long (x - y) = a.long x - a.long y := by
  transfer; exact inner_sub_right ..

theorem long_smul (c : Ul ℝ) (x : Ul (V d)) : a.long (c • x) = c * a.long x := by
  transfer; exact real_inner_smul_right ..

theorem tang_zero : a.tang 0 = 0 := by
  transfer; exact ContinuousLinearMap.map_zero ..

theorem tang_add (x y : Ul (V d)) : a.tang (x + y) = a.tang x + a.tang y := by
  transfer; exact ContinuousLinearMap.map_add ..

theorem tang_sub (x y : Ul (V d)) : a.tang (x - y) = a.tang x - a.tang y := by
  transfer; exact ContinuousLinearMap.map_sub ..

theorem tang_smul (c : Ul ℝ) (x : Ul (V d)) : a.tang (c • x) = c • a.tang x := by
  transfer; exact ContinuousLinearMap.map_smul ..

theorem norm_tang (x : Ul (V d)) :
    un (a.tang x) = un (uwedge a.dir x) := by
  refine (sq_eq_sq₀ (un_nonneg _) (un_nonneg _)).mp ?_
  rw [un_uwedge_sq, a.unit, one_pow, one_mul, a.norm_sq x, long, add_sub_cancel_left]

theorem tang_dir : a.tang a.dir = 0 := by
  rw [← un_eq_zero, norm_tang, uwedge_self, un_zero]

theorem long_dir : a.long a.dir = 1 := by
  rw [long, inn_self, a.unit, one_pow]

theorem of_tang_zero {x : Ul (V d)} (h : a.tang x = 0) :
    x = a.long x • a.dir := by
  have he := a.norm_sq (x - a.long x • a.dir)
  rw [long_sub, tang_sub, h, long_smul, tang_smul, tang_dir, smul_zero, long_dir,
    mul_one, sub_self, sub_self, un_zero] at he
  exact sub_eq_zero.mp (un_eq_zero.mp (by trop [he]))

theorem of_tang_eq {x y : Ul (V d)} (h : a.tang x = a.tang y) :
    x - y = a.long (x - y) • a.dir :=
  a.of_tang_zero (by rw [tang_sub, h, sub_self])

/-- a points along x (any direction allowed at zero). -/
@[ultra] def Along (x : Ul (V d)) := un x • a.dir = x

theorem exists_along_of_ne {x : Ul (V d)} (hx : x ≠ 0) :
    ∃ a : Axis d, a.Along x := by
  have hp := un_pos_iff.mpr hx
  refine ⟨⟨(un x)⁻¹ • x, by trop [hp]⟩, ?_⟩
  exact smul_inv_smul₀ hp.ne' x

theorem exists_along (hd : 0 < d) (x : Ul (V d)) :
    ∃ a : Axis d, a.Along x := by
  by_cases h : x = 0
  · let i : Fin d := ⟨0, hd⟩
    refine ⟨⟨std (EuclideanSpace.single i 1), by transfer; simp⟩, ?_⟩
    rw [Along, h, un_zero, zero_smul]
  · exact exists_along_of_ne h

namespace Along
variable {a} {x : Ul (V d)}

theorem eq (h : a.Along x) : un x • a.dir = x := h

theorem dir_eq (h : a.Along x) (hn : x ≠ 0) :
    a.dir = (un x)⁻¹ • x := by
  conv_rhs => rhs; rw [← h.eq]
  rw [inv_smul_smul₀ (un_pos_iff.mpr hn).ne']

theorem inn_eq (h : a.Along x) (y : Ul (V d)) :
    inn x y = un x * a.long y := by
  conv_lhs => rw [← h.eq]
  transfer
  exact real_inner_smul_left ..

theorem norm_wedge (h : a.Along x) (y : Ul (V d)) :
    un (uwedge x y) = un x * un (a.tang y) := by
  rw [a.norm_tang]
  conv_lhs => rw [← h.eq]
  transfer
  rw [wedge_swap, norm_neg, ContinuousLinearMap.map_smul, norm_smul, norm_norm,
    wedge_swap, norm_neg]

theorem wedge_eq (h : a.Along x) {y z : Ul (V d)} (he : a.tang y = a.tang z) :
    uwedge x y = uwedge x z := by
  have e : uwedge x y - uwedge x z = uwedge x (y-z) := by
    transfer; rw [ContinuousLinearMap.map_sub]
  rw [← sub_eq_zero, e, ← un_eq_zero, h.norm_wedge, tang_sub, he, sub_self, un_zero, mul_zero]

end Along

theorem change {g : Gauge (Ul ℝ)} {s : Set (Ul (V d))} :
    Change g s (fun x => pair (a.long x) (a.tang x)) := by
  refine Change.lower ?_ ?_ zero_lt_two (by trop) ?_
  · rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    have := a.pos
    omega
  · transfer
    rw [Cloud.mapB_iff]
    exact ⟨trivial, ((continuous_const.inner continuous_id).prodMk
      (proj _).continuous).measurable⟩
  · intro x _ y _
    have e : pair (a.long x) (a.tang x) - pair (a.long y) (a.tang y) =
        pair (a.long (x-y)) (a.tang (x-y)) := by
      rw [long_sub, tang_sub]
      transfer; rfl
    rw [e]
    trop [a.norm_sq (x-y)]

end Axis

/-! ## Bivector projection -/

@[ultra] def uspin (Ω : Ul (Biv d)) (x : Ul (V d)) :=
  std (fun w v => spin w v) Ω x

theorem inn_uwedge (Ω : Ul (Biv d)) (x y : Ul (V d)) :
    inn Ω (uwedge x y) = inn (uspin Ω x) y := by
  transfer; rw [inner_spin_left]

theorem spin_skew_ul (Ω : Ul (Biv d)) (x y : Ul (V d)) :
    inn (uspin Ω x) y = -inn x (uspin Ω y) := by
  transfer; exact spin_skew ..

theorem norm_uspin_le (Ω : Ul (Biv d)) (x : Ul (V d)) :
    un (uspin Ω x) ≤ un Ω * un x := by
  transfer; exact norm_spin_le ..

@[trop_rule]
theorem uspin_rule (Ω : Ul (Biv d)) (x : Ul (V d)) :
    Trop.Rule (un (uspin Ω x)) (un (uspin Ω x) ≤ un Ω * un x) :=
  norm_uspin_le ..

theorem norm_uspin_two {Ω : Ul (Biv d)} (hd : d = 2) (hΩ : un Ω = 1)
    (x : Ul (V d)) : un (uspin Ω x) = un x := by
  subst d
  transfer [hΩ]
  rw [spin_two, smul_apply, norm_smul, norm_perp, Real.norm_eq_abs, ← norm_biv_two]
  intro h; rw [h, one_mul]

theorem uspin_three (Ω : Ul (Biv 3)) (x : Ul (V 3)) :
    uspin Ω x = uwedge Ω x := by
  transfer; rw [spin_three]

/-- In space there's a unit angular projection annihilating a given
mode, regardless of its velocity. -/
theorem exists_omega (x : Ul (V d)) (hd : d = 3) :
    ∃ Ω : Ul (Biv d), un Ω = 1 ∧ uspin Ω x = 0 := by
  subst d
  obtain ⟨a, h⟩ := Axis.exists_along (by decide) x
  refine ⟨a.dir, a.unit, ?_⟩
  rw [uspin_three, ← h.eq]
  transfer; rw [ContinuousLinearMap.map_smul, wedge_self, smul_zero]

theorem exists_unit_omega (hd : d = 2 ∨ d = 3) :
    ∃ Ω : Ul (Biv d), un Ω = 1 := by
  have : 0 < bivDim d := by rcases hd with rfl | rfl <;> decide
  obtain ⟨a, -⟩ := Axis.exists_along this 0
  exact ⟨_, a.unit⟩

namespace Code

/-! ## Vector costs -/

variable {α : Type*} {g : Gauge (Ul ℝ)} {s : Set α}
  {p : α → Ul (V d)} {ρ : α → Ul ℝ} {r ε : Ul ℝ}

theorem vnorm (h : ∀ i ∈ s, un (p i) ≼⟦g⟧ r) :
    Code g s p (fun _ => r ^ d) := by
  simpa only [finrank_euclideanSpace_fin] using norm h

theorem vdiam (h : ∀ i ∈ s, ∀ j ∈ s, un (p i - p j) ≼⟦g⟧ r) :
    Code g s p (fun _ => r ^ d) := by
  simpa only [finrank_euclideanSpace_fin] using diam h

theorem vdiam_at (h : ∀ i ∈ s, ∀ j ∈ s, un (p j - p i) ≼⟦g⟧ ρ i) :
    Code g s p (fun i => ρ i ^ d) := by
  simpa only [finrank_euclideanSpace_fin] using diam_at h

theorem vradial (hd : 0 < d) (h : ∀ i ∈ s, un (p i) ≼⟦g⟧ r) :
    Code g s p (fun i => r * un (p i) ^ (d-1)) := by
  simpa only [finrank_euclideanSpace_fin] using
    radial_norm (by rwa [finrank_euclideanSpace_fin]) h

theorem vradial_diam (hd : 0 < d) (z : Ul (V d))
    (h : ∀ i ∈ s, ∀ j ∈ s, un (p i - p j) ≼⟦g⟧ r) :
    Code g s p (fun i => r * un (p i - z) ^ (d-1)) := by
  simpa only [finrank_euclideanSpace_fin] using
    radial_diam (by rwa [finrank_euclideanSpace_fin]) z h

theorem vlog_ball {W : Ul ℝ} (hW : 1 ≺⟦g⟧ W) (n : ℕ) (z : Ul (V d))
    (h : ∀ i ∈ s, un (p i - z) ≼⟦g⟧ ρ i)
    (hr : ∀ i ∈ s, ∀ j ∈ s, ρ i ≼⟦g⟧ W ^ n * ρ j) :
    Code g s p (fun i => log W * ρ i ^ d) := by
  simpa only [finrank_euclideanSpace_fin] using log_ball hW n z h hr

theorem axis (a : Axis d)
    (h : Code g s (fun i => pair (a.long (p i)) (a.tang (p i))) ρ) :
    Code g s p ρ :=
  change a.change h

theorem long (a : Axis d) (h : ∀ i ∈ s, ∀ j ∈ s, un (p i - p j) ≼⟦g⟧ r) :
    Code g s (fun i => a.long (p i)) (fun _ => r) := by
  refine real_diam fun i hi j hj => ?_
  rw [← a.long_sub]
  trop [h i hi j hj]

theorem tang (a : Axis d) (h : ∀ i ∈ s, ∀ j ∈ s, un (p i - p j) ≼⟦g⟧ r) :
    Code g s (fun i => a.tang (p i)) (fun _ => r ^ (d-1)) := by
  refine vdiam fun i hi j hj => ?_
  rw [← a.tang_sub]
  trop [h i hi j hj]

/-! ## Angular leverage -/

variable {x : Ul (V d)}

/-- A slab constraint. In particular, by `inn_uwedge`, a constraint
on a scalar component of angular momentum. -/
theorem inner (hx : x ≠ 0)
    (hr : ∀ i ∈ s, ∀ j ∈ s, un (p i - p j) ≼⟦g⟧ r)
    (he : ∀ i ∈ s, ∀ j ∈ s, inn x (p i - p j) ≼⟦g⟧ ε) :
    Code g s p (fun _ => r ^ (d-1) * (ε / un x)) := by
  obtain ⟨a, ha⟩ := Axis.exists_along_of_ne hx
  refine axis a (((tang a hr).prod_of (real_diam ?_)).swap)
  intro i hi j hj
  rw [← a.long_sub]
  trop [un_pos_iff.mpr hx, ha.inn_eq (p i - p j), he i hi j hj]

/-- Wedge constraint (e.g., passing from an angular-momentum
constraint when all other modes have been fixed). -/
theorem wedge (hx : x ≠ 0)
    (hr : ∀ i ∈ s, ∀ j ∈ s, un (p i - p j) ≼⟦g⟧ r)
    (he : ∀ i ∈ s, ∀ j ∈ s, un (uwedge x (p i - p j)) ≼⟦g⟧ ε) :
    Code g s p (fun _ => r * (ε / un x) ^ (d-1)) := by
  obtain ⟨a, ha⟩ := Axis.exists_along_of_ne hx
  refine axis a ((long a hr).prod_of (vdiam ?_))
  intro i hi j hj
  rw [← a.tang_sub]
  trop [un_pos_iff.mpr hx, ha.norm_wedge (p i - p j), he i hi j hj]

/-- Lever rate. In three dimensions, a radial estimate in the plane
perpendicular to the axis chosen for angular momentum projection. -/
theorem lever {Ω : Ul (Biv d)} (hd : d = 2 ∨ d = 3) (hΩ : un Ω = 1)
    (z : Ul (V d)) (hr : ∀ i ∈ s, ∀ j ∈ s, un (p i - p j) ≼⟦g⟧ r) :
    Code g s p (fun i => r ^ (d-1) * un (uspin Ω (p i - z))) := by
  rcases hd with rfl | rfl
  · refine (vradial_diam (by decide) z hr).mono fun i _ => ?_
    rw [norm_uspin_two rfl hΩ, show 2-1 = 1 from rfl, pow_one, pow_one]
  · let a : Axis 3 := ⟨Ω, hΩ⟩
    refine axis a (((long a hr).prod_of
      (vradial_diam (by decide) (a.tang z) (r := r) ?_)).mono ?_)
    · intro i hi j hj
      rw [← a.tang_sub]
      trop [hr i hi j hj]
    · intro i _
      rw [← a.tang_sub, a.norm_tang, uspin_three, show 3-1 = 2 from rfl, show 2-1 = 1 from rfl,
        pow_one, pow_two, ← mul_assoc]

/-- Lever rate localized to a comparable magnitude. -/
theorem lever_at {Ω : Ul (Biv d)} (hd : d = 2 ∨ d = 3) (hΩ : un Ω = 1)
    (z : Ul (V d)) (hr : ∀ i ∈ s, ∀ j ∈ s, un (p i) ≼⟦g⟧ un (p j)) :
    Code g s p (fun i => un (p i) ^ (d-1) * un (uspin Ω (p i - z))) := by
  apply of_nonempty
  rintro ⟨k, hk⟩
  refine (lever hd hΩ z (r := un (p k)) ?_).mono ?_
  · exact fun i hi j hj => by trop [hr i hi k hk, hr j hj k hk]
  · exact fun i hi => (Cloud.pow_mono (hr k hk i hi) _).mul (by rfl)

/-- Lever rate with radial factor (gain in space near zero). -/
theorem radial_lever {Ω : Ul (Biv d)} (hd : d = 2 ∨ d = 3) (hΩ : un Ω = 1)
    (z : Ul (V d)) (hr : ∀ i ∈ s, un (p i) ≼⟦g⟧ r) :
    Code g s p (fun i => r * (un (p i) ^ (d-2) * un (uspin Ω (p i - z)))) := by
  refine shells 0 (by simpa only [sub_zero] using hr) fun t _ h => ?_
  simp only [sub_zero] at h ⊢
  refine (lever_at hd hΩ z h).mono fun i _ => ?_
  rw [← mul_assoc, ← pow_succ', show d-2+1 = d-1 by omega]

/-- Lever rate at log loss. -/
theorem log_lever {Ω : Ul (Biv d)} (hd : d = 2 ∨ d = 3) (hΩ : un Ω = 1)
    (z : Ul (V d)) {W : Ul ℝ} (hW : 1 ≺⟦g⟧ W) (n : ℕ)
    (hr : ∀ i ∈ s, ∀ j ∈ s, un (p i) ≼⟦g⟧ W ^ n * un (p j)) :
    Code g s p (fun i => log W * (un (p i) ^ (d-1) * un (uspin Ω (p i - z)))) :=
  dyadic (Cloud.Borel.std_continuous continuous_norm) hW n hr fun _ _ h =>
    lever_at hd hΩ z h

end Code

/-! ## Area from a chord constraint

A two-dimensional estimate useful for a shell between nearby levels
of a strongly convex function. We state just the geometric hypothesis:
for any three collinear points in the set, the product of the two
consecutive distances is small (≼ ε). Then area (in the Cost sense)
is ≼ ε too, with no log loss.

Proof idea: in the cloud to be priced take a chord of length r comparable
to its diameter and split into halves. From each endpoint look at the
opposite half: on each ray the radial variable is constrained to width
≼ ε/r. In `sector`, `c` is this endpoint; we change to perspective
coordinates (longitudinal variable `l`, ray label `v` at scale r). Price
the ray label at r, then `l` on that fiber at ε/r.
-/

open Cloud

variable {g : Gauge (Ul ℝ)}

theorem Change.smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set (Ul E)} {k : Ul ℝ}
    (h : 1 ≼⟦g⟧ k) : Change g s (fun x => k • x) := by
  refine lower rfl ?_ (show 0 < |k|⁻¹ from by trop [h]) (by trop [h]) ?_
  · transfer
    borelize E
    exact ⟨trivial, (continuous_const.smul continuous_id).measurable⟩
  · intro x _ y _
    rw [← smul_sub]
    trop [h]

theorem Axis.injective (a : Axis d) {x y : Ul (V d)}
    (h : a.long x = a.long y) (h' : a.tang x = a.tang y) : x = y := by
  rw [← sub_eq_zero, a.of_tang_eq h', a.long_sub, h, sub_self, zero_smul]

private theorem Axis.perspective (a : Axis d) {s : Set (Ul (V d))}
    (r : Ul ℝ) (h : ∀ x ∈ s, 1 ≼⟦g⟧ r / a.long x) :
    Change g s (fun x => pair (a.long x) ((r / a.long x) • a.tang x)) := by
  refine (a.change.trans (Change.triangular (k := fun t v => (r / t) • v) ?_ ?_)).congr ?_
  · transfer
    rw [mapB_iff]
    exact ⟨trivial, (measurable_const.div measurable_fst).smul measurable_snd⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [fst_pair]
    exact Change.smul (h x hx)
  · intro x; rw [fst_pair, snd_pair]

namespace Cost

variable {s : Set (Ul (V 2))} {r ε : Ul ℝ} {c : Ul (V 2)}

private theorem sector (a : Axis 2) (hr : 0 < r)
    (hs : ∀ x ∈ s, r ≤ 2 * a.long (x-c) ∧ un (x-c) ≼⟦g⟧ r)
    (hc : ∀ x ∈ s, ∀ y ∈ s, ∀ u ∈ Set.Icc (0 : Ul ℝ) 1,
      x - c = u • (y-c) → u * (1-u) * un (y-c) ^ 2 ≼⟦g⟧ ε) :
    Cost g s ε := by
  let l x := a.long (x-c)
  let v x := (r / l x) • a.tang (x-c)
  have hl (x) (hx : x ∈ s) : 0 < l x ∧ l x ≍⟦g⟧ r := by
    unfold l; trop [hs x hx, hr]
  have tv (x) (hx : x ∈ s) : a.tang (x-c) = (l x / r) • v x := by
    unfold v
    rw [← inv_div, inv_smul_smul₀ (div_ne_zero hr.ne' (hl x hx).1.ne')]
  have bound (x) (hx : x ∈ s) (y) (hy : y ∈ s) (e : v x = v y) (hle : l x ≤ l y) :
      l y - l x ≼⟦g⟧ ε / r := by
    have hx' := hl x hx
    have hy' := hl y hy
    let u := l x / l y
    have hu : u ∈ Set.Icc (0 : Ul ℝ) 1 := by
      exact ⟨(div_pos hx'.1 hy'.1).le, (div_le_one hy'.1).mpr hle⟩
    have hm : u * l y = l x := div_mul_cancel₀ _ hy'.1.ne'
    have hxy : x - c = u • (y-c) := by
      apply a.injective
      · rw [a.long_smul]; exact hm.symm
      · rw [a.tang_smul, tv x hx, tv y hy, e, smul_smul u, ← mul_div_assoc u, hm]
    rw [← hm, ← one_sub_mul]
    have : |l y| ≤ un (y-c) := a.long_le _
    trop [hc x hx y hy u hu hxy, hx', hy', hm, this]
  have project : Change g s (fun x => pair (l x) (v x)) := by
    refine (Change.sub_const c).trans (a.perspective r ?_)
    rintro _ ⟨x, hx, rfl⟩
    change 1 ≼⟦g⟧ r / l x
    trop [hl x hx]
  have hv : Code g s v (fun _ => r) := by
    refine (Code.vnorm (r := r) ?_).mono (fun _ _ => by rw [show 2-1 = 1 from rfl, pow_one])
    intro x hx
    unfold v l
    trop [hs x hx, hr]
  refine change project ?_
  refine Code.cost (Code.swap (hv.peel (fun z hz _ => Code.real_diam ?_)))
  rintro x ⟨hx, e⟩ y ⟨hy, f⟩
  rcases le_total (l y) (l x) with h | h
  · exact bound y hy x hx (f.trans e.symm) h
  · rw [← neg_sub]
    trop [bound x hx y hy (e.trans f.symm) h]

theorem chord
    (h : ∀ c ∈ s, ∀ x ∈ s, ∀ y ∈ s, ∀ u ∈ Set.Icc (0 : Ul ℝ) 1,
      x - c = u • (y-c) → u * (1-u) * un (y-c) ^ 2 ≼⟦g⟧ ε) :
    Cost g s ε := by
  intro C hc
  obtain ⟨x, hx⟩ := C.nonempty
  obtain ⟨y, hy, hd, hm⟩ := C.reach x
  obtain ⟨a, ha⟩ := Axis.exists_along (by decide) (y-x)
  rw [finrank_euclideanSpace_fin] at hm
  let r := un (y-x)
  have hr : 0 < r := by unfold r; trop [hm, C.pos]
  have e : a.long (y-x) = r := by rw [← ha.eq, a.long_smul, a.long_dir, mul_one]
  -- Cut the cloud in two by the bisector of this chord.
  let t := Ul.set fun z => 2 * a.long (z-x) ≤ r
  have mem (z) : z ∈ t ↔ 2 * a.long (z-x) ≤ r := by unfold t; transfer; rfl
  have hb : std SetB t := by
    unfold t
    transfer
    refine setB_iff.mpr ?_
    exact measurableSet_le (continuous_const.mul
      (continuous_const.inner (continuous_id.sub continuous_const))).measurable measurable_const
  obtain ⟨D, hD, mD, split⟩ := C.split_set hb
  suffices D.mass ≼⟦g⟧ ε by trop [this, mD]
  suffices ∃ (b : Axis 2), ∃ c ∈ s, ∀ z ∈ D.set,
      r ≤ 2 * b.long (z-c) ∧ un (z-c) ≼⟦g⟧ r by
    obtain ⟨b, c, hc', hb⟩ := this
    exact sector b hr hb
      (fun i hi j hj => h c hc' i (hc (hD hi)) j (hc (hD hj))) D Set.Subset.rfl
  rcases split with h | h
  · let b : Axis 2 := ⟨-a.dir, by trop⟩
    refine ⟨b, y, hc hy, fun z hz => ⟨?_, ?_⟩⟩
    · have be : b.long (z-y) = -a.long (z-y) := by
        change inn (-a.dir) _ = _
        transfer; exact inner_neg_left ..
      rw [be, ← sub_sub_sub_cancel_right z y x, a.long_sub, e, neg_sub,
        mul_sub, le_sub_iff_add_le, two_mul r]
      exact add_le_add_right ((mem z).mp (h z hz)) _
    · rw [← sub_sub_sub_cancel_right z y x]
      unfold r
      trop [hd z (hD hz)]
  · exact ⟨a, x, hc hx, fun z hz => ⟨le_of_not_ge (mt (mem z).mpr (h z hz)),
      by unfold r; trop [hd z (hD hz)]⟩⟩

end Cost

/-- Area bound from a chord constraint. -/
theorem Code.chord {α : Type*} (hd : d = 2)
    {s : Set α} {p : α → Ul (V d)} {ε : Ul ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ u ∈ Set.Icc (0 : Ul ℝ) 1,
      p j - p i = u • (p k - p i) → u * (1-u) * un (p k - p i) ^ 2 ≼⟦g⟧ ε) :
    Code g s p (fun _ => ε) := by
  subst d
  exact of_cost (Cost.chord (by simpa only [Set.forall_mem_image] using h))

end OAI.MathematicalPhysics.NewtonianGravity.One
