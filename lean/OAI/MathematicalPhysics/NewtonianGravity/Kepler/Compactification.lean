module

public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Moser compactification of a Kepler pair

The two momentum charts and their symplectic forms. Canonical dilation.

See `Point` in `Defs`: we work in the ambient coordinates of the
cotangent bundle of the unit sphere minus its zero section; we state
pullback identities for plots into this manifold.

* `stereo` identifies ordinary pairs (q,p), q ≠ 0, with the locus of
  positive radius. Switching to the other chart is `momentumFlip` on
  points, or the canonical momentum inversion `invert` on pairs.
* `pull_q_p`: pulling back the ambient form agrees with pulling back
  the canonical form in the chart.
* `pull_dilate`: variable-scale dilation adds dD ∧ d(log scale), where
  D is the dilation moment. For this identity one can work in either
  chart (in the other chart, replace scale by its reciprocal).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Kepler

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {d : ℕ}

namespace Point

theorem L_eq {x : Point d} {r : ℝ} (hr : 0 ≤ r)
    (h : x.2.1 ^ 2 + ⟪x.2.2, x.2.2⟫ = r ^ 2) : x.L = r := by
  rw [L, ← real_inner_self_eq_norm_sq, h, Real.sqrt_sq hr]

theorem one_sub_ne_zero {x : Point d} (hr : 0 < x.radius) : 1 - x.1.1 ≠ 0 :=
  left_ne_zero_of_mul hr.ne'

theorem Valid.dilate_factor_pos {x : Point d} (hx : x.Valid) {a : ℝ} (ha : 0 < a) :
    0 < (a ^ 2 * (1 + x.1.1) + (1 - x.1.1)) / (2 * a) := by
  est [ha, hx.unit]

end Point

section analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {q' p' : E → V d} {f : E → Point d} {a k e : E → ℝ}

theorem analyticAt_stereo (hq' : AnalyticAt ℝ q' x) (hp' : AnalyticAt ℝ p' x) :
    AnalyticAt ℝ (fun x => stereo (q' x) (p' x)) x := by
  unfold stereo
  cd [hq', hp']
  positivity

namespace Point

theorem analyticAt_L (hf : AnalyticAt ℝ f x) (h : 0 < (f x).L) :
    AnalyticAt ℝ (fun x => L (f x)) x := by
  unfold L at *
  cd [hf]
  est [h]

theorem analyticAt_q (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun x => q (f x)) x := by
  unfold q
  cd [hf]

theorem analyticAt_p (hf : AnalyticAt ℝ f x) (h : 0 < (f x).radius) :
    AnalyticAt ℝ (fun x => p (f x)) x := by
  unfold p
  cd [hf]
  exact one_sub_ne_zero h

theorem analyticAt_radius (hf : AnalyticAt ℝ f x) (h : 0 < (f x).L) :
    AnalyticAt ℝ (fun x => radius (f x)) x := by
  unfold radius
  cd [hf, analyticAt_L hf h]

theorem analyticAt_D (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun x => D (f x)) x := by
  unfold D
  cd [hf]

theorem analyticAt_J (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun x => J (f x)) x := by
  unfold J
  cd [hf]

theorem analyticAt_K (hf : AnalyticAt ℝ f x) (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x)
    (h : 0 < (f x).L) :
    AnalyticAt ℝ (fun x => K (f x) (k x) (e x)) x := by
  unfold K
  cd [analyticAt_L hf h, hk, he, analyticAt_radius hf h]

theorem analyticAt_momentumFlip (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun x => momentumFlip (f x)) x := by
  unfold momentumFlip
  cd [hf]

theorem analyticAt_dilate (ha : AnalyticAt ℝ a x) (hf : AnalyticAt ℝ f x) (h₁ : 0 < a x)
    (h₂ : (f x).Valid) :
    AnalyticAt ℝ (fun x => dilate (a x) (f x)) x := by
  unfold dilate
  cd [ha, hf]
  · positivity
  · exact mul_ne_zero h₁.ne' (h₂.dilate_factor_pos h₁).ne'
  · exact (h₂.dilate_factor_pos h₁).ne'

end Point

end analytic

/-! ## Ordinary locus -/

private theorem stereo_factor_pos (p : V d) : 0 < (1 + ‖p‖ ^ 2) / 2 := by positivity

theorem q_stereo (q p : V d) : (stereo q p).q = q := by
  dsimp only [Point.q, stereo]
  vector [stereo_factor_pos p]

theorem p_stereo (q p : V d) : (stereo q p).p = p := by
  dsimp only [Point.p, stereo]
  vector [stereo_factor_pos p]

theorem L_stereo (q p : V d) : (stereo q p).L = (1 + ‖p‖ ^ 2) / 2 * ‖q‖ := by
  apply Point.L_eq (by positivity)
  dsimp only [stereo]
  vector [real_inner_self_eq_norm_sq q, real_inner_self_eq_norm_sq p]

theorem radius_stereo (q p : V d) : (stereo q p).radius = ‖q‖ := by
  rw [Point.radius, L_stereo]
  dsimp only [stereo]
  vector [stereo_factor_pos p]

theorem valid_stereo {q : V d} (hq : q ≠ 0) (p : V d) :
    (stereo q p).Valid := by
  constructor
  · rw [← real_inner_self_eq_norm_sq]
    dsimp only [stereo]
    vector [real_inner_self_eq_norm_sq p, stereo_factor_pos p]
  · dsimp only [stereo]
    vector [real_inner_self_eq_norm_sq p, stereo_factor_pos p]
  · rw [L_stereo]
    positivity

namespace Point

theorem L_sq (x : Point d) : x.L ^ 2 = x.2.1 ^ 2 + ‖x.2.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

namespace Valid

variable {x : Point d} (hx : x.Valid)
include hx

private theorem unit_inner : x.1.1 ^ 2 + ⟪x.1.2, x.1.2⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hx.unit]

theorem radius_nonneg : 0 ≤ x.radius := by
  unfold radius
  est [hx.unit, hx.L_pos]

theorem norm_q : ‖x.q‖ = x.radius := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hx.radius_nonneg, ← real_inner_self_eq_norm_sq]
  unfold q radius
  vector [hx.orth, hx.unit_inner, x.L_sq, real_inner_self_eq_norm_sq x.2.2]

theorem radius_pos_iff : 0 < x.radius ↔ x.1.1 ≠ 1 := by
  unfold radius
  constructor <;> intro h <;> est [h, hx.unit, hx.L_pos]

theorem q_ne_zero (hr : 0 < x.radius) : x.q ≠ 0 :=
  norm_pos_iff.1 (hx.norm_q.symm ▸ hr)

theorem norm_p_sq (hr : 0 < x.radius) :
    ‖x.p‖ ^ 2 = (1 + x.1.1) / (1 - x.1.1) := by
  rw [← real_inner_self_eq_norm_sq]
  unfold p
  vector [hx.unit_inner, one_sub_ne_zero hr]

theorem stereo_q_p (hr : 0 < x.radius) : stereo x.q x.p = x := by
  rw [stereo, hx.norm_p_sq hr]
  dsimp only [p, q]
  vector [hx.unit_inner, hx.orth, one_sub_ne_zero hr]

theorem p_of_zero (hr : x.radius = 0) : x.p = 0 := by
  have h : x.1.1 = 1 := by_contra fun h => (hx.radius_pos_iff.2 h).ne' hr
  simp [p, h]

theorem K_eq (hr : 0 < x.radius) (k e : ℝ) :
    x.K k e = x.radius * (energy k x.q x.p - e) := by
  rw [K, energy, hx.norm_p_sq hr, hx.norm_q]
  have hr' := one_sub_ne_zero hr
  unfold radius at *
  vector [hr, hr']

/-- The eccentricity vector has a regular expression on the energy shell. -/
theorem ecc_eq (hr : 0 < x.radius) {k e : ℝ} (h : x.K k e = 0) :
    ecc k x.q x.p = k⁻¹ • ((e - 1 / 2) • x.q - x.2.2) := by
  rw [hx.K_eq hr, energy] at h
  have h' := congrArg (fun y : Point d => y.2.2) (hx.stereo_q_p hr)
  dsimp only [stereo] at h'
  unfold ecc
  vector [h', hr, h]

private theorem at_north (h : x.1.1 = 1) : x.1.2 = 0 ∧ x.2.1 = 0 := by
  have hu : x.1.2 = 0 := norm_eq_zero.mp (by est [h, hx.unit])
  exact ⟨hu, by simpa [h, hu] using hx.orth⟩

/-- Moment maps. Even at contact the ordinary expressions work with the
convention `x.p = 0`. -/
theorem wedge_q_p : wedge x.q x.p = x.J := by
  unfold q p J
  by_cases h : x.1.1 = 1
  · rw [(hx.at_north h).1]
    vector
  vector [Ne.symm h, @wedge_swap d]

theorem inner_q_p : ⟪x.q, x.p⟫ = x.D := by
  unfold q p D
  by_cases h : x.1.1 = 1
  · rw [(hx.at_north h).1, (hx.at_north h).2]
    vector
  vector [Ne.symm h, hx.unit_inner, hx.orth]

end Valid

/-! ## Momentum-inversion locus -/

theorem momentumFlip_momentumFlip (x : Point d) : x.momentumFlip.momentumFlip = x := by
  simp [momentumFlip]

theorem L_momentumFlip (x : Point d) : x.momentumFlip.L = x.L := by
  simp [L, momentumFlip]

theorem radius_momentumFlip (x : Point d) :
    x.momentumFlip.radius = 2 * x.L - x.radius := by
  unfold radius
  rw [L_momentumFlip]
  dsimp only [momentumFlip]
  vector

namespace Valid

variable {x : Point d} (hx : x.Valid)
include hx

theorem momentumFlip : x.momentumFlip.Valid := by
  constructor
  · simpa [Point.momentumFlip] using hx.unit
  · simpa [Point.momentumFlip] using hx.orth
  · rw [L_momentumFlip]
    exact hx.L_pos

theorem or_radius_pos : 0 < x.radius ∨ 0 < x.momentumFlip.radius := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  rw [radius_momentumFlip]
  est [hx.L_pos, h]

theorem invert_q_p (hr : 0 < x.radius) :
    invert (x.q, x.p) = (x.momentumFlip.q, x.momentumFlip.p) := by
  dsimp only [invert]
  rw [hx.inner_q_p, hx.norm_p_sq hr]
  dsimp only [q, p, D, Point.momentumFlip]
  vector [one_sub_ne_zero hr]

end Valid

/-! ## Canonical dilation -/

theorem D_dilate (a : ℝ) (x : Point d) : (x.dilate a).D = x.D :=
  rfl

namespace Valid

variable {x : Point d} {a : ℝ} (hx : x.Valid) (ha : 0 < a)
include hx ha

private theorem L_dilate :
    (x.dilate a).L = ((a ^ 2 * (1 + x.1.1) + (1 - x.1.1)) / (2 * a)) * x.L := by
  refine L_eq (mul_nonneg (hx.dilate_factor_pos ha).le hx.L_pos.le) ?_
  dsimp only [Point.dilate]
  vector [ha, hx.unit_inner, hx.orth, real_inner_self_eq_norm_sq x.2.2, x.L_sq]

theorem dilate : (x.dilate a).Valid := by
  have hp := hx.dilate_factor_pos ha
  constructor
  · rw [← real_inner_self_eq_norm_sq]
    dsimp only [Point.dilate]
    vector [ha, hp, hx.unit_inner]
  · dsimp only [Point.dilate]
    vector [ha, hp, hx.unit_inner, hx.orth]
  · rw [hx.L_dilate ha]
    exact mul_pos hp hx.L_pos

theorem q_dilate : (x.dilate a).q = a⁻¹ • x.q := by
  dsimp only [q, Point.dilate]
  vector [ha, hx.dilate_factor_pos ha]

theorem p_dilate : (x.dilate a).p = a • x.p := by
  dsimp only [p, Point.dilate]
  rw [sub_sub_cancel, inv_div]
  vector [ha, hx.dilate_factor_pos ha]

theorem radius_dilate : (x.dilate a).radius = x.radius / a := by
  rw [← (hx.dilate ha).norm_q, hx.q_dilate ha, norm_smul,
    Real.norm_of_nonneg (by positivity), hx.norm_q]
  vector

theorem J_dilate : (x.dilate a).J = x.J := by
  rw [← (hx.dilate ha).wedge_q_p, hx.q_dilate ha, hx.p_dilate ha, ← hx.wedge_q_p]
  vector [ha]

theorem K_dilate (k : ℝ) : (x.dilate a).K k (-(a ^ 2) / 2) = a * x.L - k := by
  rw [K, hx.radius_dilate ha, hx.L_dilate ha, radius]
  vector [ha]

-- In the other chart this is simply reciprocal dilation.
private theorem momentumFlip_dilate :
    (x.dilate a).momentumFlip = x.momentumFlip.dilate a⁻¹ := by
  dsimp only [Point.momentumFlip, Point.dilate]
  vector [ha, hx.dilate_factor_pos ha]

end Valid

end Point

/-! ## Symplectic forms -/

theorem Point.form_apply (x y : Point d) :
    form d x y = x.1.1 * y.2.1 + ⟪x.1.2, y.2.2⟫ -
      (y.1.1 * x.2.1 + ⟪y.1.2, x.2.2⟫) := by
  simp [form, ofPairing_apply, mul_comm]

theorem preserves_stereo (x : V d × V d) :
    Preserves (canon (V d)) (Point.form d)
      (fderiv ℝ (fun y => stereo y.1 y.2) x) := by
  intro y z
  unfold stereo
  fd
  · rw [Point.form_apply, canon_apply]
    vector [stereo_factor_pos x.2, real_inner_self_eq_norm_sq x.2]
  · positivity

namespace Point

theorem preserves_momentumFlip (x : Point d) :
    Preserves (form d) (form d) (fderiv ℝ momentumFlip x) := by
  intro y z
  unfold momentumFlip
  fd
  rw [form_apply, form_apply]
  vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {f : E → Point d} {a : E → ℝ}

theorem continuous_radius : Continuous (@radius d) := by
  unfold radius L
  fun_prop

theorem differentiableAt_q_p (hf : DifferentiableAt ℝ f x) (hr : 0 < (f x).radius) :
    DifferentiableAt ℝ (fun x => ((f x).q, (f x).p)) x := by
  unfold q p
  cd [hf]
  exact one_sub_ne_zero hr

theorem differentiableAt_dilate (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x)
    (h : 0 < a x) (hv : (f x).Valid) :
    DifferentiableAt ℝ (fun x => (f x).dilate (a x)) x := by
  have hd : AnalyticAt ℝ (fun y : ℝ × Point d => y.2.dilate y.1) (a x, f x) :=
    analyticAt_dilate (by cd) (by cd) h hv
  cd [ha, hf, hd]

theorem differentiableAt_momentumFlip (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun x => (f x).momentumFlip) x := by
  unfold momentumFlip
  cd [hf]

theorem pull_momentumFlip (hf : DifferentiableAt ℝ f x) :
    pull (form d) (fderiv ℝ (fun x => (f x).momentumFlip) x) =
      pull (form d) (fderiv ℝ f x) := by
  have hd : DifferentiableAt ℝ momentumFlip (f x) :=
    differentiableAt_momentumFlip differentiableAt_id
  rw [fderiv_fun_comp x hd hf, pull_comp, (preserves_momentumFlip _).pull_eq]

theorem pull_q_p (hf : DifferentiableAt ℝ f x)
    (hv : ∀ᶠ x in 𝓝 x, (f x).Valid) (hr : 0 < (f x).radius) :
    pull (canon (V d)) (fderiv ℝ (fun x => ((f x).q, (f x).p)) x) =
      pull (form d) (fderiv ℝ f x) := by
  let g := fun x => ((f x).q, (f x).p)
  have hd : DifferentiableAt ℝ (fun p : V d × V d => stereo p.1 p.2) (g x) :=
    (analyticAt_stereo (by cd) (by cd)).differentiableAt
  have hc : ContinuousAt (fun x => (f x).radius) x :=
    continuous_radius.continuousAt.comp hf.continuousAt
  have he : (fun p => stereo p.1 p.2) ∘ g =ᶠ[𝓝 x] f :=
    (hv.and (hc.eventually (lt_mem_nhds hr))).mono fun y hy => hy.1.stereo_q_p hy.2
  have hg : DifferentiableAt ℝ g x := differentiableAt_q_p hf hr
  rw [← he.fderiv_eq, fderiv_comp x hd hg, pull_comp, (preserves_stereo _).pull_eq]

open ContinuousLinearMap in
/-- The variable-scale pull formula in ordinary coordinates. -/
theorem pull_canon_scale {g : E → V d × V d}
    (ha : DifferentiableAt ℝ a x) (hg : DifferentiableAt ℝ g x) (h : a x ≠ 0) :
    pull (canon (V d)) (fderiv ℝ (fun x => ((a x)⁻¹ • (g x).1, a x • (g x).2)) x) =
      pull (canon (V d)) (fderiv ℝ g x) +
      (a x)⁻¹ • wedge1 (fderiv ℝ (fun x => ⟪(g x).1, (g x).2⟫) x) (fderiv ℝ a x) := by
  ext v w
  simp only [add_apply, pull_apply, smul_apply, wedge1_apply]
  fd [ha, hg]
  · rw [canon_apply, canon_apply]
    vector [h]
  · exact h

private theorem pull_dilate_pos (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x)
    (h : 0 < a x) (hv : ∀ᶠ x in 𝓝 x, (f x).Valid) (hr : 0 < (f x).radius) :
    pull (form d) (fderiv ℝ (fun x => (f x).dilate (a x)) x) =
      pull (form d) (fderiv ℝ f x) +
      (a x)⁻¹ • wedge1 (fderiv ℝ (fun x => (f x).D) x) (fderiv ℝ a x) := by
  let g := fun x => (f x).dilate (a x)
  have hg : DifferentiableAt ℝ g x := differentiableAt_dilate ha hf h hv.self_of_nhds
  have ht := hv.and (ha.continuousAt.eventually (lt_mem_nhds h))
  have hvg : ∀ᶠ x in 𝓝 x, (g x).Valid := ht.mono fun _ hy => hy.1.dilate hy.2
  have hrg : 0 < (g x).radius := by
    unfold g
    rw [hv.self_of_nhds.radius_dilate h]
    exact div_pos hr h
  have he : (fun x => ((g x).q, (g x).p)) =ᶠ[𝓝 x]
      fun x => ((a x)⁻¹ • (f x).q, a x • (f x).p) :=
    ht.mono fun _ hy => Prod.ext (hy.1.q_dilate hy.2) (hy.1.p_dilate hy.2)
  have hd : (fun x => ⟪(f x).q, (f x).p⟫) =ᶠ[𝓝 x] fun x => (f x).D :=
    hv.mono fun _ hy => hy.inner_q_p
  rw [← pull_q_p hg hvg hrg, ← pull_q_p hf hv hr, he.fderiv_eq, ← hd.fderiv_eq]
  have hscale := pull_canon_scale ha (differentiableAt_q_p hf hr) h.ne'
  exact hscale

open ContinuousLinearMap in
/-- Canonical dilation. With variable scale `a`, adds `dD ∧ da/a`. -/
theorem pull_dilate (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x)
    (h : 0 < a x) (hv : ∀ᶠ x in 𝓝 x, (f x).Valid) :
    pull (form d) (fderiv ℝ (fun x => (f x).dilate (a x)) x) =
      pull (form d) (fderiv ℝ f x) +
      (a x)⁻¹ • wedge1 (fderiv ℝ (fun x => (f x).D) x) (fderiv ℝ a x) := by
  rcases hv.self_of_nhds.or_radius_pos with hr | hr
  · exact pull_dilate_pos ha hf h hv hr
  -- Switch charts and take the reciprocal scale; D changes sign.
  have hi : DifferentiableAt ℝ (fun x => (a x)⁻¹) x := ha.inv h.ne'
  have he : (fun x => ((f x).dilate (a x)).momentumFlip) =ᶠ[𝓝 x]
      fun x => (f x).momentumFlip.dilate (a x)⁻¹ :=
    (hv.and (ha.continuousAt.eventually (lt_mem_nhds h))).mono fun _ hy =>
      hy.1.momentumFlip_dilate hy.2
  rw [← pull_momentumFlip (differentiableAt_dilate ha hf h hv.self_of_nhds), he.fderiv_eq,
    pull_dilate_pos hi (differentiableAt_momentumFlip hf) (inv_pos.mpr h)
      (hv.mono fun _ hy => hy.momentumFlip) hr, pull_momentumFlip hf]
  congr 1
  ext v w
  simp only [smul_apply, wedge1_apply]
  unfold D momentumFlip
  fd [ha, hf]
  · vector [h]
  · exact h.ne'

end Point

/-! ## Equivariance -/

namespace Point

variable {e : ℕ}

/-- Linear action (used with a linear isometry). -/
def map (f : V d →L[ℝ] V e) (x : Point d) : Point e :=
  ((x.1.1, f x.1.2), (x.2.1, f x.2.2))

/-- Time reversal. -/
def rev (x : Point d) : Point d :=
  ((x.1.1, -x.1.2), (-x.2.1, x.2.2))

theorem q_map (f : V d →L[ℝ] V e) (x : Point d) : (x.map f).q = f x.q := by
  simp [q, map]

theorem p_map (f : V d →L[ℝ] V e) (x : Point d) : (x.map f).p = f x.p := by
  simp [p, map]

theorem map_dilate (f : V d →L[ℝ] V e) (a : ℝ) (x : Point d) :
    (x.dilate a).map f = (x.map f).dilate a := by
  simp [map, dilate]

theorem q_rev (x : Point d) : x.rev.q = x.q := by
  simp [rev, q]

theorem p_rev (x : Point d) : x.rev.p = -x.p := by
  simp [rev, p]

theorem rev_dilate (a : ℝ) (x : Point d) : (x.dilate a).rev = x.rev.dilate a := by
  simp [rev, dilate]

end Point
end OAI.MathematicalPhysics.NewtonianGravity.Kepler
