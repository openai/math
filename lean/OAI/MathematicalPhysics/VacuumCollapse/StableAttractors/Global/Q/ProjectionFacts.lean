module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalQShellFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Projection
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOptics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereSpin
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Projection derivatives and descent

Here:
* `d_theta_h`, `d_screen_h` etc.: moving frame and its derivatives.
* Projecting the planar and horizontal vector fields
  (`du_project`, `da_project`, etc.).
* The vertical fibres: `exists_turn`.
* Sections and descent.

Locally choose spin frame by the bisector rotation. Use two explicit
local sections and one cutoff in `exists_base` to get an ambiently
smooth extension including at boundaries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Quaternion
open Set Filter Topology

variable {k : ℕ∞} {n : WithTop ℕ∞}
variable {g : ℍ[ℝ]} {x : Shell} {s : Set Plane}

/-! ### Frame vectors -/

@[fun_prop] lemma contDiff_theta : ContDiff ℝ n theta := by
  unfold theta; fun_prop

@[fun_prop] lemma contDiff_screen (i : Fin 2) : ContDiff ℝ n (screen · i) := by
  unfold screen; fun_prop

lemma len_theta (hg : ‖g‖ = 1) : len (theta g) = 1 :=
  (len_rotation_unit hg _).trans (len_axis _)

lemma len_screen (hg : ‖g‖ = 1) (i : Fin 2) : len (screen g i) = 1 :=
  (len_rotation_unit hg _).trans (len_axis _)

lemma theta_dot_screen (hg : ‖g‖ = 1) (i : Fin 2) :
    theta g ⬝ᵥ screen g i = 0 := by
  rw [theta, screen, dot_rotation_unit hg, axis_dot, axis_apply, ite_eq_right]
  exact (Fin.castSucc_lt_last _).ne'

lemma screen_dot (hg : ‖g‖ = 1) (i j : Fin 2) :
    screen g i ⬝ᵥ screen g j = if i = j then 1 else 0 := by
  rw [screen, screen, dot_rotation_unit hg, axis_dot, axis_apply]
  simp only [Fin.castSucc_inj]

lemma screen_decomp (hg : ‖g‖ = 1) (v : X 3) :
    (∑ i, (screen g i ⬝ᵥ v) • screen g i) + (theta g ⬝ᵥ v) • theta g = v := by
  obtain ⟨w, rfl⟩ : ∃ w, rotation g w = v :=
    ⟨rotation (star g) v, by rw [← rotation_mul, mul_star_unit hg, rotation_one]⟩
  simp only [theta, screen, dot_rotation_unit hg, axis_dot]
  have h := congrArg (rotationL g) (Axes.expansion w)
  rw [map_sum, Fin.sum_univ_castSucc] at h
  simpa only [Axes.coord_pi, map_smul, rotationL_apply] using! h

lemma screen_sum (hg : ‖g‖ = 1) {v : X 3} (hv : theta g ⬝ᵥ v = 0) :
    ∑ i, (screen g i ⬝ᵥ v) • screen g i = v := by
  simpa only [hv, zero_smul, add_zero] using screen_decomp hg v

private lemma d_rotation (g : ℍ[ℝ]) (v : X 3) (i : Fin 3) :
    fderiv ℝ (rotation · v) g (angular g i) =
      imVec (g * ((2 : ℝ)⁻¹ • (axisQ i * asQuat v - asQuat v * axisQ i)) * star g) := by
  have h := imVecL.hasFDerivAt.comp g
    (((hasFDerivAt_id ..).mul_const' (asQuat v)).mul' quatStarL.hasFDerivAt)
  refine (DFunLike.congr_fun h.fderiv (angular g i)).trans ?_
  rw [ContinuousLinearMap.comp_apply, imVecL_apply]
  congr 1
  change g * asQuat v * star (angular g i) + angular g i * asQuat v * star g = _
  rw [angular_axis, Quaternion.star_smul, star_mul, star_axisQ, neg_mul]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_neg, mul_assoc, smul_neg,
    smul_sub]
  exact neg_add_eq_sub ..

private def triad (i : Fin 3) (g : ℍ[ℝ]) : X 3 :=
  rotation g (axis3 i)

private lemma d_cyclic (g : ℍ[ℝ]) (i : Fin 3) :
    fderiv ℝ (triad (i+1)) g (angular g i) = triad (i+2) g := by
  unfold triad
  rw [d_rotation, rotation, ← axisQ, axisQ_cyclic, axisQ_cyclic',
    sub_neg_eq_add, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]
  rfl

private lemma d_cyclic' (g : ℍ[ℝ]) (i : Fin 3) :
    fderiv ℝ (triad i) g (angular g (i+1)) = -triad (i+2) g := by
  unfold triad
  rw [d_rotation, rotation, ← axisQ, axisQ_cyclic, axisQ_cyclic',
    ← neg_add', smul_neg, ← two_smul ℝ, inv_smul_smul₀ (by norm_num), mul_neg, neg_mul]
  simp only [← imVecL_apply, map_neg, axisQ]

private lemma d_same (g : ℍ[ℝ]) (i : Fin 3) :
    fderiv ℝ (triad i) g (angular g i) = 0 := by
  unfold triad
  rw [d_rotation, ← axisQ, sub_self, smul_zero, mul_zero, zero_mul,
    ← imVecL_apply, map_zero]

private lemma screen_zero : (screen · 0) = -(triad 1) := by
  funext g
  exact (neg_eq_iff_eq_neg.mp (map_neg (rotationL g) (axis (X 3) 0)).symm)

lemma d_theta_h (g : ℍ[ℝ]) (i : Fin 2) :
    fderiv ℝ theta g (horizontal g i) = screen g i := by
  rw [← angular_castSucc]
  fin_cases i
  · exact (d_cyclic' g 2).trans (congrFun screen_zero.symm g)
  · exact d_cyclic g 1

lemma d_theta_v (g : ℍ[ℝ]) : fderiv ℝ theta g (vertical g) = 0 := by
  rw [← angular_two]
  exact d_same g 2

lemma d_screen_v0 (g : ℍ[ℝ]) : fderiv ℝ (screen · 0) g (vertical g) = screen g 1 := by
  rw [screen_zero, fderiv_neg, neg_apply, ← angular_two]
  exact (congrArg Neg.neg (d_cyclic' g 1)).trans (neg_neg _)

lemma d_screen_v1 (g : ℍ[ℝ]) : fderiv ℝ (screen · 1) g (vertical g) = -screen g 0 := by
  rw [← angular_two, congrFun screen_zero g, Pi.neg_apply, neg_neg]
  exact d_cyclic g 2

lemma d_screen_h (g : ℍ[ℝ]) (i j : Fin 2) :
    fderiv ℝ (screen · j) g (horizontal g i) = if i = j then -theta g else 0 := by
  rw [← angular_castSucc]
  fin_cases j
  · change fderiv ℝ (screen · 0) g _ = _
    rw [screen_zero, fderiv_neg, neg_apply]
    fin_cases i
    · exact congrArg Neg.neg (d_cyclic g 0)
    · exact (congrArg Neg.neg (d_same g 1)).trans neg_zero
  · fin_cases i
    · exact d_same g 0
    · exact d_cyclic' g 0

private lemma dv_screen (x : Shell) (i : Fin 2) :
    dv (fun z => screen z.2 i) x = fderiv ℝ (screen · i) x.2 (vertical x.2) := by
  have h := ((contDiff_screen (n := 1) i).differentiable (by simp)) x.2
  change fderiv ℝ ((screen · i) ∘ Prod.snd) x _ = _
  rw [fderiv_comp x h differentiableAt_snd, fderiv_snd]
  rfl

lemma dv_screen_zero (x : Shell) :
    dv (fun z => screen z.2 0) x = screen x.2 1 := by
  rw [dv_screen, d_screen_v0]

lemma dv_screen_one (x : Shell) :
    dv (fun z => screen z.2 1) x = -screen x.2 0 := by
  rw [dv_screen, d_screen_v1]

/-! ### Projection -/

@[fun_prop] lemma contDiff_project : ContDiff ℝ n project :=
  Opt.contDiff_projectBasic.comp (contDiff_fst.fst.prodMk
    (contDiff_fst.snd.prodMk (contDiff_theta.comp contDiff_snd)))

lemma ret_project (hu : x.1.1 < 0) (hx : ‖x.2‖ = 1) : ret (project x) = x.1.1 :=
  Opt.ret_projectBasic hu (len_theta hx)

lemma uncY_project (hu : x.1.1 < 0) (hx : ‖x.2‖ = 1) : uncY (project x) = x.1.2 :=
  Opt.uncY_projectBasic hu (len_theta hx)

lemma dir_project (hu : x.1.1 < 0) (hx : ‖x.2‖ = 1) : Opt.dir (project x) = theta x.2 :=
  Opt.dir_projectBasic hu (len_theta hx)

lemma project_mem (hu : x.1.1 < 0) (hx : x ∈ tube s) : project x ∈ base s := by
  show (_, _) ∈ s
  rw [ret_project hu hx.2, uncY_project hu hx.2]
  exact hx.1

lemma fderiv_project (hu : x.1.1 < 0) (hx : ‖x.2‖ = 1) (v : Shell) :
    fderiv ℝ project x v =
      (-v.1.2) • Opt.L (project x) + v.1.1 • Opt.U (project x) +
      Opt.A (project x) (fderiv ℝ theta x.2 v.2) := by
  let u : Shell →L[ℝ] ℝ := (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)
  let y : Shell →L[ℝ] ℝ := (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.fst ..)
  have ht := (contDiff_theta (n := 1)).differentiable (by simp) x.2
  refine (Opt.fderiv_projectBasic u.differentiableAt y.differentiableAt
    (ht.comp x differentiableAt_snd) hu (len_theta hx) (show _ = project x from rfl) v).trans ?_
  rw [u.fderiv, y.fderiv, fderiv_comp x ht differentiableAt_snd, fderiv_snd]
  rfl

lemma du_project (hu : x.1.1 < 0) (hx : ‖x.2‖ = 1) :
    du project x = Opt.U (project x) := by
  simp [du, fderiv_project hu hx]

lemma dy_project (hu : x.1.1 < 0) (hx : ‖x.2‖ = 1) :
    dy project x = -Opt.L (project x) := by
  simp [dy, fderiv_project hu hx]

lemma da_project (hu : x.1.1 < 0) (hx : ‖x.2‖ = 1) (i : Fin 2) :
    da i project x = Opt.A (project x) (screen x.2 i) := by
  simp [da, fderiv_project hu hx, d_theta_h]

lemma dv_project (hu : x.1.1 < 0) (hx : ‖x.2‖ = 1) :
    dv project x = 0 := by
  simp [dv, fderiv_project hu hx, d_theta_v]

/-! ### The vertical fibre -/

private lemma turn_of_commute (hg : ‖g‖ = 1) (h : g * axisQ 2 = axisQ 2 * g) :
    ∃ t, g = turn 2 t := by
  rw [axisQ_two] at h
  have hI : g.imI = 0 := neg_eq_self.mp (by simpa using congrArg (·.imJ) h)
  have hJ : g.imJ = 0 := neg_eq_self.mp (by simpa using congrArg (·.imI) h.symm)
  let z : ℂ := ⟨g.re, g.imK⟩
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [Quaternion.normSq_def, hI, hJ, hg] using! Quaternion.normSq_eq_norm_mul_self g
  refine ⟨z.arg * 2, ?_⟩
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [hz, one_mul] at hc hs
  rw [turn, mul_div_cancel_right₀ _ two_ne_zero, hc, hs, axisQ_two]
  apply Quaternion.ext <;> simp [z, hI, hJ]

lemma exists_turn (hg : ‖g‖ = 1) {h : ℍ[ℝ]} (hh : ‖h‖ = 1) (he : theta g = theta h) :
    ∃ t, h = g * turn 2 t := by
  have conj : g * axisQ 2 * star g = h * axisQ 2 * star h := by
    simpa only [theta, asQuat_rotation] using! congrArg asQuat he
  have he' : star g * h * axisQ 2 = axisQ 2 * (star g * h) := by
    calc
      _ = star g * (h * axisQ 2 * star h) * h := by
        simp only [mul_assoc, star_mul_unit hh, mul_one]
      _ = _ := by
        rw [← conj]
        simp only [← mul_assoc, star_mul_unit hg, one_mul]
  obtain ⟨t, ht⟩ := turn_of_commute (by simp [hg, hh]) he'
  exact ⟨t, by rw [← ht, ← mul_assoc, mul_star_unit hg, one_mul]⟩

/-- Spin-zero fields are constant on fibres. -/
lemma eq_of_dv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Shell → E}
    (hf : ∀ x ∈ tube s, DifferentiableAt ℝ f x)
    (hd : ∀ x ∈ tube s, dv f x = 0)
    (hx : x ∈ tube s) {y : Shell} (hy : ‖y.2‖ = 1)
    (hp : x.1 = y.1) (he : theta x.2 = theta y.2) :
    f x = f y := by
  obtain ⟨t, ht⟩ := exists_turn hx.2 hy he
  have ey : y = roll 2 t x := Prod.ext hp.symm ht
  have hd' (u : ℝ) : HasDerivAt (fun a => f (roll 2 a x)) 0 u := by
    have hu := roll_mem 2 u hx
    rw [← hd _ hu, ← dang_two]
    exact hasDerivAt_roll_comp 2 u x (hf _ hu)
  have h := is_const_of_deriv_eq_zero (fun u => (hd' u).differentiableAt)
    (fun u => (hd' u).deriv) 0 t
  rwa [roll_zero, ← ey] at h

/-! ### Local sections and surjectivity -/

/-- Section away from one pole. -/
private lemma section_off {p : X 3} (hp : len p = 1) :
    ∃ σ, ∀ n : X 3, len n = 1 → n ≠ -p →
      CAt ⊤ σ n ∧ ‖σ n‖ = 1 ∧ theta (σ n) = n := by
  obtain ⟨σ, hs, he⟩ := Spin.exists_section (axis_mem_shell 2) hp
  refine ⟨Spin.toQuat ∘ σ, ?_⟩
  intro v hv hv'
  obtain ⟨h₁, h₂⟩ := hs v hv'
  exact ⟨Spin.toQuat.contDiff.contDiffAt.comp v (h₁.of_le le_top),
    (Spin.norm_toQuat _).trans h₂, he v hv hv'⟩

/-- Lift the angle of a spatial argument smoothly. -/
lemma theta_local {v : X 3} (hv : v ≠ 0) :
    ∃ σ, CAt ⊤ σ v ∧ ∀ᶠ w in 𝓝 v, ‖σ w‖ = 1 ∧ theta (σ w) = ang w := by
  have hp := len_ang hv
  have hne : ang v ≠ -ang v := (neg_ne_self.mpr
    (len_ne_zero.mp (hp.symm ▸ one_ne_zero))).symm
  obtain ⟨σ, hσ⟩ := section_off hp
  refine ⟨σ ∘ ang, (hσ _ hp hne).1.comp v (contDiffAt_ang hv), ?_⟩
  filter_upwards [eventually_ne_nhds hv, (continuousAt_ang hv).eventually_ne hne] with w hw hw'
  exact (hσ _ (len_ang hw) hw').2

lemma project_local {z : X 4} (hz : ret z < 0) :
    ∃ σ, CAt ⊤ σ z ∧ ∀ᶠ w in 𝓝 z,
      (σ w).1 = (ret w, uncY w) ∧ ‖(σ w).2‖ = 1 ∧ project (σ w) = w := by
  obtain ⟨σ, hσ, h⟩ := theta_local (Opt.ret_neg_iff.mp hz)
  refine ⟨fun w => ((ret w, uncY w), σ (X.tail w)),
    ((Opt.contDiffAt_ret hz).prodMk (Opt.contDiffAt_uncY hz)).prodMk
      (hσ.comp z X.contDiff_tail.contDiffAt), ?_⟩
  filter_upwards [X.continuous_tail.continuousAt.eventually h, Opt.ev_ret_neg hz] with w hw hw'
  refine ⟨rfl, hw.1, ?_⟩
  change projectBasic _ _ _ = _
  rw [hw.2]
  exact Opt.projectBasic_self hw'

lemma surjOn_project (hs : ∀ p ∈ s, p.1 < 0) :
    SurjOn project (tube s) (base s) := by
  intro z hz
  obtain ⟨σ, -, h⟩ := project_local (z := z) (hs _ hz)
  obtain ⟨hp, hn, he⟩ := h.self_of_nhds
  exact ⟨σ z, ⟨hp.symm ▸ hz, hn⟩, he⟩

lemma image_project (hs : ∀ p ∈ s, p.1 < 0) : project '' tube s = base s :=
  Subset.antisymm (image_subset_iff.mpr fun _ hx => project_mem (hs _ hx.1) hx)
    (surjOn_project hs)

/-! ### Global descent -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Shell → E}

private lemma weighted_base (hs : ∀ p ∈ s, p.1 < 0)
    (hk : 1 ≤ k) (hf : COn k f (tube s)) (hd : ∀ x ∈ tube s, dv f x = 0)
    {p : X 3} (hp : len p = 1) {c : X 3 → ℝ}
    (hc : ContDiff ℝ k c) (hc₀ : c =ᶠ[𝓝 (-p)] 0) :
    ∃ w, COn k w (base s) ∧ ∀ x ∈ tube s,
      w (project x) = c (theta x.2) • f x := by
  obtain ⟨σ, hσ⟩ := section_off hp
  refine ⟨fun z => c (Opt.dir z) • f ((ret z, uncY z), σ (Opt.dir z)), ?_, ?_⟩
  · intro z hz
    have h : ret z < 0 := hs _ hz
    have hdir : CAt k Opt.dir z := Opt.contDiffAt_dir h
    by_cases he : Opt.dir z = -p
    · apply (CAt.const 0).congr
      rw [← he] at hc₀
      filter_upwards [hdir.continuousAt.eventually hc₀] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
    obtain ⟨h₁, h₂, -⟩ := hσ _ (Opt.len_dir h) he
    have hm : ((ret z, uncY z), σ (Opt.dir z)) ∈ tube s := ⟨hz, h₂⟩
    exact (hc.contDiffAt.comp z hdir).smul ((hf _ hm).comp z
      (((Opt.contDiffAt_ret h).prodMk (Opt.contDiffAt_uncY h)).prodMk
        ((h₁.lower le_top).comp z hdir)))
  · intro x hx
    have hu := hs _ hx.1
    beta_reduce
    rw [ret_project hu hx.2, uncY_project hu hx.2, dir_project hu hx.2]
    by_cases he : theta x.2 = -p
    · rw [he, hc₀.self_of_nhds, Pi.zero_apply, zero_smul, zero_smul]
    obtain ⟨-, h₁, h₂⟩ := hσ _ (len_theta hx.2) he
    congr 1
    symm
    exact eq_of_dv (fun z hz => (hf z hz).diff hk) hd hx h₁ rfl h₂.symm

/-- Spin-zero fields descend without loss of regularity.
We have `COn` even if the region has boundary: construct ambient
extension by blending two section-based extensions via cutoffs. -/
lemma exists_base (hs : ∀ p ∈ s, p.1 < 0)
    (hk : 1 ≤ k) (hf : COn k f (tube s)) (hd : ∀ x ∈ tube s, dv f x = 0) :
    ∃ w, COn k w (base s) ∧ EqOn f (w ∘ project) (tube s) := by
  let p := axis (X 3) 2
  have hp : len p = 1 := len_axis _
  let a (v : X 3) := v 2 + 1/2
  have ha : ContDiff ℝ k a := (contDiff_apply ..).add contDiff_const
  let c := Real.smoothTransition ∘ a
  have hc : ContDiff ℝ k c := Real.smoothTransition.contDiff.comp ha
  have h₀ : c =ᶠ[𝓝 (-p)] 0 := by
    have h : a (-p) < 0 := by norm_num [a, p]
    filter_upwards [ha.continuous.continuousAt.eventually (gt_mem_nhds h)] with v hv
    exact Real.smoothTransition.zero_of_nonpos hv.le
  have h₁ : (fun v => 1 - c v) =ᶠ[𝓝 (- -p)] 0 := by
    rw [neg_neg]
    have h : 1 < a p := by norm_num [a, p]
    filter_upwards [ha.continuous.continuousAt.eventually (lt_mem_nhds h)] with v hv
    exact sub_eq_zero.mpr (Real.smoothTransition.one_of_one_le hv.le).symm
  obtain ⟨u, hu, hu'⟩ := weighted_base hs hk hf hd hp hc h₀
  obtain ⟨v, hv, hv'⟩ := weighted_base hs hk hf hd ((len_neg _).trans hp)
    (contDiff_const.sub hc) h₁
  refine ⟨u + v, fun z hz => (hu z hz).add (hv z hz), ?_⟩
  intro x hx
  rw [Function.comp_apply, Pi.add_apply, hu' _ hx, hv' _ hx, sub_smul, one_smul,
    add_sub_cancel]

/-! ### Regions with dense interior -/

lemma base_mem_interior {z : X 4} (hz : ret z < 0)
    (hi : (ret z, uncY z) ∈ interior s) : z ∈ interior (base s) :=
  mem_interior_iff_mem_nhds.mpr
    ((Opt.continuous_ret.continuousAt.prodMk (Opt.contDiffAt_uncY (k := 0) hz).continuousAt)
      (mem_interior_iff_mem_nhds.mp hi))

lemma base_dense (hs : ∀ p ∈ s, p.1 < 0) (hd : s ⊆ closure (interior s)) :
    base s ⊆ closure (interior (base s)) := by
  intro z hz
  have hu : ret z < 0 := hs _ hz
  let f (p : Plane) := projectBasic p.1 p.2 (Opt.dir z)
  have hf : Continuous f := (Opt.contDiff_projectBasic (k := 0)).continuous.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hm : MapsTo f (interior s) (interior (base s)) := by
    intro p hp
    have hn := hs _ (interior_subset hp)
    have hr : ret (f p) = p.1 := Opt.ret_projectBasic hn (Opt.len_dir hu)
    have hy : uncY (f p) = p.2 := Opt.uncY_projectBasic hn (Opt.len_dir hu)
    exact base_mem_interior (hr.trans_lt hn) (by rwa [hr, hy])
  have he : f (ret z, uncY z) = z := Opt.projectBasic_self hu
  exact he ▸ hm.closure hf (hd hz)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
