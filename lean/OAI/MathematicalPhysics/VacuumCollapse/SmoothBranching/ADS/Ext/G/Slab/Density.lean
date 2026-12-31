module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Ellipse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Ladder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Raw

/-!
# Strong density for the gauge operator

In addition to L invertible on H (coercivity), we need the regularity step:
`elliptic` (the strong L* operator) applied to tests has dense range in weighted L².
We exploit a ladder of finite-dimensional polynomial spaces on the ball. This
handles wall issues without spherical harmonic decompositions.

Also prepares the strong space for the extension and splitting argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Tracking low jets

Some conveniences for differentiating spatial cutoffs and compositions.
-/

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

abbrev DD (f : X3 → A) := D (D f)

theorem DD_congr {f g : X3 → A} {x : X3} (h : f =ᶠ[𝓝 x] g) : DD f x = DD g x :=
  D_congr (h.eventuallyEq_nhds.mono fun _ k => D_congr k)

/-- Estimate at scale r, through 1 or 2 derivatives according to deep.
We track smoothness too. -/
structure Track (deep : Bool) (x : Hy X3) (r : Hy ℝ) (f : Hy (X3 → A)) (a : Hy ℝ) : Prop where
  cd : Ev (ContDiffAt ℝ ∞ f x)
  val : ‖f x‖ ≲ a
  der : ‖D f x‖ ≲ a / r
  second : deep → ‖DD f x‖ ≲ a / r^2

namespace Track

section
variable {f g : X3 → A} {x : X3} {s : X3 → ℝ} {φ : X3 → X3}

theorem diff_near (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((h.of_le (show 1 ≤ _ by decide)).eventually (by decide)).mono
    fun _ k => k.differentiableAt (by decide)

theorem here (h : ContDiffAt ℝ ∞ f x) : Fine {x} f := by
  simpa only [Fine, Set.mem_singleton_iff, forall_eq] using h

theorem sum_jet (h : ContDiffAt ℝ ∞ f x) (k : ContDiffAt ℝ ∞ g x) :
    D (fun y => f y + g y) x = D f x + D g x ∧
    DD (fun y => f y + g y) x = DD f x + DD g x := by
  have e : D (fun y => f y + g y) =ᶠ[𝓝 x] fun y => D f y + D g y :=
    ((diff_near h).and (diff_near k)).mono fun _ t => funext fun _ => pd_fun_add t.1 t.2
  exact ⟨e.self_of_nhds, (D_congr e).trans (funext fun _ => pd_fun_add
    ((smoothAt_D h).differentiableAt (by decide))
    ((smoothAt_D k).differentiableAt (by decide)))⟩

theorem smul_jet (h : ContDiffAt ℝ ∞ s x) (k : ContDiffAt ℝ ∞ f x) :
    D (fun y => s y • f y) x = (fun i => D s x i • f x + s x • D f x i) ∧
    DD (fun y => s y • f y) x = fun j i =>
      (DD s x j i • f x + D s x i • D f x j) + (D s x j • D f x i + s x • DD f x j i) := by
  let d := fun y i => D s y i • f y + s y • D f y i
  have e : D (fun y => s y • f y) =ᶠ[𝓝 x] d :=
    ((diff_near h).and (diff_near k)).mono fun _ t => funext fun _ => pd_fun_smul t.1 t.2
  refine ⟨e.self_of_nhds, (D_congr e).trans ?_⟩
  apply usingStencil {x} d
  · unfold d
    stencil [here h, here k]
  · exact fun t => t.eval rfl

theorem comp_der (h : DifferentiableAt ℝ f (φ x)) (k : DifferentiableAt ℝ φ x) :
    D (fun y => f (φ y)) x = fun i => ∑ j, D φ x i j • D f (φ x) j :=
  funext fun _ => (pd_comp h k).trans (fderiv_apply_eq_sum_pd ..)

theorem comp_jet (h : ContDiffAt ℝ ∞ f (φ x)) (k : ContDiffAt ℝ ∞ φ x) :
    D (fun y => f (φ y)) x = (fun i => ∑ j, D φ x i j • D f (φ x) j) ∧
    DD (fun y => f (φ y)) x = fun u i =>
      ∑ j, (DD φ x u i j • D f (φ x) j +
        D φ x i j • (∑ t, D φ x u t • DD f (φ x) t) j) := by
  let d := fun y i => ∑ j, D φ y i j • D f (φ y) j
  have e : D (fun y => f (φ y)) =ᶠ[𝓝 x] d :=
    ((k.continuousAt.eventually (diff_near h)).and (diff_near k)).mono
      fun _ t => comp_der t.1 t.2
  refine ⟨e.self_of_nhds, (D_congr e).trans ?_⟩
  have s : Fine {x} (fun y => D f (φ y)) := here ((smoothAt_D h).comp x k)
  apply usingStencil {x} d
  · unfold d
    stencil [here k, s]
  · intro t
    rw [t.eval rfl,
      comp_der ((smoothAt_D h).differentiableAt (by decide)) (k.differentiableAt (by decide))]

theorem const_jet (c : A) :
    D (fun _ => c) x = 0 ∧ DD (fun _ => c) x = 0 := by
  have e : D (fun _ => c) = 0 := funext fun _ => funext fun _ => pd_const c
  simp [DD, e, D_zero]

end

variable {d : Bool} {x : Hy X3} {f g : Hy (X3 → A)} {s : Hy (X3 → ℝ)}
  {r a b : Hy ℝ}

theorem mono (h : Track d x r f a) (e : a ≲ b) : Track d x r f b where
  cd := h.cd
  val := h.val.trans e
  der := by ugrow [h.der, e]
  second k := by ugrow [h.second k, e]

theorem congr (h : Track d x r f a) (e : Ev (g =ᶠ[𝓝 x] f)) : Track d x r g a where
  cd := (h.cd.and e).mono fun t => t.1.congr_of_eventuallyEq t.2
  val := via_norm (e.mono (·.self_of_nhds)) h.val
  der := via_norm (e.mono D_congr) h.der
  second k := via_norm (e.mono DD_congr) (h.second k)

theorem const {c : Hy A} (e : ‖c‖ ≲ a) : Track d x r (fun _ => c) a where
  cd := .of_forall contDiffAt_const
  val := e
  der := via_norm (.of_forall (const_jet c).1) (by vgrow [])
  second _ := via_norm (.of_forall (const_jet c).2) (by vgrow [])

theorem add (h : Track d x r f a) (k : Track d x r g a) :
    Track d x r (fun y => f y + g y) a := by
  have t := h.cd.and k.cd
  have j := t.mono fun p => sum_jet p.1 p.2
  exact
    { cd := t.mono fun p => p.1.add p.2
      val := by vgrow [h.val, k.val]
      der := via_norm j.left (by vgrow [h.der, k.der])
      second := fun l => via_norm j.right (by vgrow [h.second l, k.second l]) }

theorem smul (h : Track d x r s b) (k : Track d x r f a) :
    Track d x r (fun y => s y • f y) (b * a) := by
  have t := h.cd.and k.cd
  have j := t.mono fun p => smul_jet p.1 p.2
  exact
    { cd := t.mono fun p => p.1.smul p.2
      val := by vgrow [h.val, k.val]
      der := via_norm j.left (by slab_bound [h.der, k.der, h.val, k.val])
      second := fun l => via_norm j.right (by
        slab_bound [h.second l, k.second l, h.der, k.der, h.val, k.val]) }

theorem mul {t : Hy (X3 → ℝ)} (h : Track d x r s b) (k : Track d x r t a) :
    Track d x r (fun y => s y * t y) (b * a) := h.smul k

theorem scale (h : Track d x r f a) (c : ℝ) : Track d x r (fun y => c • f y) a :=
  ((const (show ‖c‖ ≲ 1 by vgrow [])).smul h).mono (by ugrow [])

theorem sub (h : Track d x r f a) (k : Track d x r g a) :
    Track d x r (fun y => f y - g y) a := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (k.scale (-1))

theorem comp {φ : Hy (X3 → X3)} (h : Track d (φ x) 1 f a) (k : Track d x r φ 1) :
    Track d x r (fun y => f (φ y)) a := by
  have t := h.cd.and k.cd
  have j := t.mono fun p => comp_jet p.1 p.2
  exact
    { cd := t.mono fun p => p.1.comp _ p.2
      val := h.val
      der := via_norm j.left (by slab_bound [h.der, k.der])
      second := fun l => via_norm j.right (by
        slab_bound [h.second l, k.second l, h.der, k.der]) }

omit [NormedSpace ℝ A] in
theorem compact_val {K : Set X3} (hk : IsCompact K) (hx : Ev (x ∈ K))
    {f : X3 → A} (h : ContinuousOn f K) : ‖f x‖ ≲ 1 := by
  obtain ⟨C, k⟩ := hk.exists_bound_of_continuousOn h
  vgrow [hx.mono (k _)]

theorem compact (d : Bool) {K : Set X3} (hk : IsCompact K) (hx : Ev (x ∈ K))
    {f : X3 → A} (h : Fine K f) : Track d x 1 f 1 := by
  exact
    { cd := hx.mono (h _)
      val := compact_val hk hx (fun y hy => (h y hy).continuousAt.continuousWithinAt)
      der := (compact_val hk hx (fun y hy =>
        (h.der y hy).continuousAt.continuousWithinAt)).trans (by ugrow [])
      second := fun _ => (compact_val hk hx (fun y hy =>
        (h.der.der y hy).continuousAt.continuousWithinAt)).trans (by ugrow []) }

theorem standard (d : Bool) (hx : ‖x‖ ≲ 1)
    {f : X3 → A} (h : ContDiff ℝ ∞ f) : Track d x 1 f 1 := by
  obtain ⟨C, _, k⟩ := hx
  exact compact d (isCompact_closedBall 0 C) (k.mono fun l => by simpa using l) (.of h)

theorem zoom (h : Track d x 1 f a) (hr : r ≲ 1) (hp : Ev (0 < r))
    (hv : ‖f x‖ ≲ b) (hb : a * r ≲ b) : Track d x r f b where
  cd := h.cd
  val := hv
  der := by ugrow [h.der, hp, hb]
  second k := by ugrow [h.second k, hr, hp, hb]

theorem small (h : Track d x 1 f a) (hr : r ≲ 1) (hp : Ev (0 < r)) :
    Track d x r f a := h.zoom hr hp h.val (by ugrow [hr])

theorem chain (h : Track d x r s 1) {g : ℝ → A} (k : ContDiff ℝ ∞ g) :
    Track d x r (fun y => g (s y)) 1 := by
  let u : X3 := fun _ => 1
  have t := (h.smul (const (show ‖u‖ ≲ 1 by vgrow []))).mono (show 1*1 ≲ 1 by ugrow [])
  have hg : ContDiff ℝ ∞ (fun y : X3 => g (y 0)) :=
    k.comp (contDiff_pi.mp contDiff_id 0)
  simpa [u] using (standard d t.val hg).comp (φ := fun y => s y • u) t

theorem step (h : Track d x r s a) (δ : Hy ℝ) (he : a ≲ δ) :
    Track d x r (fun y => Real.smoothTransition (s y / δ - 1)) 1 := by
  have t : Track d x r (fun y => s y / δ) 1 := by
    simp only [div_eq_mul_inv]
    exact (h.mul (const (show ‖δ⁻¹‖ ≲ δ⁻¹ by vgrow []))).mono (by ugrow [he])
  exact (t.sub (const (by vgrow []))).chain Real.smoothTransition.contDiff

end Track

end

theorem exists_near {A : Type} (l : Filter A) [l.NeBot] [l.IsCountablyGenerated] :
    ∃ x : Hy A, Near l x := by
  by_contra! h
  have e : ∀ᶠ _ in l, False := eventually_iff_near.mpr fun x hx => (h x hx).elim
  exact e.exists.choose_spec

theorem near_right {x : Hy ℝ} (h : Near (𝓝[>] 0) x) :
    Ev (0 < x) ∧ (x ≺ 1) :=
  ⟨h.ev self_mem_nhdsWithin, near_zero_iff.mp (h.tendsto.mono_right nhdsWithin_le_nhds)⟩

theorem tiny_lt {x : Hy ℝ} (h : x ≺ 1) {c : ℝ} (hc : 0 < c) : Ev (x < c) :=
  (near_zero_iff.mpr h).ev (gt_mem_nhds hc)

theorem tiny : ∃ x : Hy ℝ, Ev (0 < x) ∧ (x ≺ 1) := by
  obtain ⟨x, hx⟩ := exists_near (𝓝[>] (0 : ℝ))
  exact ⟨x, near_right hx⟩

theorem Test.of_ltwo_tiny {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : X3 → A} {U} (h : Test U f) (s : ltwo f ≺ 1) : f = 0 := by
  funext x
  by_contra hx
  have p : 0 < ltwo f := Real.sqrt_pos.mpr <|
    (h.smooth.continuous.norm.pow _).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (by simp only [sq]; exact h.cpt.norm.mul_right)
      (fun _ => sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  exact s (by ugrow [p])

namespace PolynomialLift

/-! ## The polynomial equation

`P` acts on p by computing elliptic(z³ p) / z².
It preserves polynomial degree. -/

private def lift (m : ℝ) (p : Smearing) : Smearing :=
  fun x => (z m x ^ 2 * z m x) • p x

private def amp (m : ℝ) (p : Smearing) (x : X3) (i : I3) : Smear :=
  z m x • D p x i + (3 * D (z m) x i) • p x

private def stress (m : ℝ) (p : Smearing) (x : X3) : M3 :=
  tf (Matrix.of fun i j => (amp m p x i).2 j + D (z m) x i * (p x).2 j)

private def P (m : ℝ) (p : Smearing) : Smearing := fun x =>
  ((∑ i, (-(D (amp m p) x i i).1 - D (z m) x i * (D p x i).1)) + 3 * m^2 * (p x).1,
    fun j => -(∑ i, D (stress m p) x i i j))

section
variable (m : ℝ) {p : Smearing} (hp : ContDiff ℝ ∞ p)

include hp

private theorem amp_fine : Fine Set.univ (amp m p) := by
  unfold amp
  stencil [hp, smooth_z m]

private theorem stress_fine : Fine Set.univ (stress m p) := by
  unfold stress
  simp only [tf, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  stencil [hp, smooth_z m, amp_fine m hp]

private theorem D_lift :
    D (lift m p) = fun x => z m x ^ 2 • amp m p x := by
  apply usingStencil Set.univ (lift m p)
  · unfold lift
    stencil [hp, smooth_z m]
  intro s
  funext x i
  rw [s.eval (Set.mem_univ _), Pi.smul_apply, amp]
  module

omit hp in
private theorem led (x : X3) (i : I3) :
    lead m x i = D (z m) x i / z m x := by
  rw [(stencil_z Set.univ m).eval (Set.mem_univ _), lead, Pi.smul_apply, smul_eq_mul]
  ring

private theorem strain_lift :
    strain m 1 (lift m p) = fun x => z m x ^ 2 • stress m p x := by
  funext x
  rw [strain, D_lift m hp, stress, ← tf_smul]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.of_apply, lift, Pi.smul_apply, Prod.smul_snd,
    smul_eq_mul, led]
  by_cases h : z m x = 0
  · simp [h]
  · field_simp

omit hp in
private theorem dz_sq (x : X3) : (∑ i, D (z m) x i ^ 2) = m^2 * (1 - z m x) := by
  rw [(stencil_z Set.univ m).eval (Set.mem_univ _)]
  simp only [mul_pow, ← Finset.mul_sum]
  simp only [sq, z, dotProduct]
  ring

private theorem formula {x : X3} (hx : x ∈ ball m) :
    elliptic m (lift m p) x = z m x ^ 2 • P m p x := by
  have nz := (z_pos hx).ne'
  rw [elliptic, D_lift m hp, strain_lift m hp, P]
  have zs := (Stencil.of_global Set.univ (smooth_z m)).square
  apply Prod.ext
  · let a := fun i => -(D (amp m p) x i i).1 - D (z m) x i * (D p x i).1
    rw [(zs.smul (Stencil.of_fine (amp_fine m hp))).eval (Set.mem_univ _)]
    simp only [lift, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    apply Eq.trans (congrArg (· + _) (show _ = ∑ i, (z m x ^ 2 * a i -
      (3 * z m x * (p x).1) * D (z m) x i ^ 2) from Finset.sum_congr rfl fun i _ => ?_))
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, dz_sq]
      unfold a
      field_simp; ring
    · unfold a
      rw [led, amp]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      ring
  · funext j
    simp only [Prod.smul_snd, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, divW,
      (zs.smul (Stencil.of_fine (stress_fine m hp))).eval (Set.mem_univ _)]
    rw [mul_neg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, led]
    field_simp
    ring

end

private theorem preserves (m : ℝ) {p : Smearing} {n : ℕ} (hp : Rows (n+1) p) :
    Rows (n+1) (P m p) := by
  have zrow : Rung 2 (z m) :=
    (Rung.const _ _).sub ((Rung.sum fun i => (Rung.coord i).mul (Rung.coord i)).times _)
  have ar (i : I3) : Rows (n+1+1) (fun x => amp m p x i) :=
    (((hp.der i).var_smul zrow).mono (by omega)).add
      ((hp.var_smul ((zrow.der i).times 3)).mono (by omega))
  have mat (i j : I3) : Rung (n+1+1)
      (fun x => (amp m p x i).2 j + D (z m) x i * (p x).2 j) :=
    ((ar i).space j).add (((zrow.der i).mul (hp.space j)).mono (by omega))
  have sr (i j : I3) : Rung (n+1+1) (fun x => stress m p x i j) :=
    (((mat i j).add (mat j i)).div 2).sub (((Rung.sum fun k => mat k k).times _).div 3)
  have da (i : I3) : Rung (n+1) (fun x => (D (amp m p) x i i).1) := by
    simpa only [((Stencil.of_fine (amp_fine m hp.smooth)).get i).eval (Set.mem_univ _)]
      using ((ar i).der i).time
  have ds (i j : I3) : Rung (n+1) (fun x => D (stress m p) x i i j) := by
    have h := ((Stencil.of_fine (stress_fine m hp.smooth)).row i).get j
    simpa only [h.eval (Set.mem_univ _)] using (sr i j).der i
  exact
    { time := (Rung.sum fun i => (da i).neg.sub
        (((zrow.der i).mul (hp.der i).time).mono (by omega))).add (hp.time.times _)
      space := fun j => (Rung.sum fun i => ds i j).neg }

/-! ## Wall cutoff -/

private def cut (m δ : ℝ) (p : Smearing) : Smearing := fun x =>
  Real.smoothTransition (z m x / δ - 1) • lift m p x

section
variable {m δ : ℝ} {p : Smearing}

private theorem compact (hm : 0 < m) (hδ : 0 ≤ δ) : IsCompact {x | δ ≤ z m x} := by
  apply (compact_rad_le (2 / m)).of_isClosed_subset
    (isClosed_le continuous_const (smooth_z m).continuous)
  intro x hx
  have e := hδ.trans hx
  rw [z, ← rad_sq] at e
  apply (le_div_iff₀ hm).mpr
  apply le_of_sq_le_sq _ (by norm_num)
  linarith

private theorem test_cut (hm : 0 < m) (hδ : 0 < δ) (hp : ContDiff ℝ ∞ p) :
    Test (ball m) (cut m δ p) := by
  have l : ContDiff ℝ ∞ (lift m p) :=
    (((smooth_z m).pow 2).mul (smooth_z m)).smul hp
  refine Test.of_support (.of ((Real.smoothTransition.contDiff.comp
    (((smooth_z m).div_const δ).sub contDiff_const)).smul l))
    (compact hm hδ.le) (fun _ hx => hδ.trans_le hx) ?_
  intro x hx
  have k : z m x / δ ≤ 1 := (div_le_one hδ).mpr (le_of_not_ge hx)
  rw [cut, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr k), zero_smul]

private theorem cut_mix (m δ c : ℝ) (p q : Smearing) :
    cut m δ (c • p + q) = c • cut m δ p + cut m δ q := by
  funext x
  simp only [cut, lift, Pi.smul_apply, Pi.add_apply]
  module

private theorem cut_high (p : Smearing) (hδ : 0 < δ) {x : X3} (hx : 2 * δ < z m x) :
    cut m δ p =ᶠ[𝓝 x] lift m p := by
  filter_upwards [(smooth_z m).continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  have g : 2 ≤ z m y / δ := (le_div_iff₀ hδ).mpr (le_of_lt hy)
  rw [cut, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

private theorem elliptic_congr (m : ℝ) {ξ η : Smearing} {x : X3} (e : ξ =ᶠ[𝓝 x] η) :
    elliptic m ξ x = elliptic m η x := by
  have s : strain m 1 ξ =ᶠ[𝓝 x] strain m 1 η :=
    e.eventuallyEq_nhds.mono fun _ k => by rw [strain, strain, D_congr k, k.self_of_nhds]
  unfold elliptic divW
  rw [D_congr e, show D (D ξ) x = _ from DD_congr e, e.self_of_nhds, D_congr s, s.self_of_nhds]

private theorem high (hp : ContDiff ℝ ∞ p) (hδ : 0 < δ) {x : X3} (hx : 2 * δ < z m x) :
    elliptic m (cut m δ p) x = z m x ^ 2 • P m p x :=
  (elliptic_congr m (cut_high p hδ hx)).trans (formula m hp ((by positivity : 0 < 2 * δ).trans hx))

private theorem zero_ball (m : ℝ) : (0 : X3) ∈ ball m := by simp [ball, z]

private theorem linear (hm : 0 < m) (n : ℕ) : Line (Rows (n+1)) (P m) := by
  intro c p q hp hq
  have hs := (hp.smul c).add hq
  apply (preserves m hs).eq_of_near (((preserves m hp).smul c).add (preserves m hq)) (x := 0)
  filter_upwards [(ball_open m).mem_nhds (zero_ball m)] with x hx
  let δ := z m x / 3
  have hz := z_pos hx
  have hd : 0 < δ := by unfold δ; positivity
  have hx' : 2 * δ < z m x := by unfold δ; linarith
  rw [Pi.add_apply, Pi.smul_apply]
  apply smul_right_injective _ (pow_ne_zero 2 hz.ne')
  beta_reduce
  rw [← high hs.smooth hd hx', cut_mix,
    line_elliptic .rfl c (test_cut hm hd hp.smooth) (test_cut hm hd hq.smooth),
    Pi.add_apply, Pi.smul_apply, high hp.smooth hd hx', high hq.smooth hd hx',
    smul_add, smul_comm c]

end

section

variable {m : ℝ} {x : Hy X3} {δ : Hy ℝ} {p : Smearing} {n : ℕ}

private theorem ball_bound (hm : 0 < m) (hx : Ev (x ∈ ball m)) :
    (‖x‖ ≲ 1) ∧ (R x ≐ 1) ∧ (z m x ≲ 1) ∧ (ℓ m x ≐ z m x) := by
  ugrow [local_bound (by ugrow []) hx, hm]

private theorem error (hm : 0 < m) (hd : Ev (0 < δ)) (hp : Rows (n+1) p)
    (hx : Ev (x ∈ ball m)) :
    ‖elliptic m (cut m δ p) x - z m x ^ 2 • P m p x‖ ≲ δ := by
  rcases caseEv (2 * δ < z m x) with hi|hi
  · have e := (hd.and hi).mono fun t => high hp.smooth t.1 t.2
    vgrow [e.mono sub_eq_zero.mpr]
  have hz := hx.mono z_pos
  obtain ⟨xb, rb, zb, lb⟩ := ball_bound hm hx
  have zd : z m x ≲ δ := by ugrow [hz, hi.mono le_of_not_gt]
  have zt : Track true x (z m x) (z m) (z m x) :=
    (Track.standard true xb (smooth_z m)).zoom zb hz (by vgrow []) (by ugrow [])
  have ct : Track true x (z m x) (cut m δ p) (z m x ^ 3) := by
    unfold cut lift
    simp only [sq]
    exact ((zt.step δ zd).smul (((zt.mul zt).mul zt).smul
      ((Track.standard true xb hp.smooth).small zb hz))).mono (by ugrow [])
  have ess : size2 m (cut m δ p) x ≲ z m x := by
    have dd := ct.second rfl
    unfold DD at dd
    unfold size2 hval
    vgrow [ct.val, ct.der, dd, hz, lb]
  have test := hd.mono fun h => test_cut hm h hp.smooth
  vgrow [ess, zd, zb, elliptic_bound (by ugrow []) hx test,
    (Track.standard true xb (preserves m hp).smooth).val]

private theorem weight_of_unif (hm : 0 < m) {f : Hy Smearing}
    (hf : Ev (Test (ball m) f)) (b : ∀ y : Hy X3, Ev (y ∈ ball m) → ‖f y‖ ≲ δ) :
    weight f ≲ δ := by
  apply Pool.ltwo
  pool_with [Pool.compact (compact hm (le_refl 0))]
  intro y t c
  rcases caseEv (y ∈ ball m) with hy|hy
  · vgrow [c (hy.mono fun k => (z_pos k).le), b y hy, ball_bound hm hy]
  · vgrow [(hf.and hy).mono fun k => k.1.eq_zero k.2]

private theorem cut_thicken (p : Smearing) (m : ℝ) {r s : ℝ} (hr : 0 < r)
    (hrs : 2*r ≤ s) (y : X3) : ‖cut m s p y‖ ≤ ‖cut m r p y‖ := by
  by_cases hi : s < z m y
  · rw [(cut_high p hr (hrs.trans_lt hi)).self_of_nhds, cut, norm_smul,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · have e : z m y / s ≤ 1 := (div_le_one (by linarith)).mpr (le_of_not_gt hi)
    rw [cut, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e), zero_smul, norm_zero]
    exact norm_nonneg _

private theorem kernel [Ellipse] (hm : 0 < m) (hp : Rows (n+1) p)
    (e : P m p = 0) : p = 0 := by
  obtain ⟨r, hr, sr⟩ := tiny
  have t := hr.mono fun h => test_cut hm h hp.smooth
  have b : cost m (cut m r p) ≲ r := by
    apply (Ellipse.strong (by ugrow []) t).1.trans
    refine weight_of_unif hm (t.mono (test_elliptic .rfl)) ?_
    intro y hy
    simpa [e] using error hm hr hp hy
  have q : (0:ℝ) < 1/4 := by norm_num
  have s : ltwo (cut m (1/4) p) ≲ r := by
    have q' : Ev (2*r < 1/4) := tiny_lt (by ugrow [sr]) q
    apply Pool.ltwo
    pool_with [cost_pool t]
    intro y u h
    have j := (hr.and q').mono fun k => cut_thicken p m k.1 k.2.le y
    rcases caseEv (y ∈ ball m) with hy|hy
    · vgrow [j, b, h, ball_bound hm hy,
        size_info (cut m r p) hy, h_info (cut m r p) hy]
    · vgrow [j, (t.and hy).mono fun k => k.1.eq_zero k.2]
  have k := (test_cut hm q hp.smooth).of_ltwo_tiny (s.trans_strict sr)
  apply hp.eq_of_near (Rows.zero (n := 0)) (x := 0)
  have hi : 2 * (1/4) < z m 0 := by norm_num [z]
  filter_upwards [(smooth_z m).continuous.continuousAt.eventually (lt_mem_nhds hi)] with y hy
  have eq := congrFun k y
  rw [(cut_high p q hy).self_of_nhds, lift, Pi.zero_apply] at eq
  have g := ((by positivity : 0 < (2:ℝ)*(1/4)).trans hy).ne'
  exact (smul_eq_zero.mp eq).resolve_left (mul_ne_zero (pow_ne_zero _ g) g)

private theorem uniform [Ellipse] (hm : 0 < m) {f} (hf : Test (ball m) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : Smearing, Test (ball m) ξ ∧ ∀ y ∈ ball m, ‖elliptic m ξ y - f y‖ < ε := by
  have hz : Fine (ball m) (fun y => (z m y ^ 2)⁻¹) := fun _ hy =>
    (((smooth_z m).pow 2).contDiffAt.inv (pow_ne_zero _ (z_pos hy).ne'))
  have ht : Test (ball m) (fun y => (z m y ^ 2)⁻¹ • f y) := by stencil [hz, hf]
  obtain ⟨k, q, hq, bq⟩ := Rows.approx ht.smooth.continuous (compact hm le_rfl) (half_pos hε)
  obtain ⟨p, hp, e⟩ := solve_table (rows (k+1)) (P m) (fun _ => preserves m)
    (linear hm k) (fun _ => kernel hm) (hq.mono (Nat.le_succ k))
  change Rows (k+1) p at hp
  obtain ⟨r, hr, sr⟩ := tiny
  have close : Ev (∀ y ∈ ball m, ‖elliptic m (cut m r p) y - z m y ^ 2 • q y‖ < ε/2) := by
    rw [← e]
    exact ev_forall.mpr fun _ => ev_imp.mpr fun hy =>
      tiny_lt ((error hm hr hp hy).trans_strict sr) (half_pos hε)
  obtain ⟨i, hi, c⟩ := (hr.and close).exists_point
  refine ⟨_, test_cut hm hi hp.smooth, fun y hy => ?_⟩
  apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (z m y ^ 2 • q y) _)
  rw [← add_halves ε]
  refine add_lt_add (c y hy) ?_
  rw [← smul_inv_smul₀ (pow_ne_zero 2 (z_pos hy).ne') (f y), ← smul_sub,
    norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (z_pos hy).le (z_le_one _ _))).trans_lt (bq y (z_pos hy).le)

end

end PolynomialLift

open PolynomialLift in
/-- Strong density step, expressed as approximation to infinitesimal
error (for fixed positive m). -/
theorem strong_approx [Ellipse] {m : ℝ} (hm : 0 < m) {f : Smearing} (hf : Test (ball m) f) :
    ∃ ξ : Hy Smearing, Ev (Test (ball m) ξ) ∧ (weight (elliptic m ξ - f) ≺ 1) := by
  obtain ⟨ε, he, se⟩ := tiny
  obtain ⟨ξ, hξ⟩ := ev_exists.mp (he.mono (uniform hm hf))
  refine ⟨ξ, hξ.left, Bound.trans_strict (weight_of_unif hm ?_ ?_) se⟩
  · exact hξ.left.mono fun h => (test_elliptic .rfl h).sub' hf
  · intro y hy
    simp only [Pi.sub_apply]
    vgrow [((hξ.right.all y).and hy).mono fun h => h.1 h.2]

/-! ## Inverses -/

private theorem inverse_of_quad {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} {k : ℝ} (hp : 0 ≤ k)
    (h : ∀ x, ‖x‖^2 ≤ k * ⟪A x, x⟫_ℝ) :
    A.IsInvertible ∧ ‖A.inverse‖ ≤ k := by
  have b (x : E) : ‖x‖ ≤ k * ‖A x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
    rw [← sq, mul_assoc]
    exact (h x).trans (mul_le_mul_of_nonneg_left (real_inner_le_norm ..) hp)
  have i := A.antilipschitz_of_bound (K := ⟨k, hp⟩) b
  let S := A.range
  have : CompleteSpace S := (i.isClosed_range A.uniformContinuous).completeSpace_coe
  have r : S = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    apply bot_unique
    intro x hx
    have s := h x
    rw [(S.mem_orthogonal x).mp hx (A x) ⟨x, rfl⟩, mul_zero] at s
    exact Submodule.mem_bot _ |>.mpr (norm_eq_zero.mp (by nlinarith))
  have e : A.IsInvertible :=
    ⟨.ofBijective A (LinearMap.ker_eq_bot.mpr i.injective) r, rfl⟩
  exact ⟨e, A.inverse.opNorm_le_bound hp fun y =>
    (b _).trans (by rw [e.self_apply_inverse])⟩

theorem L_inverse [Ellipse] (m : ℝ) :
    (L m).IsInvertible ∧ ‖(L m).inverse‖ ≤ 100 := by
  apply inverse_of_quad (by norm_num)
  apply (hValid m).induct (isClosed_le (continuous_norm.pow 2) (continuous_const.mul
    ((L m).continuous.inner continuous_id')))
  intro ξ h
  simp only [Pi.pow_apply, Pi.mul_apply]
  rw [L_rule h h]
  exact Ellipse.coercive h

theorem inverse_bound [Ellipse] (m : Hy ℝ) : ‖(L m).inverse‖ ≲ 1 := by
  have h := Ev.of_forall (L_inverse m).2
  vgrow [h]

theorem inverse_near_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E →L[ℝ] E} (h : ‖A - 1‖ ≤ 1/2) : A.IsInvertible ∧ ‖A.inverse‖ ≤ 2 := by
  rw [norm_sub_rev] at h
  have i : A.IsInvertible :=
    ⟨.ofUnit (Units.oneSub (1-A) (h.trans_lt (by norm_num))), sub_sub_cancel ..⟩
  refine ⟨i, A.inverse.opNorm_le_bound (by norm_num) ?_⟩
  intro y
  have b := ((1-A).le_opNorm (A.inverse y)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [sub_apply, one_apply_eq_self, i.self_apply_inverse] at b
  linarith [norm_sub_norm_le (A.inverse y) y]

theorem inverse_small {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E]
    [∀ [UIdx], NormedSpace ℝ E] [∀ [UIdx], CompleteSpace E]
    {A : Family (E →L[ℝ] E)} (h : ‖A - 1‖ ≺ 1) :
    Ev A.IsInvertible ∧ (‖A.inverse‖ ≲ 1) := by
  have b := (tiny_lt h (by norm_num : (0:ℝ) < 1/2)).mono fun e => inverse_near_one e.le
  exact ⟨b.left, by vgrow [b.right]⟩

namespace High

/-! ## The strong space Z

Combines weighted L² sources for the elliptic equation and a
weighted H² gauge parameter space (the two viewpoints will be
identified by solving the elliptic equation). -/

def core (m : ℝ) : Core Smearing where
  ok := Test (ball m)
  dot f g := ∫ x, smearDot (R x • f x) (R x • g x)

abbrev Z (m : ℝ) := (core m).Space

/-- A test gauge parameter determines an element of Z. -/
def hat (m : ℝ) (ξ : Smearing) : Z m := (core m).ι (elliptic m ξ)

theorem valid (m : ℝ) : (core m).Valid := by
  refine Core.valid_integral _ Test.domain (fun f x => R x • f x) dotSmear
    (fun _ => test_weight) ?_ rfl
  intro c f g _ _
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm c]

theorem line_hat (m : ℝ) : Line (Test (ball m)) (hat m) := by
  intro c ξ η h k
  unfold hat
  rw [line_elliptic .rfl c h k]
  exact (valid m).lin c (test_elliptic .rfl h) (test_elliptic .rfl k)

section
variable {m : Hy ℝ} {ξ f : Hy Smearing}

theorem size (h : Ev (Test (ball m) f)) : ‖(core m).ι f‖ ≐ weight f :=
  dotSmear.ι_size (.of_forall (valid m)) h (h.mono test_weight) (.of_forall rfl)

theorem size_pool (h : Ev (Test (ball m) f)) :
    Pool fun x t => R x * ‖f x‖ ≲ ‖(core m).ι f‖ * t := by
  pool_with [weight_pool h]
  intro x t b
  vgrow [b, size h]

theorem size_lower (h : Ev (Test (ball m) f)) : ltwo f ≲ ‖(core m).ι f‖ := by
  apply Pool.ltwo
  pool_with [size_pool h]
  intro x t b
  have r := Ev.of_forall (one_le_R x)
  vgrow [b, r]

theorem hat_size [Ellipse] (hm : m ≲ 1) (h : Ev (Test (ball m) ξ)) :
    ‖hat m ξ‖ ≐ cost m ξ :=
  (size (h.mono (test_elliptic .rfl))).trans (Ellipse.strong hm h).symm

end

/-- Strong density. The H² parameter viewpoint too is dense. -/
theorem lens [Ellipse] {m : ℝ} (hm : 0 < m) : Lens (Test (ball m)) (hat m) := by
  refine ⟨Test.domain, line_hat m, fun z => ?_⟩
  refine (valid m).induct isClosed_closure ?_ z
  intro f hf
  obtain ⟨ξ, h, k⟩ := strong_approx hm hf
  have d : dist ((core m).ι f) (hat m ξ) ≺ 1 := by
    have t := h.mono (test_elliptic .rfl)
    have e : Ev (dist ((core m).ι f) (hat m ξ) = ‖(core m).ι (elliptic m ξ - f)‖) :=
      t.mono fun g => by rw [(valid m).map_sub g hf, dist_comm, dist_eq_norm]; rfl
    exact (Bound.of_ev_eq e).trans_strict ((size (t.mono (·.sub' hf))).1.trans_strict k)
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨i, hi, he⟩ := (h.and (tiny_lt d hε)).exists_point
  exact ⟨_, ⟨_, hi, rfl⟩, he⟩

/-! ### The weak parameter attached to a strong one -/

def weaken (φ : Smearing) : Smearing := fun x => (R x ^ 2)⁻¹ • φ x

def transfer (m : ℝ) : H m →L[ℝ] Z m :=
  (hCore m).map (fun φ => (core m).ι (weaken φ))

/-- The weak parameter. -/
def unpack (m : ℝ) : Z m →L[ℝ] H m :=
  adj (transfer m ∘L (L m).inverse)

private theorem test_weaken {U} {φ} (h : Test U φ) : Test U (weaken φ) := by
  unfold weaken
  have k : ContDiff ℝ ∞ (fun x => (R x ^ 2)⁻¹) :=
    (smooth_R.pow 2).inv (fun x => pow_ne_zero _ (R_pos x).ne')
  stencil [h, k]

private theorem transfer_ok (m : Hy ℝ) :
    Ev ((hCore m).HasMap (fun φ => (core m).ι (weaken φ)) (transfer m)) ∧
    (‖transfer m‖ ≲ 1) := by
  apply map_bound (.of_forall (hValid m))
  · apply Ev.of_forall
    intro i c φ ξ h k
    beta_reduce
    rw [← (valid m).lin c (test_weaken h) (test_weaken k)]
    congr 1
    funext x
    simp only [weaken, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm c]
  intro φ h b
  change Ev (Test (ball m) φ) at h
  apply (size (h.mono test_weaken)).1.trans
  apply Pool.ltwo
  pool_with [h_pool h]
  intro x t c
  unfold weaken
  rcases caseEv (x ∈ ball m) with hx|hx
  · have l := Ev.of_forall (ℓ_le x m)
    vgrow [c, b, h_info φ hx, l, hx.mono ℓ_pos]
  · vgrow [(h.and hx).mono fun k => k.1.eq_zero k.2]

theorem unpack_bound [Ellipse] (m : Hy ℝ) : ‖unpack m‖ ≲ 1 := by
  unfold unpack
  slab_bound [inverse_bound m, (transfer_ok m).2]

section

variable {m : ℝ} {φ ξ f : Smearing}

private theorem transfer_rule (h : Test (ball m) φ) :
    transfer m ((hCore m).ι φ) = (core m).ι (weaken φ) :=
  (ev_const.mp (transfer_ok m).1) h

private theorem transfer_pair (h : Test (ball m) φ) (k : Test (ball m) f) :
    ⟪transfer m ((hCore m).ι φ), (core m).ι f⟫_ℝ = ∫ x, smearDot (φ x) (f x) := by
  rw [transfer_rule h, (valid m).inner (test_weaken h) k]
  apply integral_congr_ae
  filter_upwards with x
  rw [weaken, smul_smul, (dotSmear.line' _).smul trivial _ trivial,
    (dotSmear.line _).smul trivial _ trivial]
  have e := (R_pos x).ne'
  simp only [smul_eq_mul]
  field_simp

private theorem transfer_dense (m : ℝ) : DenseRange (transfer m) := by
  apply (valid m).dense.mono
  rintro _ ⟨f, h, rfl⟩
  have hf : Test (ball m) f := h
  have g : Test (ball m) (fun x => R x ^ 2 • f x) := by stencil [smooth_R, hf]
  refine ⟨(hCore m).ι (fun x => R x ^ 2 • f x), ?_⟩
  rw [transfer_rule g]
  congr 1
  funext x
  exact inv_smul_smul₀ (pow_ne_zero _ (R_pos x).ne') _

variable [Ellipse]

private theorem unpack_pair (x : H m) (v : Z m) :
    ⟪L m x, unpack m v⟫_ℝ = ⟪transfer m x, v⟫_ℝ := by
  rw [unpack, adj, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
    (L_inverse m).1.inverse_apply_self]

theorem unpack_injective (m : ℝ) : Function.Injective (unpack m) := by
  intro u v e
  apply ext_inner_left ℝ
  intro y
  refine (transfer_dense m).induction_on y ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  · intro x
    rw [← unpack_pair, ← unpack_pair, e]

private theorem ext_L {u v : H m}
    (e : ∀ ⦃φ⦄, Test (ball m) φ →
      ⟪L m ((hCore m).ι φ), u⟫_ℝ = ⟪L m ((hCore m).ι φ), v⟫_ℝ) : u = v := by
  apply ext_inner_left ℝ
  intro x
  rw [← (L_inverse m).1.self_apply_inverse x]
  exact (hValid m).induct (isClosed_eq ((L m).continuous.inner continuous_const)
    ((L m).continuous.inner continuous_const)) e _

theorem unpack_hat (h : Test (ball m) ξ) :
    unpack m (hat m ξ) = (hCore m).ι ξ := by
  apply ext_L
  intro φ k
  rw [unpack_pair, hat, transfer_pair k (test_elliptic .rfl h), L_rule k h, lRaw_eq k h]

end

/-! ### Phase to Z -/

/-- Strong version of aux. -/
def detect (m : ℝ) : Y m →L[ℝ] Z m :=
  (yCore m).map (fun u => (core m).ι (gauge m u))

private theorem detect_ok {m : Hy ℝ} (hp : Ev (0 < m)) (hm : m ≲ 1) :
    Ev ((yCore m).HasMap (fun u => (core m).ι (gauge m u)) (detect m)) ∧
    (‖detect m‖ ≲ m⁻¹) := by
  apply map_bound (.of_forall (yValid m))
  · apply Ev.of_forall
    intro i c u v hu hv
    have h : Test (ball m) u := (show PairTest _ u from hu).toTest
    have k : Test (ball m) v := (show PairTest _ v from hv).toTest
    beta_reduce
    rw [line_gauge _ _ c h k]
    exact (valid m).lin c (test_gauge .rfl h) (test_gauge .rfl k)
  intro u h b
  change Ev (PairTest (ball m) u) at h
  have t := h.mono (·.toTest)
  have k := t.mono (test_gauge .rfl)
  apply (size k).1.trans
  apply Pool.ltwo
  pool_with [y_pool h]
  intro x s c
  rcases caseEv (x ∈ ball m) with hx|hx
  · vgrow [hp, b, c, local_bound hm hx, gauge_bound hm hx t]
  · vgrow [(k.and hx).mono fun d => d.1.eq_zero d.2]

theorem detect_bound {m : Hy ℝ} (hp : Ev (0 < m)) (hm : m ≲ 1) :
    ‖detect m‖ ≲ m⁻¹ := (detect_ok hp hm).2

theorem detect_rule {m : ℝ} (hp : 0 < m) {u : FieldPair} (h : PairTest (ball m) u) :
    detect m ((yCore m).ι u) = (core m).ι (gauge m u) :=
  (ev_const.mp (detect_ok (ev_const.mpr hp) (Bound.const m)).1) h

theorem aux_factor [Ellipse] {m : ℝ} (hp : 0 < m) (x : Y m) :
    aux m x = unpack m (detect m x) := by
  revert x
  refine (yValid m).induct (p := fun x => aux m x = unpack m (detect m x)) ?_ ?_
  · exact isClosed_eq (aux m).continuous ((unpack m).continuous.comp (detect m).continuous)
  intro u h
  change PairTest (ball m) u at h
  apply ext_L
  intro φ k
  rw [unpack_pair, detect_rule hp h, transfer_pair k (test_gauge .rfl h.toTest),
    aux, ContinuousLinearMap.comp_apply, adj, ContinuousLinearMap.adjoint_inner_right,
    lift, ContinuousLinearMap.comp_apply, (L_inverse m).1.inverse_apply_self, B_rule k,
    real_inner_comm, symp_rule hp h (test_bRaw .rfl k), omega_bRaw h.toTest k]
  exact integral_congr_ae (.of_forall fun _ => dotSmear.symm ..)

/-- Better bound for compactly supported outputs (adjoint version). -/
theorem detect_local {m : Hy ℝ} (hp : Ev (0 < m)) (hm : m ≲ 1)
    {f : Hy Smearing} (h : Ev (Test (ball m) f)) (k : Ev (Test {x | rad x < 3} f)) :
    ‖adj (detect m) ((core m).ι f)‖ ≲ ‖(core m).ι f‖ := by
  obtain ⟨u, t, b, e⟩ := lens_norm (.of_forall (yValid m).toLens)
    (adj (detect m) ((core m).ι f))
  change Ev (PairTest (ball m) u) at t
  have j : Ev (⟪adj (detect m) ((core m).ι f), (yCore m).ι u⟫_ℝ =
      (core m).dot f (gauge m u)) := by
    filter_upwards [hp, t, h] with i hi hu hf
    rw [adj, ContinuousLinearMap.adjoint_inner_left, detect_rule hi hu]
    exact (valid m).inner hf (test_gauge .rfl hu.toTest)
  apply e.trans
  apply (Bound.of_ev_eq j).trans
  apply Pool.integral
  pool_with [y_pool t, size_pool h]
  intro x s c l
  apply (dotSmear.bound _ _).trans
  rcases caseEv (x ∈ ball m) with hx|hx
  · rcases caseEv (rad x < 3) with hi|hi
    · vgrow [b, c, l, gauge_bound hm hx (t.mono (·.toTest)), hi, rad_bound x]
    · vgrow [(k.and hi).mono fun d => d.1.eq_zero d.2]
  · vgrow [(h.and hx).mono fun d => d.1.eq_zero d.2]

/-! ### Strong exterior space -/

def wall (m : ℝ) : Core Smearing where
  ok := Test (exterior m)
  dot ξ η := ⟪hat m ξ, hat m η⟫_ℝ

abbrev W (m : ℝ) := (wall m).Space

def push (m : ℝ) : W m →L[ℝ] Z m :=
  (wall m).map (hat m)

theorem valid_wall (m : ℝ) : (wall m).Valid := by
  apply Core.valid _ Test.domain (fun _ _ _ _ => real_inner_comm ..)
    (fun _ _ => real_inner_self_nonneg)
  intro z _ c x y hx hy
  unfold wall
  dsimp only
  rw [line_hat m c (Test.full hx) (Test.full hy), inner_add_left, real_inner_smul_left, smul_eq_mul]

section

variable {m : ℝ} {ξ : Smearing}

theorem wall_norm (h : Test (exterior m) ξ) : ‖(wall m).ι ξ‖ = ‖hat m ξ‖ := by
  rw [(valid_wall m).norm h, Core.mag]
  change Real.sqrt ⟪hat m ξ, hat m ξ⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem push_rule (h : Test (exterior m) ξ) :
    push m ((wall m).ι ξ) = hat m ξ :=
  (valid_wall m).map_rule (fun c _ _ k j => line_hat m c (Test.full k) (Test.full j))
    (K := 1) (fun _ k => by rw [wall_norm k, one_mul]) h

theorem push_norm (w : W m) : ‖push m w‖ = ‖w‖ :=
  (valid_wall m).induct (isClosed_eq (push m).continuous.norm continuous_norm)
    (fun _ h => by rw [push_rule h, wall_norm h]) w

theorem push_injective (m : ℝ) : Function.Injective (push m) :=
  (injective_iff_map_eq_zero _).mpr fun w h =>
    norm_eq_zero.mp (by rw [← push_norm, h, norm_zero])

theorem norm_push (m : ℝ) : ‖push m‖ ≤ 1 :=
  (push m).opNorm_le_bound zero_le_one (fun _ => by rw [push_norm, one_mul])

theorem readout_push [Ellipse] (w : W m) : readout m (unpack m (push m w)) = 0 := by
  refine (valid_wall m).induct (p := fun w => readout m (unpack m (push m w)) = 0) ?_ ?_ w
  · exact isClosed_eq ((readout m).continuous.comp ((unpack m).continuous.comp (push m).continuous))
      continuous_const
  intro ξ h
  rw [push_rule h, unpack_hat (Test.full h), readout_rule (Test.full h), moments_zero h]

end

theorem push_bound (m : Hy ℝ) : ‖push m‖ ≲ 1 :=
  Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_push m))

theorem wall_size [Ellipse] {m : Hy ℝ} (hm : m ≲ 1)
    {ξ : Hy Smearing} (h : Ev (Test (exterior m) ξ)) :
    ‖(wall m).ι ξ‖ ≐ cost m ξ :=
  (SameOrder.of_ev_eq (h.mono wall_norm)).trans (hat_size hm (h.mono Test.full))

end High

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab
