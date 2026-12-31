module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Source.Shelter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Source

open scoped Names

open_stabilization_methods

/-!
# A pulse through the shelter

For Hm3 (cf. V.M6), a steering field with flat residual is made
exact inside the shelter at vanishing cost. This kills every
ordinary smooth component of the obstruction.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow

section
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual
open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff

open Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Cal.Env} {N : Theater e}

set_option genSizeOf false
set_option genInjectivity false

/-! ## Reading receipts -/

variable {θ : Turf}

open Receipt

section
variable [Cusp.Engine]
section
variable {τ : Take θ} {u : Tone} {q : Chords θ} {T : Set ℝ}

private lemma ready (g : τ.Basic) (hu : u.Class (Cusp.buffer θ) T) (q : Chords θ) :
    Ready τ.tip (request u q) T :=
  let h := g.reg.mono (subset_univ T)
  ⟨h.toFine, h.base, .zero, hu⟩

public lemma Plays.ready (h : Plays τ T u q) (g : τ.Basic) :
    Ready τ.tip (request u q) T :=
  Source.ready g h.cd q

public lemma Plays.cont (h : Plays τ T u q) : ContinuousOn q T :=
  fun t ht => (h.law t ht).continuousAt.continuousWithinAt

public lemma Plays.mono (h : Plays τ T u q) {V} (s : V ⊆ T) : Plays τ V u q :=
  ⟨h.cd.mono s, h.law.mono s⟩

variable {R : Reader θ}

private def path (τ : Take θ) (R : Reader θ) (t : ℝ) := R (pile τ.tip t)

private def drum (τ : Take θ) (R : Reader θ) (t : ℝ) :=
  (path τ R t).comp (ContinuousLinearMap.inr ℝ _ _)

private def noteAt (τ : Take θ) (R : Reader θ) (u : Tone) (t : ℝ) :=
  path τ R t (post τ.tip (request u 0) t, 0)

private lemma split (g : τ.Basic) (hr : Recipe R) (hu : u.Class (Cusp.buffer θ) T)
    (q : Chords θ) {t} (ht : t ∈ T) :
    τ.tip.dfield (request u q) t = drum τ R t (q t) + noteAt τ R u t := by
  rw [hr.eqn (ready g hu q) t ht, drum, ContinuousLinearMap.comp_apply, noteAt, ← map_add]
  exact congrArg (path τ R t) (Prod.ext (zero_add _).symm (add_zero _).symm)

public theorem chords [Register] (g : τ.Basic) {a b t₀ : ℝ} (hab : a ≤ b)
    (hu : u.Class (Cusp.buffer θ) (Icc a b)) (x : Cusp.Slots θ) :
    ∃ q, Plays τ (Icc a b) u q ∧ q t₀ = x := by
  obtain ⟨R, hr⟩ := Register.factory g.valid
  have slots : ContinuousOn τ.tip.q univ :=
    fun t ht => (g.slots t ht).continuousAt.continuousWithinAt
  have path_cd : ContinuousOn (path τ R) univ :=
    fun t ht => (hr.smooth _ (good_of_fine g.reg.toFine ht)).continuousAt.comp_continuousWithinAt
      (cont_pile g.reg.base slots t ht)
  have note : ContinuousOn (noteAt τ R u) (Icc a b) :=
    (path_cd.mono (subset_univ _)).clm_apply
      ((cont_post (ready g hu 0).var (slots.mono (subset_univ _))).prodMk continuousOn_const)
  obtain ⟨q, start, d⟩ := exists_linear_ode isPreconnected_univ
    (show ContinuousOn (drum τ R) univ from path_cd.clm_comp continuousOn_const)
    ((continuousOn_iff_continuous_domRestrict.mp note).comp
      (continuous_projIcc (h := hab))).continuousOn
    (mem_univ t₀) x
  refine ⟨q, ⟨hu, fun t ht => ?_⟩, start⟩
  rw [split g hr hu q ht]
  simpa only [hasDerivWithinAt_univ, Function.comp_apply, projIcc_of_mem hab ht]
    using! d t (mem_univ _)

end

private lemma pure (S : Shelter N) {R} (h : Recipe R) (x : Cusp.Slots e.θ) :
    ∃ q, q 0 = x ∧ ContDiff ℝ ∞ q ∧
      ∀ t, HasDerivAt q (drum S.base R t (q t)) t := by
  have c : ContDiff ℝ ∞ (drum S.base R) :=
    (contDiff_iff_contDiffAt.mpr (fun t =>
      (h.smooth _ (good_of_fine S.basic.reg.toFine (mem_univ t))).comp t
        (S.pile t).contDiffAt)).clm_comp contDiff_const
  obtain ⟨q, i, d⟩ := exists_homogeneous_ode isPreconnected_univ c.continuous.continuousOn
    (mem_univ 0) x
  have v t := hasDerivWithinAt_univ.mp (d t (mem_univ t))
  have dif : Differentiable ℝ q := fun t => (v t).differentiableAt
  refine ⟨q, i, contDiff_infty.mpr ?_, v⟩
  intro k
  induction k with
  | zero => simpa using dif.continuous
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext (fun t => (v t).deriv)]
    exact ⟨dif, by simp, (c.of_le (WithTop.coe_le_coe.mpr le_top)).clm_apply ih⟩

end

/-! ## Twisting a residual -/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {P : ℝ} {z : ℂ}

private def repeatOn (P : ℝ) (z : ℂ) (f : ℝ → E) : Cx (ℝ → E) := Cx.pack fun t =>
  z ^ ⌊t/P⌋ • Cx.single (f (t - ⌊t/P⌋ * P))

private lemma rep_twist (p : 0 < P) (nz : z ≠ 0) (f : ℝ → E) :
    (repeatOn P z f).Twist P z := by
  apply Cx.twist_iff.mpr
  intro t
  simp only [repeatOn, Cx.at_pack, add_div, div_self p.ne', Int.floor_add_one,
    Int.cast_add, Int.cast_one, add_mul, one_mul, add_sub_add_right_eq_sub, zpow_add₀ nz,
    zpow_one]
  rw [mul_comm, mul_smul]

private def Collar {F : Type} [Zero F] (P : ℝ) (f : ℝ → F) : Prop :=
  f =ᶠ[𝓝 0] 0 ∧ f =ᶠ[𝓝 P] 0

private lemma rep_eq (p : 0 < P) (z) {f : ℝ → E} (c : Collar P f) (w)
    {t} (ht : t ∈ Icc 0 P) :
    repeatOn P z f w t = w.re • f t := by
  rcases ht.2.eq_or_lt with rfl|l
  · simp [repeatOn, div_self p.ne', c.1.self_of_nhds, c.2.self_of_nhds]
  · simp [repeatOn, Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg ht.1 p.le, (div_lt_one p).mpr l⟩]

private lemma rep_germ (p : 0 < P) (nz : z ≠ 0) {f : ℝ → E} (c : Collar P f)
    (w) {t} (ht : t ∈ Ico 0 P) :
    repeatOn P z f w =ᶠ[𝓝 t] fun s => w.re • f s := by
  rcases ht.1.eq_or_lt with rfl|l
  · have near : Tendsto (· + P) (𝓝 0) (𝓝 P) := by
      simpa using! (continuous_id.add (continuous_const (y := P))).tendsto 0
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr p) p, c.1, near.eventually c.2] with s hs a b
    rcases le_total 0 s with h|h
    · exact rep_eq p _ c _ ⟨h, hs.2.le⟩
    · have e := rep_twist p nz f (w/z) s
      rw [rep_eq p _ c _ ⟨by linarith [hs.1], by linarith⟩, b, div_mul_cancel₀ _ nz] at e
      rw [← e, a]; simp
  filter_upwards [Ioo_mem_nhds l ht.2] with s hs using rep_eq p _ c _ (Ioo_subset_Icc_self hs)

private lemma rep_translate (p : 0 < P) (nz : z ≠ 0) {f : ℝ → E} (c : Collar P f) (w) (t) :
    ∃ r a : ℝ, repeatOn P z f w =ᶠ[𝓝 t] fun s => a • f (s - r) := by
  obtain ⟨i, hi⟩ := (existsUnique_sub_zsmul_mem_Ico p t 0).exists
  rw [zero_add] at hi
  refine ⟨i • P, (w * z^i).re, ?_⟩
  filter_upwards [(continuous_id.sub continuous_const).continuousAt.eventually
    (rep_germ p nz c (w * z^i) hi)] with s hs
  exact (by simpa using (rep_twist p nz f).zsmul i w (s - i • P) :
    repeatOn P z f w s = repeatOn P z f (w * z^i) (s - i • P)).trans hs

end

private lemma rep_cd {P} (p : 0 < P) {z : ℂ} (nz : z ≠ 0) {f : Tone}
    (hf : ContDiff ℝ ∞ f.uncurry) (c : Collar P f) (w) :
    ContDiff ℝ ∞ (Ground.uncurry (repeatOn P z f w)) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨r, a, h⟩ := rep_translate p nz c w (x 0)
  let y (x : V 4) := tx (x 0 - r) (sp x)
  have cd : ContDiff ℝ ∞ y := ((contDiff_apply ℝ ℝ 0).sub contDiff_const).tx contDiff_sp
  refine ((contDiff_const (c := a)).smul (hf.comp cd)).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_apply 0).continuousAt.eventually h] with x hx
  change _ = a • f.uncurry (tx _ _)
  rw [f.uncurry_tx]
  exact congrFun hx _

/-! ## Ordinary waves and pulses -/

public structure Gloss (u : Tone) : Prop where
  smooth : ContDiff ℝ ∞ u.uncurry
  per : u.Per univ

public lemma Gloss.cd {u : Tone} (h : Gloss u) (T) (k) : u.Class k T :=
  fun _ _ _ => h.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

public lemma Gloss.two {u : Tone} (h : Gloss u) (x : V 4) :
    ContDiffAt ℝ 2 u.uncurry x :=
  h.smooth.contDiffAt.of_le (by decide)

private lemma Gloss.zero : Gloss 0 := ⟨contDiff_const, fun _ _ _ _ => rfl⟩

private lemma Gloss.sub {u v} (hu : Gloss u) (hv : Gloss v) : Gloss (u - v) :=
  ⟨hu.smooth.sub hv.smooth, fun t ht => (hu.per t ht).sub (hv.per t ht)⟩

private lemma pair_germ {u v : Tone} {t} (h : u =ᶠ[𝓝 t] v) : u.pair t = v.pair t :=
  Prod.ext h.self_of_nhds (funext fun q =>
    EventuallyEq.deriv_eq (h.mono fun _ e => congrFun e q))

private abbrev op (m : Foil.Sheet SymIx) (u : Tone) : Tone :=
  Ground.curry (wc m u.uncurry)

private lemma op_germ (m) {u v : Tone} {t} (h : u =ᶠ[𝓝 t] v) :
    op m u =ᶠ[𝓝 t] op m v := by
  filter_upwards [h.eventually_nhds] with t ht
  refine funext fun q => wc_congr rfl ?_
  filter_upwards [(continuous_apply 0).continuousAt.eventually ht] with x e using congrFun e _

/-- Every regular level of the initial wave is available. -/
@[expose] public def All (w : Pair) : Prop := ∀ k : ℕ, (pairG k).mem w

variable [Cusp.Engine]
open Play

/-- A smooth test path and flat correction. -/
private structure Strike (S : Shelter N) (u : Tone) (q : Chords e.θ) (g : Tone) : Prop where
  gloss : Gloss u
  smooth : ContDiff ℝ ∞ g.uncurry
  flat : Ray.Flat S.base.tip g.uncurry
  offset : ∀ t ∈ N.interval, g t = -(op S.shadow u t)
  law : S.base.tip.DLaw (request u q) N.interval

private def Error (τ : Take θ) (u : Tone) (q r : Chords θ) (t : ℝ) :=
  HasDerivAt q (τ.tip.dfield (request u q) t + r t) t

private structure Seed (S : Shelter N) (x : State e.θ) (u : Tone)
    (q r : Chords e.θ) : Prop where
  gloss : Gloss u
  collar : Collar N.P (op S.shadow u)
  error (t) : t ∈ N.interval → Error S.base u q r t
  trim : Collar N.P r
  smooth : ContDiff ℝ ∞ r
  initial : stamp u q 0 = 0
  target : stamp u q N.P = x

omit [Cusp.Engine] in
private lemma cutoff {P : ℝ} (p : 0 < P) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ c =ᶠ[𝓝 0] 1 ∧ c =ᶠ[𝓝 P] 0 := by
  let f (t : ℝ) := 2 - 3 * (t / P)
  have h : ContDiff ℝ ∞ f := by unfold f; fun_prop
  refine ⟨_, Real.smoothTransition.contDiff.comp h, ?_, ?_⟩
  · filter_upwards [(h.continuous.tendsto 0).eventually
      (le_mem_nhds (show 1 < f 0 from by norm_num [f]))]
      with t ht using Real.smoothTransition.one_of_one_le ht
  · filter_upwards [(h.continuous.tendsto P).eventually
      (ge_mem_nhds (show f P < 0 from by norm_num [f, p.ne']))]
      with t ht using Real.smoothTransition.zero_of_nonpos ht

private lemma end_wave [TorAPI] (S : Shelter N) {w} (hw : All w) :
    ∃ u, Gloss u ∧ Collar N.P (op S.shadow u) ∧
      u.pair 0 = 0 ∧ u.pair N.P = w := by
  have p := S.metal.p
  let m := Ground.curry S.shadow
  have nice (k) (T) : NiceLC k T m :=
    ⟨fun t _ x => by
      rw [show m.uncurry = _ from Ground.uncurry_curry _]
      exact S.metal.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
      fun t _ => S.metal.bi.space t (mem_univ _), fun _ _ _ => S.metal.good _⟩
  obtain ⟨v, sol, endpt, per, smooth⟩ := TorAPI.solve_top
    (fun k => nice k _) (lt_trans p (lt_add_one _))
    (sub_one_lt _) (lt_add_one _) ⟨p.le, (lt_add_one _).le⟩ hw
    (fun _ => .zero) (fun _ _ => TPer.zero)
  obtain ⟨c, h, a, b⟩ := cutoff p
  let u : Tone := fun t => (1 - c t) • v t
  have e : u =ᶠ[𝓝 0] 0 := by filter_upwards [a] with t e; simp [u, e]
  have f : u =ᶠ[𝓝 N.P] v := by filter_upwards [b] with t e; simp [u, e]
  refine ⟨u, ⟨(contDiff_const.sub (h.comp (contDiff_apply ℝ ℝ 0))).smul smooth,
    fun _ ht => (per _ ht).const_smul _⟩, ⟨(op_germ _ e).trans ?_, (op_germ _ f).trans ?_⟩,
      (pair_germ e).trans (Ground.pair_zero _), (pair_germ f).trans endpt⟩
  · exact .of_forall (fun _ => funext fun _ => wc_zero _)
  · filter_upwards [Icc_mem_nhds p (lt_add_one _)] with t ht
    ext x : 1
    rw [op, Ground.curry, wc, ← Ground.uncurry_j2, v.j2.uncurry_tx]
    exact sol.eqn t ht x

private lemma seed [Register] [TorAPI] (S : Shelter N) {x : State e.θ}
    (hx : All x.pair) : ∃ u q r, Seed S x u q r := by
  have p := S.metal.p
  obtain ⟨u, gl, w, a, b⟩ := end_wave S hx
  obtain ⟨q, plays, v⟩ := chords (t₀ := N.P) S.basic p.le (gl.cd _ _) x.slots
  obtain ⟨R, h⟩ := Register.factory S.basic.valid
  obtain ⟨m, i, cd, d⟩ := pure S h (-q 0)
  obtain ⟨c, s, j, k⟩ := cutoff p
  refine ⟨u, fun t => q t + c t • m t, fun t => deriv c t • m t,
    gl, w, ?_, ⟨?_, ?_⟩, ((contDiff_infty_iff_deriv.mp s).2).smul cd,
    Prod.ext a ?_, Prod.ext b ?_⟩
  · intro t ht
    have v₀ : HasDerivAt q _ t := plays.law t ht
    unfold Error
    rw [split S.basic h plays.cd _ ht] at v₀ ⊢
    rw [map_add, map_smul]
    convert! v₀.add (((s.differentiable (by decide)) t).hasDerivAt.smul (d t)) using 1
    abel
  · filter_upwards [j.deriv] with t h; simp [h]
  · filter_upwards [k.deriv] with t h; simp [h]
  · simp [stamp, j.self_of_nhds, i]
    rfl
  · simpa [stamp, k.self_of_nhds] using! v

/-! ## Removing the pulse -/

private lemma error_zero (τ : Take θ) (t) : Error τ 0 0 0 t := by
  unfold Error
  rw [show request (θ := θ) 0 0 = 0 from rfl, LinearMap.map_zero, Pi.zero_apply, zero_add]
  exact hasDerivAt_const _ _

private lemma strike (S : Shelter N)
    {u v : Tone} {q r a b : Chords e.θ} (f : Tone) (cf : ContDiff ℝ ∞ f.uncurry)
    (hu : Gloss u) (hv : Gloss v)
    (e₁ : ∀ t ∈ N.interval, Error S.base u q a t)
    (e₂ : ∀ t, Error S.base v r b t)
    (er : EqOn b a N.interval) (ef : EqOn f (op S.shadow u) N.interval)
    (flat : Ray.Flat S.base.tip (wc S.shadow v.uncurry - f.uncurry)) :
    Strike S (u - v) (q - r) (op S.shadow v - f) := by
  have eq : (op S.shadow v - f).uncurry = wc S.shadow v.uncurry - f.uncurry :=
    congrArg (· - f.uncurry) (Ground.uncurry_curry _)
  refine ⟨hu.sub hv, ?_, ?_, ?_, ?_⟩
  · rw [eq]
    exact (contDiff_iff_contDiffAt.mpr fun _ =>
      wc_cd S.metal.smooth.contDiffAt hv.smooth.contDiffAt (by decide)).sub cf
  · rwa [eq]
  · intro t ht
    change op S.shadow v t - f t = _
    rw [ef ht]
    funext x
    simp only [op, Ground.curry, Pi.sub_apply, Pi.neg_apply]
    rw [show (u-v).uncurry = u.uncurry-v.uncurry from rfl, wc_sub _ (hu.two _) (hv.two _)]
    abel
  · intro t ht
    have sub : request (u-v) (q-r) = request u q - request v r :=
      Prod.ext (sub_zero _).symm (Prod.ext (sub_zero _).symm rfl)
    rw [sub, LinearMap.map_sub, Pi.sub_apply]
    have d₁ := e₁ t ht
    have d₂ := e₂ t
    unfold Error at d₁ d₂
    rw [er ht] at d₂
    simpa only [add_sub_add_right_eq_sub] using! d₁.sub d₂

section
omit [Cusp.Engine]

private lemma stamp_sub {u v} (hu : Gloss u) (hv : Gloss v) (q r : Chords θ) (t) :
    stamp (u-v) (q-r) t = stamp u q t - stamp v r t := by
  refine Prod.ext ?_ rfl
  change (u-v).pair t = u.pair t - v.pair t
  rw [eq_sub_iff_add_eq, ← Ground.Class.pair_add
    ((hu.sub hv).cd univ 1) (hv.cd univ 1) (mem_univ t), sub_add_cancel]

private lemma stamp_zero (t) : stamp (θ := θ) 0 0 t = 0 :=
  Prod.ext (Ground.pair_zero _) rfl

private def file (u : Cx Tone) (h : ∀ w, Gloss (u w)) (q : Cx (Chords θ))
    (t : ℝ) : ℂ →ₗ[ℝ] State θ where
  toFun w := stamp (u w) (q w) t
  map_add' w z := by
    rw [map_add, map_add]
    exact Prod.ext (((h w).cd _ _).pair_add ((h z).cd _ _) (mem_univ t)) rfl
  map_smul' a w := by
    rw [map_smul, map_smul]
    exact Prod.ext (((h w).cd _ _).pair_smul a (mem_univ t)) rfl

private lemma stamp_twist {u : Cx Tone} {q : Cx (Chords θ)} {P : ℝ} {z : ℂ}
    (hu : u.Twist P z) (hq : q.Twist P z) (w) :
    stamp (u w) (q w) P = stamp (u (w*z)) (q (w*z)) 0 := by
  refine Prod.ext (Prod.ext ?_ (funext ?_)) ?_
  · simpa using! hu w 0
  · intro x
    simpa only [hu _, zero_add] using!
      (deriv_comp_add_const (fun t => u w t x) P 0).symm
  · simpa using! hq w 0

open Complex (I)

/-- Cancel the two components, exploiting the sign of the twist. -/
private lemma combine (z : ℂ) (Y : Hy (ℂ →ₗ[ℝ] ℂ)) (X : Hy ℂ)
    (h : Parity .base (X - Y (1 * z)) (z * (0 - Y 1)))
    (k : Parity .base (0 - Y (I*z)) (z * (0 - Y I))) :
    Parity .base X 0 := by
  have split : Ev (Y z - I * Y (I*z) = z * (Y 1 - I * Y I)) := by
    apply Ev.of_forall
    intro
    rw [show I*z = (-z.im) • (1 : ℂ) + z.re • I by apply Complex.ext <;> simp]
    rw [show Y z = Y (z.re • (1 : ℂ) + z.im • I) by congr 1; simp]
    simp only [map_add, map_smul]
    simp only [Complex.real_smul, Complex.ofReal_neg]
    linear_combination (Y 1 - I * Y I) * Complex.re_add_im z +
      (z.im * Y I) * Complex.I_sq
  have eq : Ev ((X - Y (1*z) - z * (0 - Y 1)) -
      I * (0 - Y (I*z) - z * (0 - Y I)) = X - 0) := by
    filter_upwards [split] with i e
    rw [one_mul]
    linear_combination -e
  unfold Parity at *
  vgrow [h, k, eq]

end

open Complex (I)

variable [Tracks]

private def Resonance (S : Shelter N) (L : Ledger N) (z : ℂ) :=
  ∀ {u q g}, Strike S u q g →
    Parity .base (L.pay 0 (stamp u q N.P)) (z * L.pay 0 (stamp u q 0))

private lemma low_of_seed {S : Shelter N} {L : Ledger N} {z : ℂ}
    (hits : Resonance S L z) (heavy : Ray.Heavy S.base z) (nz : z ≠ 0)
    {x u q r} (w : Seed S x u q r) :
    Parity .base (L.pay 0 x) 0 := by
  have p := S.metal.p
  have cd : ContDiff ℝ ∞ (op S.shadow u).uncurry := by
    rw [op, Ground.uncurry_curry]
    exact contDiff_iff_contDiffAt.mpr fun _ =>
      wc_cd S.metal.smooth.contDiffAt w.gloss.smooth.contDiffAt (by decide)
  let f : Cx Tone := repeatOn N.P z (op S.shadow u)
  let g := repeatOn N.P z r
  have cf a : ContDiff ℝ ∞ (f a).uncurry := rep_cd p nz cd w.collar a
  have cg a : ContDiff ℝ ∞ (g a) := by
    refine contDiff_iff_contDiffAt.mpr fun t => ?_
    obtain ⟨d, c, h⟩ := rep_translate p nz w.trim a t
    exact ContDiffAt.congr_of_eventuallyEq
      ((contDiffAt_const (c := c)).smul (w.smooth.contDiffAt.comp t
        (contDiffAt_id.sub (contDiffAt_const (c := d))))) h
  obtain ⟨v, b, soft, tv, _, tb, error, flat⟩ :=
    S.steers heavy cf (S.period.symm ▸ rep_twist p nz _)
      cg (S.period.symm ▸ rep_twist p nz _)
  rw [S.period] at tv tb
  have fl := flat _ (fun _ => S.metal.smooth.contDiffAt) S.wrap
  have gloss a : Gloss (v a) := ⟨(soft a).smooth, (soft a).per⟩
  refine combine z ((L.pay 0).comp (file v gloss b 0)) _ ?_ ?_
  · have s := strike S _ (cf 1) w.gloss (gloss 1) w.error
      (show ∀ t, Error S.base (v 1) (b 1) (g 1) t from error 1)
      (fun t ht => (rep_eq p z w.trim 1 ht).trans (one_smul ℝ _))
      (fun t ht => (rep_eq p z w.collar 1 ht).trans (one_smul ℝ _))
      (fl 1)
    simpa only [stamp_sub w.gloss (gloss 1), w.initial, w.target,
      stamp_twist tv tb, map_sub, map_zero] using! hits s
  · have ef : EqOn (f I) (op S.shadow 0) N.interval := by
      intro t ht
      rw [show f I t = 0 from (rep_eq p z w.collar I ht).trans (zero_smul ℝ _)]
      symm
      exact funext fun _ => wc_zero _
    have s := strike S _ (cf I) Gloss.zero (gloss I) (fun t _ => error_zero _ t)
      (show ∀ t, Error S.base (v I) (b I) (g I) t from error I)
      (fun t ht => (rep_eq p z w.trim I ht).trans (zero_smul ℝ _))
      ef (fl I)
    simpa only [stamp_sub Gloss.zero (gloss I), stamp_zero,
      stamp_twist tv tb, map_sub, map_zero] using! hits s

/-! ## Torus estimates in the shelter -/
open Branching.Ground SmoothBranching.Ground

private structure Pitch (T : Set ℝ) (k : ℕ) (a : Hy ℝ) (u : Hy Tone) : Prop where
  cd : Ev (u.Class k T)
  per : Ev (u.Per T)
  cost : u ≲g[Iso k T] a

section
omit [Cusp.Engine] [Tracks]

variable {T : Set ℝ} {k : ℕ} {a : Hy ℝ} {u : Hy Tone}

private lemma Pitch.down (h : Pitch T k a u) {l} (hl : l ≤ k) :
    Pitch T l a u :=
  ⟨h.cd.mono (·.of_le hl), h.per, h.cost.map (.of_forall (fun _ e => Iso_of_le e hl))⟩

private lemma Pitch.jet (h : Pitch T k a u) (ht : Span T)
    {x : Hy (V 4)} (hx : Ev (x 0 ∈ T)) :
    JetAt .base k a u.uncurry x :=
  h.cost.iso_jet_class (.of_forall ht) h.cd hx

private lemma Pitch.slice [RegAPI] (h : Pitch T k a u) (ht : Span T)
    {j} (hj : j+1+1 ≤ k) {t : Hy ℝ} (he : Ev (t ∈ T)) :
    u.pair t ≲g[pairG ((j+1:ℕ):ℝ)] a := by
  obtain ⟨C, _, bound⟩ := Iso_tri (E := Ten ℝ) (j+1)
  obtain ⟨r, g, b⟩ := (h.down hj).cost
  refine ⟨C*r, ?_, by ugrow [b]⟩
  filter_upwards [h.per, h.cd, he, g] with i p c e f
  have w := bound f p
  exact ⟨(WS_zero_iff.mp (Tri_ws_zero w)).2 _ e,
    (WS_zero_iff.mp (Tri_ws_zero (Tri_dt w (c.of_le (by omega)) ht))).2 _ e⟩

private lemma Pitch.add {v : Hy Tone} (hu : Pitch T k a u) (hv : Pitch T k a v) :
    Pitch T k a (u+v) :=
  ⟨filter_all _ => (¡hu.cd).add ¡hv.cd,
    filter_all _ => fun t ht => ((¡hu.per) t ht).add ((¡hv.per) t ht),
    Iso_valid.evValid.add hu.cost hv.cost⟩

private lemma Pitch.zero : Pitch T k a 0 :=
  ⟨.of_forall .zero, .of_forall (fun _ _ => TPer.zero), Iso_valid.evValid.zero⟩

end

section
omit [Tracks]
variable (S : Shelter N)

include S in
private lemma span : Span N.interval := Span.Icc S.metal.p
include S in
private lemma bottom : 0 ∈ N.interval := ⟨le_rfl, S.metal.p.le⟩
include S in
private lemma top : N.P ∈ N.interval := ⟨S.metal.p.le, le_rfl⟩

public abbrev Shelter.torus : Hy (Ground (LC SymIx ℝ)) := Ground.curry S.model

public lemma Shelter.nice (k) : Ev (NiceLC k N.interval S.torus) := by
  filter_upwards [S.metal.cd k, S.metal.batch, S.metal.safe.good] with i c h g
  exact ⟨fun _ _ _ => by rw [torus, uncurry_curry]; exact c.contDiffAt,
    fun _ _ => h.space _ (mem_univ _), fun _ _ _ => g _⟩

private lemma quality (k : ℕ) :
    ∃ M ≥ N.P - 0, Ev (Iso k N.interval S.torus M ∧ ∀ t, (lcWave S.torus t).Hyp M) := by
  have b : S.torus ≲g[Iso k N.interval] 1 := by
    refine GBound.iso_of_jet (.of_forall (span S)) fun x _ => ?_
    simp only [Shelter.torus, uncurry_curry]
    exact ((S.metal.tends k).face S.metal.p S.metal.bi S.metal.batch x).jet
  obtain ⟨r, f, g⟩ := b
  obtain ⟨C, c⟩ := bound_one_iff.mp (by ugrow [g] : r ≲ 1)
  obtain ⟨D, d⟩ := S.metal.safe.hyp
  refine ⟨max _ (max C D), le_max_left _ _, ?_⟩
  filter_upwards [f, c, d] with i b c d
  exact ⟨Iso_valid.mono b (le_max_of_le_right (le_max_of_le_left ((le_abs_self _).trans c))),
    fun t => (d t).mono (le_max_of_le_right (le_max_right ..))⟩

private lemma solve [TorAPI] {k : ℕ} (hk : 51000 ≤ k) {a : Hy ℝ} {x : Hy Pair}
    (hx : x ≲g[pairG k] a)
    {f : Hy Tone} (hf : Pitch N.interval k a f) :
    ∃ u : Hy Tone, Pitch N.interval (k-200) a u ∧
      Ev (TorSol N.interval S.torus f u) ∧ Ev (u.pair 0 = x) := by
  obtain ⟨M, len, B⟩ := quality S k
  obtain ⟨C, _, h⟩ := TorAPI.iso_bound SymIx ℝ hk M
  obtain ⟨r, c, b⟩ := hx
  obtain ⟨d, g, p⟩ := hf.cost
  have : Ev (∃ u : Tone, TorSol N.interval S.torus f u ∧ u.pair 0 = x ∧
      u.Class (k-200) N.interval ∧ Iso (k-200) N.interval u (C * (r + d))) := by
    filter_upwards [S.nice k, B, c, hf.cd, hf.per, g] with i n q e a s g
    obtain ⟨u, sol, eq, _, cd⟩ := n.solve S.metal.p hk (bottom S) ⟨_, e⟩ a s
    exact ⟨u, sol, eq, cd, h S.metal.p len (n.smooth.of_le (by omega)) n.per q.1
      (fun t _ => q.2 t) sol (bottom S)
      (eq.symm ▸ Phase.gauge_valid.mono e (le_add_of_nonneg_right (Iso_valid.nonneg g)))
      (Iso_valid.mono g (le_add_of_nonneg_left (Phase.gauge_valid.nonneg e)))⟩
  obtain ⟨u, h⟩ := ev_exists.mp this
  exact ⟨u, ⟨h.mono (·.2.2.1), h.mono (·.1.per), ⟨_, h.mono (·.2.2.2), by ugrow [b, p]⟩⟩,
    h.mono (·.1), h.mono (·.2.1)⟩

end

/-! ## Cost of the accompaniment -/

private abbrev strings (e : Cal.Env) := e.θ.S + 2500

variable (g : N.Stage)
include g

private lemma high : 51000 ≤ e.θ.S := by upar at g.valid.tower

private lemma buffer : Cusp.buffer e.θ ≤ strings e := by
  unfold Cusp.buffer Cusp.N strings
  upar at g.valid.tower

private lemma deep : depth e.θ ≤ strings e := by
  apply le_trans _ (buffer g)
  unfold depth Cusp.buffer
  omega

variable (S : Shelter N)

private lemma pitchPost {u : Hy Tone} {a : Hy ℝ} (h : Pitch N.interval (strings e) a u)
    (q : Hy (Chords e.θ)) (i : Hy (Cusp.Input e.θ)) {t : Hy ℝ}
    (ht : Ev (t ∈ N.interval)) :
    ‖post i (request u q) t‖ ≲[Budget.base] a := by
  apply bound_post
  · change ‖(0 : Frame.Rates)‖ ≲[Budget.base] a
    vgrow []
  · intro k
    change ‖(pds k.val.toList 0 (i.tip t) : PDE.Ein.Settings)‖ ≲[Budget.base] a
    simp only [pds_zero]
    vgrow []
  · intro k
    change ‖pds k.val.toList u.uncurry (i.tip t)‖ ≲[Budget.base] a
    exact JetAt.val (k := 0) (JetAt.pds k.val.toList ((h.jet (.Icc g.pos)
      (x := i.tip t) ht).of_le (.of_forall (by simpa using (key_length k).trans (deep g)))))

include S in
private lemma accompany [Register] [RegAPI] {u : Hy Tone} (h : Pitch N.interval (strings e) 1 u)
    {x : Hy (Cusp.Slots e.θ)} (hx : ‖x‖ ≲[Budget.base] 1) :
    ∃ q : Hy (Chords e.θ), Ev (Plays N.τ N.interval u q) ∧ Ev (q 0 = x) ∧
      ∀ t : Hy ℝ, Ev (t ∈ N.interval) → stamp u q t ≲g[purse e 2400] 1 := by
  obtain ⟨q, p⟩ := ev_exists.mp (filter_all _ => chords (t₀ := 0)
    ¡g.basic g.pos.le ((¡h.cd).of_le (buffer g)) x)
  refine ⟨q, p.mono (·.1), p.mono (·.2), fun t ht => raw_intro
    (h.slice (span S) (j := e.θ.S+2399) (by unfold strings; omega) ht) ?_⟩
  have sub : Ev (uIcc 0 t ⊆ N.interval) :=
    ht.mono (fun h => uIcc_subset_Icc (bottom S) h)
  have m : Ev (Plays N.τ (uIcc 0 t) u q) :=
    filter_all _ => (¡p).1.mono ¡sub
  have sn {s : Hy ℝ} (hs : Ev (s ∈ uIcc 0 t)) : Ev (s ∈ N.interval) :=
    filter_all _ => (¡sub) ¡hs
  exact Receipt.bound (v := request u q) (a := 0) (b := t) g.valid (by simpa using time_bound ht)
    (filter_all _ => (¡m).ready ¡g.basic)
    (m.mono Plays.law)
    (fun _ hs => (S.watch _ (time_bound (sn hs))).1)
    (fun _ hs => pitchPost g h q _ (sn hs))
    (by change ‖q 0‖ ≲[Budget.base] 1; vgrow [hx, p.mono (·.2)])

omit [Cusp.Engine] [Tracks] g in
private lemma wc_sol {u f} {m : Foil.Sheet SymIx}
    (h : TorSol N.interval (Ground.curry m) f u)
    {x} (hx : x 0 ∈ N.interval) :
    wc m u.uncurry x = f.uncurry x := by
  rw [wc, ← uncurry_j2]
  simpa only [Ground.curry, tx_sp] using! h.eqn _ hx (sp x)

/-- An echo over a full period. -/
public theorem Echo.sound [Register] [TorAPI] [RegAPI] {L} {d : Hy ℝ} (h : Echo S L d)
    {x : Hy (State e.θ)} (hx : x ≲g[purse e] 1) :
    ∃ y : Hy (State e.θ), y ≲g[purse e 2400] 1 ∧
      Parity .base (L.pay 0 y) (N.z * L.pay 0 x) ∧
      Ev (∃ u, TorSol N.interval S.torus 0 u ∧ u.pair 0 = x.pair ∧ u.pair N.P = y.pair) := by
  obtain ⟨u, pitch, s, w⟩ := solve S (by have := high g; omega) hx.raw_pair Pitch.zero
  obtain ⟨q, p, i, rich⟩ := accompany g S
    (pitch.down (l := strings e) (by unfold strings; omega)) hx.raw_slots
  refine ⟨stamp u q N.P, rich _ (.of_forall (top S)), (h u q p rich ?_).trans ?_,
    filter_all _ => ⟨u, ¡s, ¡w, rfl⟩⟩
  · exact s.mono fun h _ hx _ => wc_sol h hx
  · apply Parity.of_eq
    filter_upwards [w, i] with i w e
    rw [show stamp u q 0 = x from Prod.ext w e]

/-! ## Firing the test path -/

variable {u f : Tone} {q : Chords e.θ} {d : Hy ℝ}

omit [Tracks] g in
private lemma difference (h : Gloss u) :
    Foil.Fam ∞ 0 (wc S.shadow u.uncurry - wc S.model u.uncurry) := by
  let F (p : (Jet2 (Ten ℝ) × LC SymIx ℝ) × LC SymIx ℝ) :=
    p.1.2.resid p.1.1 - p.2.resid p.1.1
  have cd : ContDiff ℝ ∞ F :=
    let r := LC.residL SymIx ℝ
    ((r.contDiff.comp contDiff_fst.snd).clm_apply contDiff_fst.fst).sub
      ((r.contDiff.comp contDiff_snd).clm_apply contDiff_fst.fst)
  rw [show 0 = wc S.shadow u.uncurry - wc S.shadow u.uncurry from (sub_self _).symm]
  exact fun x =>
    (((j2_cd h.smooth.contDiffAt (by decide)).tendsCAt.prodMk
      (S.metal.smooth.contDiffAt.tendsCAt)).prodMk (S.metal.fam x)).andThen
      cd.contDiffAt.tendsCAt
omit [Tracks] g in
private lemma flame (w : Strike S u q f)
    (hd : Ev (0 < d)) (small : d ≺ 1) (k : ℕ) :
    ∃ a : Hy ℝ, ∃ v : Hy Tone, a ≺ 1 ∧ Pitch N.interval k a v ∧
      Ev (∀ x : V 4, x 0 ∈ N.interval → ‖x - N.src (x 0)‖ ≤ d →
        v.uncurry x = -wc S.model u.uncurry x) := by
  let D : Hy (V 4 → Ten ℝ) := wc S.shadow u.uncurry - wc S.model u.uncurry
  let r : ℝ := 1/20
  have R : Foil.Line.Radius r := ⟨by norm_num [r], le_rfl⟩
  have rd : Ev (Foil.Line.Radius d) :=
    hd.and (show Ev (d ≤ r) by ugrow [R.1, small])
  let v : Hy Tone := Ground.curry (S.line.wrap d f.uncurry + (S.line.wrap r D - S.line.wrap r 0))
  have le : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have tend : Foil.Fam k 0 v.uncurry := by
    simp only [v, uncurry_curry]
    have flat : S.line.Flat f.uncurry k :=
      fun t => ⟨w.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top), fun j _ => by
        rw [S.src, ← S.ray]
        apply w.flat⟩
    intro x
    have l := S.line.vanishes flat (near_zero_iff.mpr small) rd x
    have b := S.line.fixed le R (F := D)
      (fun y _ => (difference S w.gloss y).of_le le) x
    nth_rw 2 [show (0 : V 4 → Ten ℝ) = 0 + (S.line.wrap r 0 - S.line.wrap r 0) by simp]
    exact (l.prodMk (b.prodMk b.contDiffAt.tendsCAt)).andThen
      (contDiffAt_fst.add (contDiffAt_snd.fst.sub contDiffAt_snd.snd)).tendsCAt
  have per : Ev (v.Per univ) :=
    .of_forall (fun _ ht => TPer.add (S.line.spatial _ _ _ ht)
      (TPer.sub (S.line.spatial _ _ _ ht) (S.line.spatial _ _ _ ht)))
  have spPer : Ev (PDE.PerOn univ v.uncurry) := by
    filter_upwards [per] with i p t ht
    intro x n
    simp only [PDE.slice, uncurry_tx]
    exact p t ht x n
  have face {x : Hy (V 4)} (hx : Ev (x 0 ∈ N.interval)) :=
    tend.slab (fun _ _ _ _ => rfl) spPer isCompact_Icc hx
  have cd : Ev (v.Class k N.interval) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_forall.mpr fun x =>
      (face (x := tx t x) ht).jet.cd
  have cost : v ≺₀g[Iso k N.interval] 1 := by
    refine GBound.iso_of_jet_rel (.of_forall (span S)) fun x hx =>
      ⟨(face hx).jet.cd, .inr ?_⟩
    have : jnorm k v.uncurry x ≺ 1 := by simpa using (face hx).small
    ugrow [this]
  obtain ⟨a, c, t⟩ := cost
  refine ⟨a, v, by ugrow [t], ⟨cd, per.mono (fun h _ _ => h _ (mem_univ _)), .of_ball c⟩, ?_⟩
  filter_upwards [rd] with i rd x ht hx
  have sm : ‖S.line.off x‖ ≤ d := by
    rw [← S.src] at hx
    exact (norm_sp_le _).trans hx
  have sm' := sm.trans rd.2
  have eq : f.uncurry x = - wc S.shadow u.uncurry x := by
    simpa [op, Ground.curry] using! congrFun (w.offset _ ht) (sp x)
  simp only [v, uncurry_curry, Pi.add_apply, Pi.sub_apply, S.line.wrap_eq rd _ sm,
    S.line.wrap_eq R _ sm', eq, D, Pi.zero_apply]
  abel

/-! ## Following the slots -/

omit [Tracks] g in
include S in
private lemma Gloss.pitch (h : Gloss u) (k : ℕ) :
    Pitch N.interval k 1 u := by
  refine ⟨.of_forall (h.cd _ _), .of_forall (fun t _ => h.per t (mem_univ _)),
    GBound.iso_of_jet (.of_forall (span S)) fun x hx => ?_⟩
  have fam : Foil.Fam k u.uncurry u.uncurry := fun _ =>
    (h.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt
  have sp : PDE.PerOn univ u.uncurry := by
    intro t ht x n
    simp only [PDE.slice, uncurry_tx]
    exact h.per t ht x n
  exact (fam.slab sp (.of_forall sp) isCompact_Icc hx).jet

omit [Tracks] g in
private lemma post_near (h : Gloss u) {t : Hy ℝ} (ht : Ev (t ∈ N.interval)) :
    ‖post N.τ.tip (request u q) t - post S.base.tip (request u q) t‖ ≺ 1 := by
  obtain ⟨s, hs⟩ := limited_limit (x := t) (by ugrow [time_bound ht])
  let F (x : ℝ × Pile e.θ) : Post e.θ :=
    (0, 0, fun k => pds k.val.toList u.uncurry (x.2.2.frame.pt x.1))
  have eq (i : Cusp.Input e.θ) t : post i (request u q) t = F (t, pile i t) :=
    Prod.ext rfl (Prod.ext (funext fun _ => pds_zero) rfl)
  have c : Continuous F := by
    let L : Frame.Slot e.θ.a →ₗ[ℝ] V 3 := IsLinearMap.mk' _ (Frame.Slot.lin_X 0)
    have t : Continuous (fun x : ℝ × Pile e.θ => x.2.2.frame.pt x.1) :=
      continuous_fst.tx (L.continuous_of_finiteDimensional.comp continuous_snd.snd.fst)
    refine continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun k => ?_))
    exact (continuous_iff_continuousAt.mpr fun x =>
      (h.smooth.contDiffAt.pds (m := 0) _ (by rw [zero_add]; exact WithTop.coe_le_coe.mpr le_top)
        (x := x)).continuousAt).comp t
  simp only [eq]
  apply near_zero_iff.mp
  simpa using (((hs.prodMk ((S.pile s).near hs)).map_nhds c.continuousAt).sub
    ((hs.prodMk (hs.map_nhds (S.pile s).contDiffAt.continuousAt)).map_nhds c.continuousAt)).norm

private lemma post_add (h : Gloss u) {v} (hv : v.Class (strings e) N.interval)
    {t} (ht : t ∈ N.interval) (i : Cusp.Input e.θ) :
    post i (request (u+v) q) t = post i (request u q) t + post i (request v q) t := by
  refine Prod.ext (zero_add _).symm (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
  · exact (add_eq_left.mpr pds_zero).symm
  · exact pds_add (h.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      ((hv.of_le ((key_length k).trans (deep g))) t ht _)

private lemma slot_near [Register] (hu : Gloss u) (play : Plays S.base N.interval u q)
    {a : Hy ℝ} (tiny : a ≺ 1) {v : Hy Tone} (hv : Pitch N.interval (strings e) a v)
    {r : Hy (Chords e.θ)} (p : Ev (Plays N.τ N.interval (u+v) r)) (i : Ev (r 0 = q 0)) :
    ‖r N.P - q N.P‖ ≺ 1 := by
  refine Receipt.compare (a := 0) (b := N.P)
    (i := N.τ.tip) (j := S.base.tip) (v := request (u+v) r) (w := request u q)
    g.valid (.const _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp only [uIcc_of_le g.pos.le]
  · exact filter_all _ => (¡p).ready ¡g.basic
  · exact p.mono Plays.law
  · exact .of_forall (play.ready S.basic)
  · exact .of_forall play.law
  · exact fun _ ht => (S.watch _ (time_bound ht)).1
  · exact fun _ ht => S.nearly (time_bound ht)
  · intro t ht
    have eq : Ev (post N.τ.tip (request (u+v) r) t - post S.base.tip (request u q) t =
        post N.τ.tip (request u q) t - post S.base.tip (request u q) t +
        post N.τ.tip (request v q) t) := by
      filter_upwards [hv.cd, ht] with i c ht
      change post _ (request _ q) t - _ = _
      rw [post_add g hu c ht]
      abel
    vgrow [eq, tiny, pitchPost g hv q N.τ.tip ht, post_near S hu (q := q) ht]
  · intro t ht
    constructor
    · ugrow [pitchPost g (hu.pitch S _) q S.base.tip ht]
    · obtain ⟨C, c⟩ := isCompact_Icc.exists_bound_of_continuousOn play.cont
      change ‖q t‖ ≲ 1
      ugrow [ht.mono (fun h => c t h)]
  · change ‖r 0 - q 0‖ ≺ 1
    vgrow [i.mono (fun h => sub_eq_zero.mpr h)]

/-! ## Cancellation -/

variable [TorAPI] [RegAPI] [Register]

private lemma resonance (L : Ledger N) (echo : Echo S L d) (hd : Ev (0 < d))
    (small : d ≺ 1) {z : ℂ} (twist : Near (𝓝 z) N.z) :
    Resonance S L z := by
  intro u q f w
  obtain ⟨a, b, tiny, p, pin⟩ := flame S w hd small (e.θ.S+4000)
  obtain ⟨v, hv, sol, i⟩ := solve S (by have := high g; omega) pv.zero p
  have le : strings e ≤ e.θ.S + 4000 - 200 := by unfold strings; omega
  have low : Pitch N.interval (strings e) 1 v :=
    (Pitch.down ⟨hv.cd, hv.per, hv.cost.trans (by ugrow [tiny])⟩ le)
  obtain ⟨r, play, x, bound⟩ := accompany g S ((w.gloss.pitch S _).add low) (x := q 0) (.const _)
  have pulse := echo _ _ play bound (by
    filter_upwards [pin, sol] with i law sol x t h
    have cd : ContDiffAt ℝ 2 v.uncurry x := by simpa using sol.smooth.at t
    rw [show (u+v).uncurry = u.uncurry + v.uncurry from rfl, wc_add _ (w.gloss.two _) cd,
      wc_sol sol t, law x t h, add_neg_cancel])
  have pair {t} (ht : t ∈ N.interval) :
      Ev ((u+v).pair t = u.pair t + v.pair t) :=
    sol.mono fun s => (w.gloss.cd _ _).pair_add s.class1 ht
  refine (L.cent ?_).symm.trans (pulse.trans ((Parity.of_eq (w := N.z * L.pay 0 (stamp u q 0)) ?_).trans ?_))
  · refine raw_intro ?_ ?_
    · obtain ⟨c, h, b⟩ := hv.slice (span S) (j := e.θ.S+2999) (by omega) (.of_forall (top S))
      refine ⟨c, ?_, by ugrow [b, tiny]⟩
      filter_upwards [h, pair (top S)] with i h eq
      change pairG _ ((u+v).pair N.P - u.pair N.P) c
      rwa [eq, add_sub_cancel_left]
    · have near := slot_near g S w.gloss ⟨w.gloss.cd _ _, w.law⟩ tiny (hv.down le) play x
      exact .inr (by change ‖r N.P - q N.P‖ ≺[Budget.base] 1; ugrow [near])
  · filter_upwards [pair (bottom S), i, x] with i e h r₀
    rw [h, add_zero] at e
    rw [show stamp (u+v) r 0 = stamp u q 0 from Prod.ext e r₀]
  · have zt : ‖N.z - z‖ ≺ 1 := by
      apply near_zero_iff.mp; simpa using (twist.sub (.const z)).norm
    have c : stamp u q 0 ≲g[purse e] 1 :=
      raw_intro ((w.gloss.pitch S _).slice (span S) (j := e.θ.S+2999) le_rfl
        (.of_forall (bottom S))) (.const _)
    unfold Parity
    simp only [← sub_mul]
    vgrow [zt, L.limited c]

public theorem burst (L : Ledger N) (echo : Echo S L d) (hd : Ev (0 < d)) (small : d ≺ 1)
    (x : State e.θ) (hx : All x.pair) :
    Parity .base (L.pay 0 x) 0 := by
  obtain ⟨z, t, n, h⟩ := S.twist g
  obtain ⟨_, _, _, w⟩ := seed S hx
  exact low_of_seed (resonance g S L echo hd small t) h n w

end

/-!
# End of the echo

Cold contraction in Hm3 (cf. V.M6). Return to the shelter equation
and evolve through a period. Fence this evolution down to the
source tip; the excised part is invisible to the price. By
low-frequency cancellation, we can also high-pass the input
(with a fixed Fourier cutoff), ignore the slots, and still recover
the price.

But many periods of the high-pass fenced evolution can no longer
deliver the price (by cold renewal), since the required return grows
faster than is sustained by the medium on the trapped set. This
kills even the highest frequencies, finishing the obstruction argument.
-/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual
open Set Filter Topology
open scoped ContDiff

open Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.He
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
open scoped ComplexConjugate

sb_fix_matrix

variable {e : Cal.Env} {N : Theater e}

private abbrev Idx := WaveIdx 3 SymIx

private abbrev Music := Arr Idx

private abbrev j (e : Cal.Env) := J e 3000

private abbrev weight (e : Cal.Env) : Wt Idx := waveWt (j e)

private lemma j20 : 20 ≤ j e := by unfold j J; exact_mod_cast show 20 ≤ _ from by omega

private lemma line (k) (x : Music) (i) :
    FHP k x i = Damp.hp k (freq i.1) * x i := by
  rw [FHP, componentOp_apply, Damp.high, diagOp_apply]
  rfl

private lemma soft (k) {w : Wt Idx} {x r} (hx : Ball w x r) : Ball w (FHP k x) r := by
  refine hx.of_le fun i => ?_
  rw [line, norm_mul, Complex.norm_real, Real.norm_eq_abs, Damp.hp,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

private lemma reality (k) {x : Music} (h : vflipConj x = x) :
    vflipConj (FHP k x) = FHP k x := by
  funext i
  rw [vflipConj_apply, line, line, map_mul, Complex.conj_ofReal,
    Damp.hp, Damp.hp, freq_neg, brk_neg, ← vflipConj_apply, h]

private lemma range_cut {k : ℝ} (p : 0 < k) :
    ∃ s : Finset Idx, ∀ i ∉ s, ∀ x : Music, (x - FHP k x) i = 0 := by
  classical
  refine ⟨(freqBall 3 (2*k)) ×ˢ Finset.univ, ?_⟩
  intro i hi x
  simp [mem_freqBall] at hi
  have b := hi.trans_le (norm_le_brk _)
  rw [Pi.sub_apply, line, Damp.hp, Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ p]; linarith)]
  simp

private lemma layer (u : V 3 → Ten ℝ) (hu : Continuous u)
    (χ : V 3 → ℝ) (hc : Continuous χ) (i : SymIx) :
    mulOp (fun x => χ x) (pr i (analyzeField u)) =
      pr i (analyzeField (fun x => χ x • u x)) := by
  have pr_eq (v : V 3 → Ten ℝ) :
      pr i (analyzeField v) = analyze (fun x => v x i) :=
    pr_vanalyze (fun x j => v x j) i
  rw [pr_eq, pr_eq, mulOp_analyze]
  rotate_left
  · exact memLp_tvol (Complex.continuous_ofReal.comp hc) _
  · exact memLp_tvol (Complex.continuous_ofReal.comp ((continuous_apply _).comp hu)) _
  exact congrArg analyze (funext fun _ => (Complex.ofReal_mul ..).symm)

private lemma through (x : Pair) (h : PhaseCP x)
    (χ : V 3 → ℝ) (hc : Continuous χ) :
    wall χ (analyzePhase x) = analyzePhase (mask χ x) := by
  funext p
  rcases p with ⟨k, b, i⟩
  suffices pr (b, i) (wall χ (analyzePhase x)) = pr (b, i) (analyzePhase (mask χ x)) from
    congrFun this k
  rw [wall, pr_componentOp, analyzePhase_apply, analyzePhase_apply, ← pr_bpr, ← pr_bpr]
  cases b
  · rw [bpr_false_joinWave, bpr_false_joinWave]
    exact layer _ h.1.1 _ hc i
  · rw [bpr_true_joinWave, bpr_true_joinWave]
    exact layer _ h.2.1 _ hc i

/-! ## Echo through one period -/

open Branching.Ground SmoothBranching.Ground

private abbrev passage (N : Theater e) (m : Foil.Sheet SymIx) :=
  period N.P (j e) (He.wave .actual 0 0 (Foil.sound m))

private lemma passage_eq [PhaseAPI] [BasicTorAPI] [WaveWPAPI] [TorAPI]
    (h : 0 < N.P) {u : Tone} {m : Foil.Sheet SymIx}
    (hc : NiceLC (e.θ.S + 60000) N.interval (Ground.curry m))
    (hu : TorSol N.interval (Ground.curry m) 0 u)
    (hx : (pairG (j e)).mem (u.pair 0)) :
    passage N m (analyzePhase (u.pair 0)) = analyzePhase (u.pair N.P) := by
  obtain ⟨M, w⟩ := hc.reg h (by omega)
  have l : 1 ≤ j e := (by norm_num : (1 : ℝ) ≤ 20).trans j20
  have r : j e ≤ ((e.θ.S + 60000 : ℕ) : ℝ) - 10 + 1 := by
    unfold j J; push_cast; linarith
  have sol := hu.traj h w l r ⟨le_rfl, h.le⟩ hx ⟨_, WS_valid.zero⟩
  rw [forcePath_zero] at sol
  obtain ⟨_, _, wp⟩ := true_biWP_uniform SymIx (by linarith) r M (N.P - 0)
  rw [passage, wave_off]
  exact ((wp le_rfl w).forward.wp h.le subset_rfl).flow_eq sol

variable [Cusp.Engine]

private abbrev window (S : Shelter N) (χ : V 3 → ℝ) (k : ℝ) : Hy (Op Idx Idx) :=
  wall χ ∘ₗ passage N S.model ∘ₗ FHP k

private lemma choose [RenewalAPI] (S : Shelter N) :
    ∃ r < bar N, ∃ C, 0 < C ∧ ∃ k : ℝ, 0 < k ∧ ∃ χ, Fence univ χ ∧
      χ =ᶠ[𝓝 (sp (N.src 0))] 1 ∧
      Ev (Grows N.P r (weight e) (weight e) (window S χ k) C) := by
  obtain ⟨r, l, h⟩ := RenewalAPI.strict S.metal.pos S.metal.regular S.cold
  obtain ⟨U, o, b, c⟩ := RenewalAPI.cold (ε := 0) (r := r) S.metal.pos S.metal.regular
    (by rw [sub_zero]; exact h)
  obtain ⟨χ, f, eq⟩ := exists_fence_inflate S.cold.compact.isClosed o b
  obtain ⟨n, p⟩ := growth_dyad_std (fun j => window S χ (dyad j))
    (fun j p => c (.inl rfl) (.no_damp _) S.metal.prepared S.metal.matches_seam
      f (.fhp (by simp) p (.of_forall (dyad_pos _))))
  exact ⟨r, l, _, dyad_pos n, _, dyad_pos n, χ, f.subset (subset_univ _), by
    rw [← S.src, Foil.Line.atTime, sp_tx]
    simpa using! eq, p.mono fun h => h n le_rfl⟩

/-! ## Low frequencies and accompaniment are free -/

variable [Tracks]

private def Spent (L : Ledger N) :=
  ∀ x : State e.θ, All x.pair → Parity .base (L.pay 0 x) 0

private abbrev wavePrice (L : Ledger N) : Hy (Pair →ₗ[ℝ] ℂ) :=
  (L.pay 0).comp (LinearMap.inl ..)

section
omit [Cusp.Engine]

private lemma for_slots {L : Ledger N} (h : Spent L) {x : Hy (State e.θ)}
    (hx : ‖x.slots‖ ≲[Budget.base] 1) :
    Parity .base (L.pay 0 x) (wavePrice L x.pair) := by
  obtain ⟨z, v⟩ := limited_limit (x := x.slots) (by ugrow [hx])
  refine L.diff ((L.cent ?_).trans (h (0, z) (fun _ => ⟨_, Phase.gauge_valid.zero⟩)))
  refine raw_intro ?_ (.inr ?_)
  · exact pv.zero.congr (.of_forall (by intro; change 0 = x.pair - x.pair - 0; simp))
  · have : ‖x.slots - z‖ ≺ 1 := by
      apply near_zero_iff.mp; simpa using (v.sub (.const z)).norm
    change ‖x.slots - 0 - z‖ ≺[Budget.base] 1
    simp only [sub_zero]
    ugrow [this]

omit [Tracks] in
private lemma finite_price {w : Wt Idx}
    (f : Hy (Music →ₗ[ℝ] ℂ)) (h : ∀ y, FinSupp y → Parity .base (f y) 0)
    {s : Finset Idx} {y : Hy Music}
    (hy : RBall Budget.base.Bound w y 1)
    (hs : Ev (∀ i ∉ s, y i = 0)) :
    Parity .base (f y) 0 := by
  classical
  have atom (i) : ‖f (y i • unit i)‖ ≺[Budget.base] 1 := by
    obtain ⟨r, g, b⟩ := hy
    have yi : ‖y i‖ ≲ 1 := by ugrow [g.mono (fun h => Ball.coord h i), b, w.pos i]
    have re := Ev.of_forall (p := |(y i).re| ≤ ‖y i‖) (Complex.abs_re_le_norm _)
    have im := Ev.of_forall (p := |(y i).im| ≤ ‖y i‖) (Complex.abs_im_le_norm _)
    have eq : Ev (f (y i • unit i) =
        (y i).re • f (unit i) + (y i).im • f (Complex.I • unit i)) := by
      apply Ev.of_forall; intro
      rw [← map_smul, ← map_smul, ← map_add, ← smul_assoc,
        ← Complex.coe_smul (y i).re, ← add_smul, Complex.real_smul, Complex.re_add_im]
    vgrow [yi, re, im, eq, Parity.zero.mp (h _ (.unit i)),
      Parity.zero.mp (h _ ((FinSupp.unit i).smul Complex.I))]
  have cheap (s : Finset Idx) : ‖∑ i ∈ s, f (y i • unit i)‖ ≺[Budget.base] 1 := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; vgrow []
    | @insert i s hi ih => simp only [Finset.sum_insert hi]; vgrow [atom i, ih]
  refine Parity.trans (Parity.of_eq ?_) (Parity.zero.mpr (cheap s))
  filter_upwards [hs] with k g
  rw [← map_sum]
  refine congrArg f (funext fun i => ?_)
  by_cases hi : i ∈ s
  · simp [Finset.sum_apply, unit_apply, hi]
  · simp [Finset.sum_apply, unit_apply, hi, g i hi]

private abbrev unitCost (e : Cal.Env) (x : Hy Pair) := x ≲g[pairG (j e)] 1

private lemma pass [PhaseAPI] {L : Ledger N} (h : Spent L)
    {k : ℝ} (p : 0 < k) {x : Hy Pair} (hx : unitCost e x) :
    ∃ v : Hy Pair, unitCost e v ∧ Ev (analyzePhase v = FHP k (analyzePhase x)) ∧
      Parity .base (wavePrice L v) (wavePrice L x) := by
  have c := r_analyzePhase hx
  have d : RBall Budget.base.Bound (weight e) (FHP k (analyzePhase x)) 1 :=
    let ⟨_, g, b⟩ := c
    ⟨_, g.mono (soft k), b⟩
  have f := d.fits.mono fun g => g.wmono (waveWt_mono j20)
  have g := (hx.map (.of_forall fun _ b => Phase.gauge_of_le b j20)).mem
  obtain ⟨s, hs⟩ := range_cut p
  have cheap := finite_price ((wavePrice L).comp (synthPhase ℝ)) (fun y hy =>
    h (_, 0) (fun _ => mem_synthPhase (hy.fits _) (hy.fits _)))
    (s := s) (c.sub d) (.of_forall (fun i hi => hs i hi _))
  refine ⟨_, d.synthPhase f,
    filter_all _ => analyze_synth_real ¡f (reality k (PhaseAPI.analyze_real (phaseCP_of_mem ¡g))), ?_⟩
  apply Parity.symm
  refine Parity.zero.mp ((Parity.of_eq ?_).trans cheap)
  filter_upwards [g] with i hx
  simp only [LinearMap.comp_apply, map_sub, PhaseAPI.synth_analyze hx]

end

/-! ## Iterating the window -/

variable [PhaseAPI] [BasicTorAPI] [WaveWPAPI] [TorAPI]
  [Receipt.Register] [RegAPI]
  [ParaPhysAPI] [LawAPI] [MoldStencilAPI]

private lemma closeStep (g : N.Stage) (S : Shelter N)
    {k : ℝ} (p : 0 < k) {χ : V 3 → ℝ} (f : Fence univ χ)
    (eq : χ =ᶠ[𝓝 (sp (N.src 0))] 1)
    {L : Ledger N} (h : Spent L) {d : Hy ℝ} (echo : Echo S L d)
    {x : Hy Pair} (hx : unitCost e x) :
    ∃ y : Hy Pair, Ev (PhaseCP y ∧ analyzePhase y = window S χ k (analyzePhase x)) ∧
      Parity .base (wavePrice L y) (N.z * wavePrice L x) := by
  obtain ⟨v, hv, w, fee⟩ := pass h p hx
  have zero := Budget.Bound.const (b := Budget.base) ‖(0 : Cusp.Slots e.θ)‖
  have c : (v, 0) ≲g[purse e] 1 := raw_intro hv zero
  obtain ⟨z, cz, price, sol⟩ := Echo.sound g S echo c
  have cz' := cz.raw_pair
  have m := clear_pair cz' (m := e.θ.S+1500) (by unfold J; push_cast; linarith)
  have b := (m.mask (regular_fixed f.per f.smooth)).pay le_rfl
  refine ⟨mask χ z.pair, ?_, ?_⟩
  · filter_upwards [sol, w, hv.mem, S.nice (e.θ.S+60000), cz.raw_pair.mem,
        b.mem] with i sol e hi nice last masked
    obtain ⟨u, s, a, b⟩ := sol
    change u.pair 0 = v at a
    have per := passage_eq g.pos nice s (a.symm ▸ hi)
    rw [a, e, b] at per
    exact ⟨phaseCP_of_mem masked, by rw [window, LinearMap.comp_apply, LinearMap.comp_apply,
      per, through _ (phaseCP_of_mem last) _ f.smooth.continuous]⟩
  · refine Parity.trans ?_ ((for_slots h cz.raw_slots).symm.trans
      (price.trans (fee.mul (by ugrow [g.z_upper]))))
    refine Parity.base (L.diff (x := (mask χ z.pair, 0)) (y := (z.pair, 0)) (L.source g ⟨le_rfl, g.pos.le⟩ ?_
      (continuous_sp.continuousAt.eventually eq) ?_))
    · have b₁ : (mask χ z.pair, 0) ≲g[purse e 1500] 1 := raw_intro b zero
      have b₂ : (z.pair, 0) ≲g[purse e 1500] 1 := raw_intro (m.pay le_rfl) zero
      exact (raw_v.sub b₁ b₂).mono (Budget.base_le _)
    · refine .of_forall ⟨sub_self _, fun x hx => ?_⟩
      have v : χ (sp (tx 0 x)) = 1 := hx.2
      rw [sp_tx] at v
      change χ x • z.pair.1 x - z.pair.1 x = 0 ∧ χ x • z.pair.2 x - z.pair.2 x = 0
      simp [v]

private theorem squeeze [RenewalAPI] (g : N.Stage) (S : Shelter N)
    {L : Ledger N} (h : Spent L) {d : Hy ℝ} (echo : Echo S L d)
    {x : Hy Pair} (hx : unitCost e x) :
    Parity .base (wavePrice L x) 0 := by
  obtain ⟨r, l, C, _, k, p, χ, f, eq, gr⟩ := choose S
  obtain ⟨D, hD⟩ := PhaseAPI.props SymIx ℝ
  obtain ⟨a, b, c⟩ := r_analyzePhase hx
  obtain ⟨A, hA⟩ := bound_one_iff.mp (by ugrow [c] : a ≲ 1)
  let W := @window e N _ S χ k
  let t := Real.exp (r*N.P)
  let T := Real.exp (bar N*N.P)
  have cost {n : ℕ} {y : Hy Pair}
      (hy : Ev (PhaseCP y ∧ analyzePhase y = (W ^ n) (analyzePhase x))) :
      Ev (pairG (j e) y (D*C*A * t^n)) := by
    filter_upwards [hy, b, hA, gr] with i hy b hA g
    rw [show D*C*A * t^n = D * (C * Real.exp (r * (n*N.P)) * A) by
      rw [mul_left_comm r, Real.exp_nat_mul]; dsimp [t]; ring]
    apply hD.of_analyze hy.1
    rw [hy.2]
    exact (g n).ap (b.mono ((le_abs_self _).trans hA))
  have run (n : ℕ) :
      ∃ y : Hy Pair, Ev (PhaseCP y ∧ analyzePhase y = (W ^ n) (analyzePhase x)) ∧
        Parity .base (wavePrice L y) (N.z ^ n * wavePrice L x) := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      exact ⟨x, hx.mem.mono (fun m => ⟨phaseCP_of_mem m, rfl⟩), .refl _⟩
    | succ n ih =>
      obtain ⟨y, w, t⟩ := ih
      obtain ⟨v, b, a⟩ := closeStep g S p f eq h echo
        (x := y) ⟨_, cost w, .const _⟩
      simp only [pow_succ', mul_assoc]
      refine ⟨v, ?_, a.trans (t.mul (by ugrow [g.z_upper]))⟩
      filter_upwards [w, b] with i w b
      exact ⟨b.1, by rw [b.2, w.2]; rfl⟩
  have TP : 0 < T := Real.exp_pos _
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (Real.exp_pos _).le TP.le)
    ((div_lt_one TP).mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right l g.pos)))
  suffices n : Near (𝓝 0) ‖wavePrice L x‖ by
    rw [Parity.zero]; ugrow [near_zero_iff.mp n]
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  simp only [dist_zero_right, Real.norm_eq_abs, abs_norm]
  obtain ⟨n, p⟩ : ∃ n : ℕ, D*C*A * t^n < (ε/2) * T^n := by
    have lim := decay.const_mul (D*C*A)
    rw [mul_zero] at lim
    obtain ⟨n, p⟩ := (lim.eventually (gt_mem_nhds (half_pos pos))).exists
    refine ⟨n, (div_lt_iff₀ (pow_pos TP n)).mp ?_⟩
    simpa [div_pow, ← mul_div_assoc] using p
  obtain ⟨y, w, a⟩ := run n
  have err : Ev (‖wavePrice L y - N.z ^ n * wavePrice L x‖ < (ε/2)*T^n) := by
    unfold Parity at a
    ugrow [a, mul_pos (half_pos pos) (pow_pos TP n)]
  filter_upwards [err, cost w, L.tight, z_ge g] with i err h b z
  have ball : purse e 3000 (y, 0) (D*C*A * t^n) :=
    raw_iff.mpr ⟨h, (norm_zero (E := Cusp.Slots _)).trans_le (Phase.gauge_valid.nonneg h)⟩
  have cheap : ‖wavePrice L y‖ ≤ 1*(D*C*A * t^n) := b.2 ball
  have e := norm_le_norm_sub_add (N.z ^ n * wavePrice L x) (wavePrice L y)
  rw [norm_mul, norm_pow, norm_sub_rev] at e
  apply lt_of_mul_lt_mul_left _ (pow_pos TP n).le
  refine lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ TP.le z n) (norm_nonneg _)) e) ?_
  linarith only [cheap, p, err]

variable [RenewalAPI] [Booking] [Dual.StageAPI] [ShelterAPI] [EchoAPI]

public theorem finale : EarningsAPI where
  zero booked _ earnings _ high := by
    by_contra bad
    have g := stage booked
    obtain ⟨L⟩ := have_ledger earnings g.pos.le high bad
    obtain ⟨S⟩ := ShelterAPI.safe booked
    obtain ⟨d, p, t, echo⟩ := EchoAPI.echo booked S L
    have h : Spent L := burst g S L echo p t
    exact L.stop fun x c => (for_slots h c.raw_slots).trans (squeeze g S h echo c.raw_pair)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Dual.Source.finale

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Source
