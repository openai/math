module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Ribbon jet calculations

Tools for low derivatives of one-parameter families and their jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj

set_option autoImplicit false

@[expose] public section
noncomputable section

-- Performance: prevent expensive unfolding in unification.

attribute [local irreducible] ContDiffAt DifferentiableAt
open Filter
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First jet, as value and derivative. -/
def jet (f : E → F) (x : E) := (f x, fderiv ℝ f x)

/-- Derivative in the parameter. -/
def ps (f : ℝ × E → F) (p : ℝ × E) : F := deriv (fun s => f (s, p.2)) p.1

/-- First jet at fixed parameter. -/
def jetc (f : ℝ × E → F) (p : ℝ × E) := jet (fun x => f (p.1, x)) p.2

variable {f : ℝ × E → F} {p : ℝ × E} {s : ℝ} {x : E} {n m : ℕ∞ω}

lemma cd_ps (h : ContDiffAt ℝ n f p) (hm : m + 1 ≤ n) : ContDiffAt ℝ m (ps f) p := by
  have hd : ContDiffAt ℝ m (fun q : ℝ × E =>
      fderiv ℝ (fun s => f (s, q.2)) q.1) p :=
    ContDiffAt.fderiv (f := fun q s => f (s, q.2))
      (h.comp (f := fun r => (r.2, r.1.2)) (p, p.1)
        (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst hm
  exact hd.clm_apply contDiffAt_const

lemma cd_jetc (h : ContDiffAt ℝ n f p) (hm : m + 1 ≤ n) : ContDiffAt ℝ m (jetc f) p := by
  refine (h.of_le (le_self_add.trans hm)).prodMk ?_
  exact ContDiffAt.fderiv (f := fun q x => f (q.1, x))
    (h.comp (f := fun r => (r.1.1, r.2)) (p, p.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd hm

lemma hasDerivAt_ps (h : DifferentiableAt ℝ f (s, x)) :
    HasDerivAt (fun t => f (t, x)) (ps f (s, x)) s :=
  (h.comp (f := fun t => (t, x)) s (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt

lemma ps_eq (h : DifferentiableAt ℝ f p) : ps f p = fderiv ℝ f p (1, 0) :=
  (h.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.2)) p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _))).deriv

lemma jet_snd (h : DifferentiableAt ℝ f p) (v : E) :
    (jetc f p).2 v = fderiv ℝ f p (0, v) :=
  DFunLike.congr_fun
    (h.hasFDerivAt.comp (f := fun x => (p.1, x)) p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv v

private lemma ps_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : DifferentiableAt ℝ f p) (L : F →L[ℝ] G) :
    L (ps f p) = ps (fun q => L (f q)) p :=
  (L.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_ps h)).deriv.symm

omit [NormedSpace ℝ E] in
lemma ps_congr {g : ℝ × E → F} (eq : f =ᶠ[𝓝 p] g) : ps f p = ps g p :=
  Filter.EventuallyEq.deriv_eq ((continuousAt_id.prodMk continuousAt_const).eventually eq)

open ContinuousLinearMap in
private lemma mixed_snd (h : ContDiffAt ℝ 2 f p) (v : E) :
    (ps (jetc f) p).2 v = fderiv ℝ (fderiv ℝ f) p (1, 0) (0, v) := by
  have dj := (cd_jetc h (m := 1) le_rfl).differentiableAt one_ne_zero
  change ((apply ℝ F v).comp (snd ℝ F _)) (ps (jetc f) p) = _
  rw [ps_clm dj]
  let L := apply ℝ F ((0, v) : ℝ × E)
  have eq : (fun q => (jetc f q).2 v) =ᶠ[𝓝 p] fun q => L (fderiv ℝ f q) :=
    (h.eventually (by decide)).mono fun _ hq => jet_snd (hq.differentiableAt (by decide)) v
  have d := (h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (ps_congr eq).trans ((ps_clm d L).symm.trans (congrArg L (ps_eq d)))

open ContinuousLinearMap in
lemma ps_jetc (h : ContDiffAt ℝ 2 f p) : ps (jetc f) p = jetc (ps f) p := by
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun v => ?_)
  · exact ps_clm ((cd_jetc h (m := 1) le_rfl).differentiableAt one_ne_zero) (fst ..)
  rw [mixed_snd h,
    h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]),
    jet_snd ((cd_ps h (m := 1) le_rfl).differentiableAt one_ne_zero)]
  let L := apply ℝ F ((1, 0) : ℝ × E)
  have eq : ps f =ᶠ[𝓝 p] L ∘ fderiv ℝ f :=
    (h.eventually (by decide)).mono fun _ hq => ps_eq (hq.differentiableAt (by decide))
  have d := (h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [eq.fderiv_eq, (L.hasFDerivAt.comp p d.hasFDerivAt).fderiv]
  rfl

/-! ### The jet trick

Suppose `f(s,x)` has vanishing x-jet along a differentiable family `y(s)`,
and vanishes identically in x at s=0. At the intersection, `ps f` has
vanishing x-jet too and `ps (ps f)` vanishes. In fact the entire Hessian
of f must vanish: it kills the tangent to y, and vanishes on pairs of
x directions since `f(0,·)=0`.
-/

variable {y : ℝ → E}

private lemma tangent (hy : DifferentiableAt ℝ y s)
    (hf : DifferentiableAt ℝ f (s, y s))
    (h0 : ∀ᶠ r in 𝓝 s, f (r, y r) = 0)
    (hx : (jetc f (s, y s)).2 = 0) : ps f (s, y s) = 0 := by
  have d := hf.hasFDerivAt.comp_hasDerivAt (f := fun r => (r, y r)) s
    ((hasDerivAt_id' s).prodMk hy.hasDerivAt)
  have d0 : HasDerivAt (fun r => f (r, y r)) 0 s :=
    (hasDerivAt_const s (0 : F)).congr_of_eventuallyEq h0
  have eq := d.unique d0
  rw [show ((1 : ℝ), deriv y s) = (1, 0) + (0, deriv y s) by
    rw [Prod.mk_add_mk, add_zero, zero_add], map_add, ← ps_eq hf, ← jet_snd hf,
    hx, zero_apply, add_zero] at eq
  exact eq

lemma jet_const (x : E) (c : F) : jet (fun _ => c) x = (c, 0) := by
  rw [jet, fderiv_fun_const]
  rfl

lemma jet_trick (hf : ContDiffAt ℝ 2 f (s, y s)) (h0 : ∀ x, f (s, x) = 0)
    (along : ∀ᶠ r in 𝓝 s, DifferentiableAt ℝ y r ∧ jetc f (r, y r) = 0) :
    jetc (ps f) (s, y s) = 0 ∧ ps (ps f) (s, y s) = 0 := by
  have hy := along.self_of_nhds.1
  have along0 : ∀ᶠ r in 𝓝 s, f (r, y r) = 0 :=
    along.mono fun _ h => congrArg Prod.fst h.2
  have zero : jetc (ps f) (s, y s) = 0 := by
    rw [← ps_jetc hf]
    refine tangent hy ((cd_jetc hf (m := 1) le_rfl).differentiableAt one_ne_zero)
      (along.mono fun _ => And.right) ?_
    have eq : (fun x => jetc f (s, x)) = fun _ => 0 := by
      funext x
      rw [jetc]
      exact (congrArg (fun g => jet g x) (funext h0)).trans (jet_const ..)
    change (jet (fun x => jetc f (s, x)) _).2 = 0
    rw [eq, jet_const]
  refine ⟨zero, tangent hy ((cd_ps hf (m := 1) le_rfl).differentiableAt one_ne_zero)
    ?_ (congrArg Prod.snd zero)⟩
  filter_upwards [along, eventually_eventually_nhds.mpr along0,
    (continuousAt_id.prodMk hy.continuousAt).eventually (hf.eventually (by decide))]
    with r ar hr cd
  exact tangent ar.1 (cd.differentiableAt (by decide)) hr (congrArg Prod.snd ar.2)

/-! ### Second derivatives of families -/

lemma ps_ps_jetc (h : ContDiffAt ℝ 3 f p) :
    ps (ps (jetc f)) p = jetc (ps (ps f)) p := by
  rw [← ps_jetc (cd_ps h (m := 2) le_rfl)]
  refine ps_congr ((h.eventually (by decide)).mono fun q hq => ps_jetc (hq.of_le (by decide)))

lemma chain₂ {g : E → F} (hg : ContDiffAt ℝ 2 g (y s)) (hy : ContDiffAt ℝ 2 y s) :
    deriv (deriv (g ∘ y)) s =
      fderiv ℝ (fderiv ℝ g) (y s) (deriv y s) (deriv y s) +
      fderiv ℝ g (y s) (deriv (deriv y) s) := by
  have eq : deriv (g ∘ y) =ᶠ[𝓝 s] fun t => fderiv ℝ g (y t) (deriv y t) := by
    filter_upwards [hy.eventually (by decide),
      hy.continuousAt.eventually (hg.eventually (by decide))]
      with t yt gt
    exact ((gt.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (yt.differentiableAt (by decide)).hasDerivAt).deriv
  rw [eq.deriv_eq]
  have dg := ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have a := dg.comp_hasDerivAt s (hy.differentiableAt (by decide)).hasDerivAt
  have dy : ContDiffAt ℝ 1 (deriv y) s :=
    (hy.fderiv_right le_rfl).clm_apply contDiffAt_const
  exact (a.clm_apply (dy.differentiableAt one_ne_zero).hasDerivAt).deriv

/-! ### Strict sign from two coefficients -/

open Set

private lemma barrier₂ {u v w : ℝ → ℝ} {c s : ℝ} (hs : 0 ≤ s)
    (du : ∀ t ∈ Icc 0 s, HasDerivAt u (v t) t)
    (dv : ∀ t ∈ Icc 0 s, HasDerivAt v (w t) t)
    (u0 : u 0 ≤ 0) (v0 : v 0 ≤ 0)
    (cond : ∀ t ∈ Icc 0 s, v t = c * (2 * t) → w t < c * 2) :
    u s ≤ c * s ^ 2 := by
  have dv' : ∀ t, HasDerivAt (fun t => c * (2 * t)) (c * 2) t := by
    intro t
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 2).const_mul c
  have bd : ∀ t ∈ Icc 0 s, v t ≤ c * (2 * t) := fun t ht =>
    image_le_of_deriv_right_lt_deriv_boundary
      (fun _ ht => (dv _ ht).continuousAt.continuousWithinAt)
      (fun _ ht => (dv _ (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simpa only [mul_zero] using v0)
      dv'
      (fun _ ht => cond _ (Ico_subset_Icc_self ht)) ht
  have du' : ∀ t, HasDerivAt (fun t => c * t ^ 2) (c * (2 * t)) t := by
    intro t
    simpa using ((hasDerivAt_id' t).pow 2).const_mul c
  exact image_le_of_deriv_right_le_deriv_boundary
    (fun _ ht => (du _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (du _ (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simpa using u0)
    (fun t _ => (du' t).continuousAt.continuousWithinAt)
    (fun t _ => (du' t).hasDerivWithinAt)
    (fun _ ht => bd _ (Ico_subset_Icc_self ht))
    (right_mem_Icc.mpr hs)

/-- Uniform quadratic margin if the zeroth coefficient is nonpositive,
first nonpositive and second strictly negative whenever the first vanishes. -/
lemma quadratic_margin {K : Set E} (compact : IsCompact K)
    {u : ℝ × E → ℝ} (cd : ∀ x ∈ K, ContDiffAt ℝ 2 u (0, x))
    (h0 : ∀ x ∈ K, u (0, x) ≤ 0)
    (h1 : ∀ x ∈ K, ps u (0, x) ≤ 0)
    (h2 : ∀ x ∈ K, ps u (0, x) = 0 → ps (ps u) (0, x) < 0) :
    ∃ c < 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x ∈ K, u (s, x) ≤ c * s ^ 2 := by
  have near : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), ∀ x ∈ K, ContDiffAt ℝ 2 u (z.1, x) ∧
      (ps u (z.1, x) = z.2 * (2 * z.1) → ps (ps u) (z.1, x) < z.2 * 2) := by
    apply compact.eventually_forall_of_forall_eventually
    intro x hx
    let p : (ℝ × ℝ) × E := ((0, 0), x)
    have proj : ContinuousAt (fun z => (z.1.1, z.2)) p :=
      continuousAt_fst.fst.prodMk continuousAt_snd
    have cd0 := cd x hx
    have cd1 := cd_ps cd0 (m := 1) le_rfl
    refine (proj.eventually (cd0.eventually (by decide))).and ?_
    rcases (h1 x hx).lt_or_eq with lt | eq
    · have c1 : ContinuousAt (fun z => ps u (z.1.1, z.2)) p :=
        cd1.continuousAt.tendsto.comp proj
      have c2 : ContinuousAt (fun z => z.1.2 * (2 * z.1.1)) p :=
        continuousAt_fst.snd.mul (continuousAt_const.mul continuousAt_fst.fst)
      exact (c1.eventually_lt c2 (by simpa [p] using lt)).mono fun _ h e => (h.ne e).elim
    have c1 : ContinuousAt (fun z => ps (ps u) (z.1.1, z.2)) p :=
      (cd_ps cd1 (m := 0) (by simp)).continuousAt.tendsto.comp proj
    have c2 : ContinuousAt (fun z => z.1.2 * 2) p := continuousAt_fst.snd.mul continuousAt_const
    exact (c1.eventually_lt c2 (by simpa [p] using h2 x hx eq)).mono fun _ h _ => h
  obtain ⟨r, pos, near⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨c, cr, cn⟩ := exists_between (neg_lt_zero.mpr pos)
  refine ⟨c, cn, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT pos] with s hs x hx
  have ball (t : ℝ) (ht : t ∈ Icc 0 s) : (t, c) ∈ Metric.ball (0, 0) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    change max (dist t 0) (dist c 0) < _
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg ht.1]
    exact max_lt (ht.2.trans_lt hs.2) (abs_lt.mpr ⟨cr, cn.trans pos⟩)
  exact barrier₂ (w := fun t => ps (ps u) (t, x)) hs.1.le
    (fun t ht => hasDerivAt_ps ((near (ball t ht) x hx).1.differentiableAt (by decide)))
    (fun t ht => hasDerivAt_ps ((cd_ps (near (ball t ht) x hx).1 (m := 1) le_rfl).differentiableAt
      one_ne_zero))
    (h0 x hx) (h1 x hx)
    (fun t ht => (near (ball t ht) x hx).2)

/-! ### Quadratic bound near vanishing jets -/

private lemma far_bound {a b c δ d : ℝ} (hδ : 0 < δ) (ha : a ≤ b)
    (hd : δ ≤ d) (hc : 0 ≤ c) :
    a ≤ max c (b / δ ^ 2) * d ^ 2 := by
  have hp := pow_pos hδ 2
  exact ha.trans (((div_le_iff₀ hp).mp (le_max_right c (b / δ ^ 2))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hd 2) (hc.trans (le_max_left ..))))

lemma quadratic_bound {K : Set E} (comp : IsCompact K)
    {g : E → F} (cd : ∀ x ∈ K, ContDiffAt ℝ 2 g x) :
    ∃ C > 0, ∀ x ∈ K, jet g x = 0 → ∀ y ∈ K, ‖g y‖ ≤ C * dist y x ^ 2 := by
  obtain ⟨b, hb⟩ := comp.exists_bound_of_continuousOn
    (fun _ hx => (cd _ hx).continuousAt.continuousWithinAt)
  have cdc (x) (hx : x ∈ K) : ContinuousAt (fderiv ℝ (fderiv ℝ g)) x :=
    (((cd x hx).fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) (by simp)).continuousAt
  obtain ⟨m, hm⟩ := comp.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ g))
    (fun x hx => (cdc x hx).continuousWithinAt)
  obtain ⟨M, hM⟩ := exists_gt (max 0 m)
  rw [max_lt_iff] at hM
  let U := {x | ContDiffAt ℝ 2 g x ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M}
  have sub : K ⊆ interior U := fun x hx => mem_interior_iff_mem_nhds.mpr <|
    ((cd x hx).eventually (by decide)).and
      ((cdc x hx).norm (Iic_mem_nhds ((hm x hx).trans_lt hM.2)))
  obtain ⟨δ, pos, sub⟩ := comp.exists_cthickening_subset_open isOpen_interior sub
  refine ⟨max M (b / δ ^ 2), hM.1.trans_le (le_max_left ..),
    fun x hx hx0 y hy => ?_⟩
  rcases le_total δ (dist y x) with far | near
  · exact far_bound pos (hb y hy) far hM.1.le
  let S := Metric.closedBall x (dist y x)
  have mem : x ∈ S := Metric.mem_closedBall_self dist_nonneg
  have cv : Convex ℝ S := convex_closedBall ..
  have ss : S ⊆ U :=
    (Metric.closedBall_subset_closedBall near).trans
      ((Metric.closedBall_subset_cthickening hx δ).trans (sub.trans interior_subset))
  have dv (z) (hz : z ∈ S) : ‖fderiv ℝ g z‖ ≤ M * dist y x := by
    have bd := cv.norm_image_sub_le_of_norm_fderiv_le
      (fun _ hz => ((ss hz).1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      (fun _ hz => (ss hz).2) mem hz
    have dx : fderiv ℝ g x = 0 := congrArg Prod.snd hx0
    rw [dx, sub_zero, ← dist_eq_norm] at bd
    exact bd.trans (mul_le_mul_of_nonneg_left hz hM.1.le)
  have bd := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => (ss hz).1.differentiableAt (by decide))
    dv mem (show y ∈ S from Metric.mem_closedBall.mpr le_rfl)
  have gx : g x = 0 := congrArg Prod.fst hx0
  rw [gx, sub_zero, ← dist_eq_norm, mul_assoc, ← pow_two] at bd
  exact bd.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj
