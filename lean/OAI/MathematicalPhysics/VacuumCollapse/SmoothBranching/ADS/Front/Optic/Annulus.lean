module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.FiniteType
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaCups

/-!
# From one-sided germs to symbol profiles

Part of our transport argument for ADS.

In our setting we have functions of a base point and a frequency. They
are twice differentiable. At any given point we can agree (on one side
in the base variable) with a smooth germ. We deduce Taylor estimates
in the base variable for high pure frequency derivatives.

We then apply this lemma in a criterion for the annular symbol bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Ultra Years
open scoped Topology ContDiff FastInstances

/-! ## A mean value lemma with parameter

We use the following principle. For functions `f x p`, bounds on their
increments in `x`, in high jet norms in the `p` variable, follow from such
bounds on their derivative in `x`. Here we **do not** require joint
regularity in `(x, p)`. We use differences and induction on jet order.
-/

section
open scoped Tropic

variable {X P E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : P → E} {k : ℕ} {B : ℝ}

private lemma iterate_shift (hd : ∀ p, ContDiffAt ℝ ∞ f p) (p u : P) :
    iteratedFDeriv ℝ k (fun q => f (q+u) - f q) p =
      iteratedFDeriv ℝ k f (p+u) - iteratedFDeriv ℝ k f p := by
  have h q : ContDiffAt ℝ k f q := (hd q).of_le (WithTop.coe_le_coe.mpr le_top)
  simpa only [iteratedFDeriv_comp_add_right] using!
    iteratedFDeriv_sub_apply
      (show ContDiffAt ℝ k (fun q => f (q+u)) p from
        (h _).comp _ (contDiffAt_id.add contDiffAt_const)) (h p)

private lemma stamp_shift (h : ∀ p, Stamp (k+1) f p B) (u p : P) :
    Stamp k (fun q => f (q+u) - f q) p (B * ‖u‖) := by
  have hd q := (h q).cd
  refine ⟨((hd _).comp _ (contDiffAt_id.add contDiffAt_const)).sub (hd p),
    jnorm_le_iff.mpr fun j hj => ?_⟩
  rw [iterate_shift hd]
  suffices ‖_ - _‖ ≤ B * ‖(p+u) - p‖ by simpa using this
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => (hd q).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)))
    (fun q _ => by rw [norm_fderiv_iteratedFDeriv]
                   exact (iteratedFDeriv_le_jnorm (Nat.add_le_add_right hj 1)).trans (h q).bound)
    (mem_univ _) (mem_univ _)

private lemma succ_shift (h : ∀ p, Stamp k f p B)
    (hd : ∀ u p, Stamp k (fun q => f (q+u) - f q) p (B * ‖u‖)) (p : P) :
    Stamp (k+1) f p B := by
  refine ⟨(h p).cd, jnorm_succ.le.trans (max_le (h p).bound ?_)⟩
  rw [← norm_fderiv_iteratedFDeriv]
  refine norm_fderiv_le_of_lipschitz ℝ (C := ⟨B, (h p).nonneg⟩)
    (LipschitzWith.of_dist_le_mul fun a b => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  have hb := (iteratedFDeriv_le_jnorm le_rfl).trans (hd (a-b) b).bound
  rwa [iterate_shift (fun q => (h q).cd), add_sub_cancel] at hb

open ContinuousLinearMap (inl)

lemma stamp_increment {F : X → P → E} {g : X → P → X × P →L[ℝ] E}
    {s : Set X} {x y : X} (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hf : ∀ p, ContDiffAt ℝ ∞ (fun q => F y q - F x q) p)
    (hd : ∀ z ∈ s, ∀ p, HasFDerivAt (fun w => F w p) ((g z p).comp (inl ℝ X P)) z)
    (hg : ∀ z ∈ s, ∀ p, Stamp k (g z) p B) :
    ∀ p, Stamp k (fun q => F y q - F x q) p (B * ‖y-x‖) := by
  induction k generalizing B F g with
  | zero =>
    intro p
    refine ⟨hf p, jnorm_zero.le.trans ?_⟩
    refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd z hz p).hasFDerivWithinAt) (fun z hz => ?_) hx hy
    exact ContinuousLinearMap.opNorm_le_bound _ (hg z hz p).nonneg fun u =>
      (g z p).le_of_opNorm_le (hg z hz p).val (u, 0) |>.trans (by simp)
  | succ k ih =>
    refine succ_shift (ih hf hd (fun z hz p => (hg z hz p).lower (by omega))) ?_
    intro u p
    have he : (fun q => (F y (q+u) - F y q) - (F x (q+u) - F x q)) =
              (fun q => (F y (q+u) - F x (q+u)) - (F y q - F x q)) :=
      funext fun _ => sub_sub_sub_comm ..
    rw [← he, mul_right_comm]
    refine ih (F := fun w q => F w (q+u) - F w q) ?_ ?_
      (fun z hz => stamp_shift (hg z hz) u) p
    · rw [he]
      exact fun q => ((hf _).comp _ (contDiffAt_id.add contDiffAt_const)).sub (hf q)
    · exact fun z hz q => (hd z hz _).sub (hd z hz q)

/-! ## One-sided germ bounds -/

/-- `n` orders of actual regularity, with `k`-jet bounds on one side.
Only used when `n ≤ 2` and the side is either all space or a closed
half-space containing the base point. -/
structure PW (n k : ℕ) (s : Set P) (f : P → E) (p : P) (B : ℝ) : Prop where
  cd : ContDiffAt ℝ n f p
  fill : ∃ g, Stamp k g p B ∧ f p = g p ∧ f =ᶠ[𝓝[s] p] g

variable {n : ℕ} {s : Set P} {C : ℝ} {p : P}

lemma Stamp.pw (h : Stamp k f p B) : PW n k s f p B :=
  ⟨h.cd.of_le (WithTop.coe_le_coe.mpr le_top), f, h, rfl, EventuallyEq.rfl⟩

lemma Stamp.eval {f : P → X →L[ℝ] E} (h : Stamp k f p B) (x : X) :
    Stamp k (fun q => f q x) p (B * ‖x‖) := by
  refine ⟨h.cd.clm_apply contDiffAt_const, (jnorm_clm_apply_const h.finite x).trans ?_⟩
  tropic [h.bound, jnorm_nonneg k f p]

namespace PW

variable {g : P → E}

lemma val (h : PW n k s f p B) : ‖f p‖ ≤ B := by
  obtain ⟨_, hd, e, _⟩ := h.fill
  exact e.symm ▸ hd.val

lemma mono (h : PW n k s f p B) (hle : B ≤ C) : PW n k s f p C := by
  obtain ⟨_, hd, he⟩ := h.fill
  exact ⟨h.cd, _, hd.mono hle, he⟩

lemma lower (h : PW n k s f p B) {j : ℕ} (hle : j ≤ k) : PW n j s f p B := by
  obtain ⟨_, hd, he⟩ := h.fill
  exact ⟨h.cd, _, hd.lower hle, he⟩

lemma congr (h : PW n k s f p B) (e : g =ᶠ[𝓝 p] f) : PW n k s g p B := by
  obtain ⟨_, hd, he, he'⟩ := h.fill
  exact ⟨h.cd.congr_of_eventuallyEq e, _, hd, e.self_of_nhds.trans he,
    (e.filter_mono nhdsWithin_le_nhds).trans he'⟩

lemma add (h : PW n k s f p B) (h' : PW n k s g p C) :
    PW n k s (fun q => f q + g q) p (B + C) := by
  obtain ⟨_, hd, e, he⟩ := h.fill
  obtain ⟨_, hd', e', he'⟩ := h'.fill
  exact ⟨h.cd.add h'.cd, _, hd.add hd', by rw [e, e'], he.add he'⟩

lemma sub (h : PW n k s f p B) (h' : PW n k s g p C) :
    PW n k s (fun q => f q - g q) p (B + C) := by
  obtain ⟨_, hd, e, he⟩ := h.fill
  obtain ⟨_, hd', e', he'⟩ := h'.fill
  exact ⟨h.cd.sub h'.cd, _, hd.sub hd', by rw [e, e'], he.sub he'⟩

lemma prod {g : P → X} (h : PW n k s f p B) (h' : PW n k s g p C) :
    PW n k s (fun q => (f q, g q)) p (max B C) := by
  obtain ⟨_, hd, e, he⟩ := h.fill
  obtain ⟨_, hd', e', he'⟩ := h'.fill
  exact ⟨h.cd.prodMk h'.cd, _, hd.prod hd', by rw [e, e'], he.prodMk he'⟩

lemma smul {f : P → ℝ} (h : PW n k s f p B) (h' : PW n k s g p C) :
    PW n k s (fun q => f q • g q) p (2 ^ k * B * C) := by
  obtain ⟨_, hd, e, he⟩ := h.fill
  obtain ⟨_, hd', e', he'⟩ := h'.fill
  exact ⟨h.cd.smul h'.cd, _, hd.smul hd', by rw [e, e'], he.smul he'⟩

lemma fst {f : P → E × X} (h : PW n k s f p B) :
    PW n k s (fun q => (f q).1) p B := by
  obtain ⟨_, hd, e, he⟩ := h.fill
  exact ⟨h.cd.fst, _, hd.fst, by rw [e],
    he.mono fun q hq => by dsimp only; rw [hq]⟩

lemma snd {f : P → E × X} (h : PW n k s f p B) :
    PW n k s (fun q => (f q).2) p B := by
  obtain ⟨_, hd, e, he⟩ := h.fill
  exact ⟨h.cd.snd, _, hd.snd, by rw [e],
    he.mono fun q hq => by dsimp only; rw [hq]⟩

lemma scale (h : PW n k s f p B) (a : ℝ) :
    PW n k s (fun q => a • f q) p (|a| * B) := by
  obtain ⟨_, hd, e, he⟩ := h.fill
  exact ⟨contDiffAt_const.smul h.cd, _, hd.scale a, by rw [e],
    he.mono fun q hq => by dsimp only; rw [hq]⟩

lemma post (h : PW n k s f p B) (L : E →L[ℝ] X) :
    PW n k s (fun q => L (f q)) p (‖L‖ * B) := by
  obtain ⟨_, hd, e, he⟩ := h.fill
  exact ⟨L.contDiff.contDiffAt.comp _ h.cd, _, hd.post L, by rw [e],
    he.mono fun q hq => by dsimp only; rw [hq]⟩

lemma mul {f g : P → ℝ} (h : PW n k s f p B) (h' : PW n k s g p C) :
    PW n k s (fun q => f q * g q) p (2 ^ k * B * C) := h.smul h'

lemma comp {g : E → X} (h : PW n k s f p B) (h' : Stamp k g (f p) C) :
    PW n k s (fun q => g (f q)) p (k.factorial * C * (max 1 B)^k) := by
  obtain ⟨_, hd, e, he⟩ := h.fill
  refine ⟨(Stamp.pw (s := univ) h').cd.comp _ h.cd, ?_⟩
  rw [e] at h'
  exact ⟨_, h'.comp hd, by rw [e], he.fun_comp g⟩

lemma pre {t : Set X} {x : X} (L : X →L[ℝ] P) (hl : ‖L‖ ≤ 1) (ht : MapsTo L t s)
    (h : PW n k s f (L x) B) : PW n k t (fun y => f (L y)) x B := by
  obtain ⟨_, hd, e, he⟩ := h.fill
  exact ⟨h.cd.comp _ L.contDiff.contDiffAt, _, hd.pre_small L hl, e,
    he.comp_tendsto (L.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin ht)⟩

lemma diff (h : PW (n+1) k s f p B) : DifferentiableAt ℝ f p :=
  h.cd.differentiableAt (by norm_cast)

private lemma deq (hs : UniqueDiffOn ℝ s) (hd : ContDiffAt ℝ 1 f p) :
    fderiv ℝ f =ᶠ[𝓝[s] p] fderivWithin ℝ f s := by
  filter_upwards [(hd.eventually (by simp)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with q hq hm
  exact (fderivWithin_eq_fderiv (hs q hm) (hq.differentiableAt one_ne_zero)).symm

lemma d (h : PW (n+1) (k+1) s f p B) (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) :
    PW n k s (fderiv ℝ f) p B := by
  obtain ⟨g, hd, _, he⟩ := h.fill
  have e : fderiv ℝ f =ᶠ[𝓝[s] p] fderiv ℝ g :=
    (deq hs (h.cd.of_le (by norm_cast; omega))).trans <|
      he.fderivWithin.trans (deq hs (hd.cd.of_le (by simp))).symm
  exact ⟨h.cd.fderiv_right (by simp), _, hd.d, e.self_of_nhdsWithin hp, e⟩

end PW

/-- One-sided germ condition for a function of two variables, with
sides containing the entire fiber. -/
def Wing (n k : ℕ) (F : X × P → E) (x : X) (B : ℝ) : Prop :=
  ∀ p, ∃ t, UniqueDiffOn ℝ t ∧ (∀ q : P, (x, q) ∈ t) ∧ PW n k t F (x, p) B

namespace Wing

variable {F : X × P → E} {x y : X}

lemma slice (h : Wing n k F x B) (p : P) : Stamp k (fun q => F (x, q)) p B := by
  obtain ⟨_, _, ht, hp⟩ := h p
  obtain ⟨_, hd, _, he⟩ := hp.fill
  exact hd.right.congr (he.comp_tendsto (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.prodMk_nhds tendsto_id, Eventually.of_forall ht⟩))

lemma diff (h : Wing (n+1) k F x B) (p : P) : DifferentiableAt ℝ F (x, p) := by
  obtain ⟨_, _, _, hp⟩ := h p
  exact hp.diff

lemma d (h : Wing (n+1) (k+1) F x B) : Wing n k (fderiv ℝ F) x B := by
  intro p
  obtain ⟨_, hu, ht, hp⟩ := h p
  exact ⟨_, hu, ht, hp.d hu (ht _)⟩

lemma has (h : Wing (n+1) k F x B) (p : P) :
    HasFDerivAt (fun z => F (z, p)) ((fderiv ℝ F (x, p)).comp (inl ℝ X P)) x :=
  (h.diff p).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p _))

lemma lip (h : ∀ z ∈ segment ℝ x y, Wing (n+1) (k+1) F z B) (p : P) :
    Stamp k (fun q => F (y, q) - F (x, q)) p (B * ‖y-x‖) := by
  have hx := left_mem_segment ℝ x y
  have hy := right_mem_segment ℝ x y
  exact stamp_increment (convex_segment ..) hx hy
    (F := fun z q => F (z, q))
    (fun q => ((h _ hy).slice q).cd.sub ((h _ hx).slice q).cd)
    (fun z hz => (h z hz).has) (fun z hz => (h z hz).d.slice) p

lemma quad (h : ∀ z ∈ segment ℝ x y, Wing 2 (k+2) F z B) (p : P) :
    Stamp k (fun q => F (y, q) - F (x, q) - fderiv ℝ F (x, q) (y-x, 0)) p (B * ‖y-x‖^2) := by
  have hx := left_mem_segment ℝ x y
  have hy := right_mem_segment ℝ x y
  have hs := convex_segment x y (𝕜 := ℝ)
  let R z q := F (z, q) - fderiv ℝ F (x, q) (inl ℝ X P z)
  have he (z : X) q : R z q - R x q = F (z, q) - F (x, q) - fderiv ℝ F (x, q) (z-x, 0) := by
    rw [show (z-x, (0:P)) = inl ℝ X P (z-x) from rfl, map_sub, map_sub]
    exact sub_sub_sub_comm ..
  rw [← funext (he y), sq, ← mul_assoc]
  refine stamp_increment hs hx hy (g := fun z q => fderiv ℝ F (z, q) - fderiv ℝ F (x, q))
    ?_ (fun z hz q => ?_) (fun z hz q => ?_) p
  · rw [funext (he y)]
    exact fun q => (lip h q).cd.sub ((((h _ hx).d.slice q).eval (y-x, 0)).cd)
  · exact ((h z hz).has q).sub ((fderiv ℝ F (x, q)).comp (inl ℝ X P)).hasFDerivAt
  · exact (lip (fun w hw => (h w (hs.segment_subset hx hz hw)).d) q).mono <|
      mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) ((h _ hx).slice p).nonneg

lemma lip' (hx : Wing (n+1) (k+1) F x B) (hy : Wing (n+1) (k+1) F y B)
    (h : ‖y-x‖ < 1/8 → ∀ z ∈ segment ℝ x y, Wing (n+1) (k+1) F z B) (p : P) :
    Stamp k (fun q => F (y, q) - F (x, q)) p (16 * B * ‖y-x‖) := by
  rcases lt_or_ge ‖y-x‖ (1/8) with hl | hl
  · exact (lip (h hl) p).mono (by tropic [(hx.slice p).nonneg])
  · exact (((hy.slice p).sub (hx.slice p)).lower (Nat.le_succ _)).mono
      (by tropic [hl, (hx.slice p).nonneg])

lemma quad' (hx : Wing 2 (k+2) F x B) (hy : Wing 2 (k+2) F y B)
    (h : ‖y-x‖ < 1/8 → ∀ z ∈ segment ℝ x y, Wing 2 (k+2) F z B) (p : P) :
    Stamp k (fun q => F (y, q) - F (x, q) - fderiv ℝ F (x, q) (y-x, 0)) p
      (256 * B * ‖y-x‖^2) := by
  rcases lt_or_ge ‖y-x‖ (1/8) with hl | hl
  · exact (quad (h hl) p).mono (by tropic [(hx.slice p).nonneg])
  · have h1 := (lip' hx hy h p).sub ((hx.d.slice p).eval (y-x, 0))
    exact (h1.lower (Nat.le_succ _)).mono (by
      simp only [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      tropic [hl, (hx.slice p).nonneg])

end Wing
end

/-! ## Application on our sphere -/

open Micro RM Lamp Cups
open WGeo.Ray (height EarlyMark)
open WGeo.Yard (time)
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

abbrev Panel := Matrix WaveIx WaveIx ℂ
abbrev Room := ℝ × V 4
abbrev Desk := Room × V 3

lemma chart_cd (s : SPatch) : ContDiff ℝ ∞ (fun x => (s.pt x).1) := by
  let f (x : V 3) := sph.param s.plus ((16 : ℝ) • x)
  have h : ContDiff ℝ ∞ f :=
    (sph.contDiff_param ..).comp (contDiff_const.fun_smul contDiff_id)
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_pi.mp h 0
  · exact contDiff_pi.mp h 1
  · exact contDiff_pi.mp h 3
  · exact contDiff_pi.mp h 2

lemma close_pole (q : S3) : ∃ a, ‖q.1 - (pole a).1‖ ≤ 4 * ‖imQ q.1‖ := by
  obtain ⟨a, e⟩ : ∃ a, |reQ q.1| • (pole a).1 = packQ 0 (reQ q.1) := by
    have h : reQ q.1 • (pole false).1 = packQ 0 (reQ q.1) := by
      change _ • packQ 0 1 = _
      rw [← packQ_smul, smul_zero, mul_one]
    rcases le_total 0 (reQ q.1) with hq | hq
    · exact ⟨false, (abs_of_nonneg hq).symm ▸ h⟩
    · refine ⟨true, ?_⟩
      change _ • -(pole false).1 = _
      rwa [abs_of_nonpos hq, neg_smul, smul_neg, neg_neg]
  refine ⟨a, (norm_le_rad _).trans ((rad_tri _ (|reQ q.1| • (pole a).1) _).trans ?_)⟩
  have es : rad (q.1 - |reQ q.1| • (pole a).1) = rad (imQ q.1) := by
    rw [e]
    nth_rw 1 [← packQ_imQ_reQ q.1]
    rw [sub_eq_add_neg, ← packQ_neg, ← packQ_add, neg_zero, add_zero,
      add_neg_cancel, rad, dot_packQ, zero_mul, add_zero]
    rfl
  have h := abs_rad_sub_rad_le q.1 (|reQ q.1| • (pole a).1)
  rw [sph, rad_smul, sph, mul_one, abs_abs, es, abs_sub_comm] at h
  have em := sub_smul (|reQ q.1|) 1 (pole a).1
  rw [one_smul] at em
  rw [es, ← em, rad_smul, sph, mul_one]
  toll [h]

variable [Request] [Design]

class Pages [Moment] : Prop where
  estimate (s : SPatch) (x : V 3) (hx : x ∈ Metric.closedBall 0 (1/8)) :
    Stamp K (fun z => (s.pt z).1) x height

lemma ev_pages [Scene] [Sparse] : Ev Pages := by
  have e (s : SPatch) := compact_stamp (isCompact_closedBall 0 (1/8))
    (fun _ _ => (chart_cd s).contDiffAt)
  filter_upwards [e ⟨false⟩, e ⟨true⟩] with _ hf ht
  exact ⟨fun | ⟨false⟩ => hf | ⟨true⟩ => ht⟩

section
open scoped RealArith

variable [Moment] [Tempo]

lemma hours_day [Bright] {t : ℝ} (ht : t ∈ hours) : Day t := by
  obtain ⟨hl, hu⟩ := ht
  rw [noon, ← mul_div_assoc] at hu
  exact ⟨by rarith [hl], by rarith [(le_div_iff₀ Bright.slow.1).mp hu, Bright.period]⟩

/-- Real pointwise criterion at the frequency under consideration.

`m` is a matrix symbol, `d` its time derivative. `F` is its extension to
Euclidean base variables. `C` already includes a frequency factor if thick.
-/
structure Shining (m d : ℝ → S3 → V 3 → Panel) (F : Desk → Panel)
    (thick : Bool) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  eq (t : ℝ) (x : S3) (ξ) : m t x ξ = F ((t, x.1), ξ)
  deq (t : ℝ) (ht : t ∈ hours) (x : S3) (ξ) :
    d t x ξ = fderiv ℝ F ((t, x.1), ξ) ((1, 0), 0)
  regular (z : Room) (ht : Lit z.1) (hx : rad z.2 ∈ Icc (1/2) 2) :
    Wing 2 K F z (C / bill 2)
  gain (h : thick = true) (j : ℤ) (hj : EarlyMark j) (ht : Lit (time j)) (a : Bool) (ξ) :
    Stamp K (m (time j) (pole a)) ξ (C / bill 2 * A)

namespace Shining

variable {m d : ℝ → S3 → V 3 → Panel} {F : Desk → Panel} {thick : Bool} {C : ℝ}
  (h : Shining m d F thick C) {t s : ℝ}
include h

private lemma wing0 (z : Room) (ht : Lit z.1) (hx : rad z.2 ∈ Icc (1/2) 2) :
    Wing 2 (16384+2) F z (C / bill 2) := by
  intro ξ
  obtain ⟨_, hu, hm, hp⟩ := h.regular z ht hx ξ
  exact ⟨_, hu, hm, hp.lower (by rw [K_eq]; decide)⟩

private lemma wing (ht : Lit t) (x : S3) :
    Wing 2 (16384+2) F (t, x.1) (C / bill 2) :=
  h.wing0 _ ht (by norm_num [sph])

variable [Bright]

private lemma inside (hs : s ∈ hours) (x y : S3) (hl : ‖(s, y.1) - (t, x.1)‖ < 1/8)
    (z : Room) (hz : z ∈ segment ℝ (t, x.1) (s, y.1)) :
    Wing 2 (16384+2) F z (C / bill 2) := by
  rw [segment_symm] at hz
  rw [norm_sub_rev] at hl
  have hw := (norm_sub_le_of_mem_segment hz).trans hl.le
  change max (|z.1 - s|) ‖z.2-y.1‖ ≤ _ at hw
  obtain ⟨ht, hx⟩ := max_le_iff.mp hw
  refine h.wing0 z ((hours_day hs).light_near (ht.trans (by norm_num))) ?_
  obtain ⟨ha, hb⟩ := abs_le.mp (abs_rad_sub_rad_le z.2 y.1)
  exact ⟨by rarith [ha, sph y, (Toll.charge4 (z.2-y.1)).2, hx],
    by rarith [hb, sph y, (Toll.charge4 (z.2-y.1)).2, hx]⟩

private lemma shift (ht : Lit t) (hs : s ∈ hours) (x y : S3) (ξ) :
    Stamp 16384 (fun p => m s y p - m t x p) ξ
      (16 * (C / bill 2) * ‖(s, y.1) - (t, x.1)‖) := by
  rw [funext (h.eq s y), funext (h.eq t x)]
  exact (Wing.lip' (h.wing ht x) (h.wing (hours_day hs).light y)
    (h.inside hs x y) ξ).lower (Nat.le_succ _)

private lemma remainder (ht : t ∈ hours) (hs : s ∈ hours) (x y : S3) (ξ) :
    Stamp 16384 (fun p => m s y p - m t x p -
      fderiv ℝ F ((t, x.1), p) ((s, y.1)-(t, x.1), 0)) ξ
        (256 * (C / bill 2) * ‖(s, y.1)-(t, x.1)‖^2) := by
  rw [funext (h.eq s y), funext (h.eq t x)]
  exact Wing.quad' (h.wing (hours_day ht).light x) (h.wing (hours_day hs).light y)
    (h.inside hs x y) ξ

lemma value (ht : t ∈ hours) (x : S3) (ξ) :
    Stamp 16384 (m t x) ξ (C / bill 1) := by
  rw [funext (h.eq t x)]
  exact (((h.wing (hours_day ht).light x).slice ξ).lower (Nat.le_add_right ..)).mono
    (by toll [h.nonneg])

lemma lip (ht : t ∈ hours) (x y : S3) (ξ) :
    Stamp 16384 (m t x - m t y) ξ (C * 1 * dist x y / bill 1) := by
  refine (h.shift (hours_day ht).light ht y x ξ).mono ?_
  change _ ≤ C * 1 * ‖x.1-y.1‖ / bill 1
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  toll [h.nonneg]

lemma value' (ht : t ∈ hours) (x : S3) (ξ) :
    Stamp 16384 (d t x) ξ (C / bill 1) := by
  rw [funext (h.deq t ht x)]
  refine ((((h.wing (hours_day ht).light x).d.slice ξ).lower
    (Nat.le_succ _)).eval _).mono ?_
  norm_num [Prod.norm_mk]; toll [h.nonneg]

lemma lip' (ht : t ∈ hours) (hs : s ∈ hours) (x y : S3) (ξ) :
    Stamp 16384 (d s y - d t x) ξ (C * ‖(s, y.1) - (t, x.1)‖ / bill 1) := by
  rw [funext (h.deq s hs y), funext (h.deq t ht x)]
  refine ((Wing.lip' (h.wing (hours_day ht).light x).d (h.wing (hours_day hs).light y).d
    (fun hl z hz => (h.inside hs x y hl z hz).d) ξ).eval ((1, 0), 0)).mono ?_
  rw [show ‖(((1, 0), 0) : Desk)‖ = 1 by simp [Prod.norm_mk]]
  toll [h.nonneg]

lemma time_quad (ht : t ∈ hours) (hs : s ∈ hours) (x : S3) (ξ) :
    Stamp 16384 (m s x - m t x - (s-t) • d t x) ξ (C * (s-t)^2 / bill 1) := by
  refine Stamp.mono ((h.remainder ht hs x x ξ).congr (Eventually.of_forall fun p => ?_)) ?_
  · simp only [Pi.sub_apply, Pi.smul_apply, h.deq t ht x, ← map_smul]
    simp
  · simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    rw [Real.norm_eq_abs, ← sq_abs (s-t)]
    toll [h.nonneg]

lemma near (hth : thick = true) (ht : t ∈ hours) (x : S3) (ξ) :
    Stamp 16384 (m t x) ξ (C * (A + |Real.sin t| + ‖imQ x.1‖) / bill 1) := by
  obtain ⟨a, ha⟩ := close_pole x
  obtain ⟨j, hj, hg⟩ := (hours_day ht).light.nearest
  have he : |t - time j| ≤ 2 := by rarith [hg, Real.pi_le_four]
  have hl := (hours_day ht).light_of_le (s := time j)
    (by rarith [early_nonneg hj]) (by rarith [(abs_le.mp he).1])
  have h1 := h.shift hl ht (pole a) x ξ
  have h2 := (h.gain hth j hj hl a ξ).lower (j := 16384) (by rw [K_eq]; decide)
  have h3 := h1.add h2
  simp only [sub_add_cancel, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs] at h3
  exact h3.mono (by toll [h.nonneg, ha, gap_floor he])

lemma chart_diff (ht : t ∈ hours) (a : SPatch) (x : V 3) (ξ) :
    DifferentiableAt ℝ (fun z => m t (a.pt z) ξ) x ∧
      ∀ u, fderiv ℝ (fun z => m t (a.pt z) ξ) x u =
        fderiv ℝ F ((t, (a.pt x).1), ξ) ((0, fderiv ℝ (fun z => (a.pt z).1) x u), 0) := by
  simp only [h.eq]
  have hd := ((h.wing (hours_day ht).light (a.pt x)).diff ξ).hasFDerivAt.comp x
    (((hasFDerivAt_const t _).prodMk
      ((chart_cd a).differentiable (by simp) x).hasFDerivAt).prodMk
        (hasFDerivAt_const ξ _))
  exact ⟨hd.differentiableAt, fun u => congrArg (fun L => L u) hd.fderiv⟩

lemma chart_quad [Pages] (ht : t ∈ hours) (a : SPatch) (x y : V 3)
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) (ξ) :
    Stamp 16384 (fun p => m t (a.pt y) p - m t (a.pt x) p -
      fderiv ℝ (fun z => m t (a.pt z) p) x (y-x)) ξ
        (C * 1^2 * ‖y-x‖^2 / bill 1) := by
  rw [← mem_closedBall_zero_iff] at hx hy
  let dx : Desk := ((t, (a.pt y).1)-(t, (a.pt x).1), 0)
  let d0 : Desk := ((0, fderiv ℝ (fun z => (a.pt z).1) x (y-x)), 0)
  have h1 := h.remainder ht ht (a.pt x) (a.pt y) ξ
  have h2 := (((h.wing (hours_day ht).light (a.pt x)).d.slice ξ).lower
    (Nat.le_succ _)).eval (dx-d0)
  refine ((h1.add h2).congr (Eventually.of_forall fun p => ?_)).mono ?_
  · dsimp only
    rw [(h.chart_diff ht a x p).2, map_sub _ dx d0, sub_add_sub_cancel]
  · have hl := stamp_mvt (by rw [K_eq]; decide) (convex_closedBall ..)
      (Pages.estimate a) hx hy
    have he := (quadratic_bound (convex_closedBall ..)
      (fun z hz => (Pages.estimate a z hz).two) hx hy).2
    simp only [dx, d0, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
    toll [hl, he, h.nonneg]

end Shining

private lemma decay [Bright] {f : V 3 → Panel} {B : ℝ}
    (hf : ∀ p, Stamp 16384 f p (B / bill 1)) (hz : ∀ p, height < ‖p‖ → f p = 0)
    (p : V 3) : Stamp 16384 f p (B / (1+‖p‖)^16384) := by
  have hB : 0 ≤ B := by simpa using (le_div_iff₀ (by toll [])).mp (hf p).nonneg
  rcases le_or_gt ‖p‖ height with h | h
  · exact (hf p).mono (by toll [h, hB])
  · exact ((Stamp.const 0).mono (by rw [norm_zero]; positivity)).congr
      ((continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono hz)

end

variable [Scene] [Pace]

private lemma fleet_decay {f : Hy (V 3 → Panel)} {B : Hy ℝ}
    (h : Ev (Bright ∧ (∀ p, Stamp 16384 f p (B / bill 1)) ∧ (∀ p, height < ‖p‖ → f p = 0))) :
    Fleet .base B 16384 f := by
  intro ξ
  refine JetAt.of_bound (.refl _) ?_
  filter_upwards [h] with i hi
  obtain ⟨hb, hf, hz⟩ := hi
  exact ⟨(hf ξ).finite, (decay hf hz ξ).bound⟩

/-- The real criterion yields the required annular estimates. -/
theorem focused [Sparse] {a da : Hy (ℝ → Mark)} {p : Hy ℝ} {χ : ℝ → ℝ}
    {thick : Bool} {r : ℝ} (hz : Ev (∀ ξ : V 3, height < ‖ξ‖ → χ (rad ξ) = 0))
    (h : Ev (Bright ∧ ∃ F, Shining (fun t => focus χ (a t) p)
      (fun t => focus χ (da t) p) F thick (cost thick r p))) :
    Focused thick r a da p χ where
  profile t ht := by
    constructor
    · intro x
      apply fleet_decay
      filter_upwards [hz, h, ht] with _ hz ⟨hb, _, hs⟩ ht
      exact ⟨hb, hs.value ht x, fun ξ he => by simp [focus, hz ξ he]⟩
    · intro x y
      apply fleet_decay
      filter_upwards [hz, h, ht] with _ hz ⟨hb, _, hs⟩ ht
      exact ⟨hb, hs.lip ht x y, fun ξ he => by simp [focus, hz ξ he]⟩
    · intro _ s x y hx hy
      apply fleet_decay
      filter_upwards [hz, h, ht, hx, hy, ev_pages] with _ hz ⟨hb, _, hs⟩ ht hx hy hp
      exact ⟨hb, hs.chart_quad ht s x y hx hy, fun ξ he => by simp [focus, hz ξ he]⟩
    · intro _
      filter_upwards [h, ht] with _ ⟨hb, _, hs⟩ ht s x _ ξ
      exact (hs.chart_diff ht s x ξ).1
  profile' t ht := by
    constructor
    · intro x
      apply fleet_decay
      filter_upwards [hz, h, ht] with _ hz ⟨hb, _, hs⟩ ht
      exact ⟨hb, hs.value' ht x, fun ξ he => by simp [focus, hz ξ he]⟩
    · intro x y
      apply fleet_decay
      filter_upwards [hz, h, ht] with _ hz ⟨hb, _, hs⟩ ht
      refine ⟨hb, fun ξ => (hs.lip' ht ht y x ξ).mono ?_, fun ξ he => by simp [focus, hz ξ he]⟩
      simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
        max_eq_right (norm_nonneg _), mul_one]
      exact le_rfl
    · intro hk; omega
    · intro hk; omega
  time t s ht hs x := by
    apply fleet_decay
    filter_upwards [hz, h, ht, hs] with _ hz ⟨hb, _, hq⟩ ht hs
    exact ⟨hb, hq.time_quad ht hs x, fun ξ he => by simp [focus, hz ξ he]⟩
  time' t s ht hs x := by
    apply fleet_decay
    filter_upwards [hz, h, ht, hs] with _ hz ⟨hb, _, hq⟩ ht hs
    refine ⟨hb, fun ξ => (hq.lip' ht hs x x ξ).mono ?_, fun ξ he => by simp [focus, hz ξ he]⟩
    simp [Prod.norm_mk]
  near hh t ht x := by
    apply fleet_decay
    filter_upwards [hz, h, ht] with _ hz ⟨hb, _, hs⟩ ht
    exact ⟨hb, hs.near hh ht x, fun ξ he => by simp [focus, hz ξ he]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic
