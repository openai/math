module

public import OAI.MathematicalPhysics.NewtonianGravity.HolBound.Holomorphic
import OAI.MathematicalPhysics.NewtonianGravity.Extension
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Real analytic bounds

Calculus of `ABound r f x M`, analytic with bound on extension. The extension witnessing the
estimate is the canonical `Cplx.extend` by definition; thanks to `extend_eqOn_ball`,
we can work with *any* analytic extension on the open ball. Thus the estimates from
`Holomorphic` transfer immediately, with linear maps extended to complexifications.

Of particular use:
* `norm_fderiv_le`, `cScaled`: control all orders by a single sup bound;
* `comp`: compose if the first factor varies by no more than the radius for the second;
* `exists_aBound_compact`: uniform constants near a compact set;
* `fixed`, `fixed_sub`: exact and a posteriori analytic fixed-point estimates.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E F G H ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f f' : E → F} {x y : E} {r s M N : ℝ}

namespace ABound

open Cplx

theorem extend (h : ABound r f x M) :
    HolBound r (Cplx.extend f) (ofReal x) M := h

theorem of_hol {g : Cplx E → Cplx F}
    (h : HolBound r g (ofReal x) M)
    (he : ∀ y ∈ ball x r, g (ofReal y) = ofReal (f y)) :
    ABound r f x M :=
  h.congr (extend_eqOn_ball h.analytic he)

/-- Converse to `of_hol`: given the bound and any analytic extension on the ball,
the extension satisfies the bound. -/
theorem hol {g : Cplx E → Cplx F}
    (h : ABound r f x M)
    (ha : AnalyticOnNhd ℂ g (ball (ofReal x) r))
    (he : ∀ y ∈ ball x r, g (ofReal y) = ofReal (f y)) :
    HolBound r g (ofReal x) M :=
  h.extend.congr (extend_eqOn_ball ha he).symm

theorem of_pos (h : 0 < r → ABound r f x M) : ABound r f x M :=
  HolBound.of_pos h

theorem analytic (h : ABound r f x M) :
    AnalyticOnNhd ℝ f (ball x r) :=
  analyticOnNhd_of_extend h.extend.analytic

theorem bound (h : ABound r f x M) :
    ∀ y ∈ ball x r, ‖f y‖ ≤ M := by
  intro y hy
  simpa only [extend_ofReal, norm_ofReal] using h.extend.bound _ (ofReal_mem_ball.mpr hy)

theorem mono (h : ABound r f x M) (hM : M ≤ N) : ABound r f x N :=
  h.extend.mono hM

theorem shrink (h : ABound r f x M) (hs : s ≤ r) : ABound s f x M :=
  h.extend.shrink hs

theorem move (h : ABound r f x M) (hs : dist y x + s ≤ r) : ABound s f y M :=
  h.extend.move (by rwa [dist_ofReal])

theorem congr (h : ABound r f x M) (he : EqOn f' f (ball x r)) :
    ABound r f' x M :=
  of_hol h.extend (fun _ hy => by rw [he hy, extend_ofReal])

theorem norm_le (h : ABound r f x M) (hr : 0 < r) : ‖f x‖ ≤ M :=
  h.bound x (mem_ball_self hr)

theorem nonneg (h : ABound r f x M) (hr : 0 < r) : 0 ≤ M :=
  h.extend.nonneg hr

theorem contDiffAt (h : ABound r f x M) (hr : 0 < r) {k : ℕ∞ω} : ContDiffAt ℝ k f x :=
  (h.analytic.contDiffOn isOpen_ball.uniqueDiffOn).contDiffAt (ball_mem_nhds _ hr)

theorem analyticAt (h : ABound r f x M) (hr : 0 < r) : AnalyticAt ℝ f x :=
  h.analytic x (mem_ball_self hr)

/-! ### Algebra -/

theorem const (c : F) : ABound r (fun _ => c) x ‖c‖ :=
  of_hol ((HolBound.const (ofReal c)).mono (norm_ofReal c).le) (fun _ _ => rfl)

theorem zero : ABound r (fun _ => (0 : F)) x 0 :=
  of_hol HolBound.zero (fun _ _ => rfl)

theorem add (h : ABound r f x M) (h' : ABound r f' x N) :
    ABound r (fun y => f y + f' y) x (M + N) :=
  of_hol (h.extend.add h'.extend) (fun _ _ => by rw [ofReal_add, extend_ofReal, extend_ofReal])

theorem neg (h : ABound r f x M) :
    ABound r (fun y => -f y) x M :=
  of_hol h.extend.neg (fun _ _ => by rw [ofReal_neg, extend_ofReal])

theorem sub (h : ABound r f x M) (h' : ABound r f' x N) :
    ABound r (fun y => f y - f' y) x (M + N) :=
  of_hol (h.extend.sub h'.extend) (fun _ _ => by rw [ofReal_sub, extend_ofReal, extend_ofReal])

theorem sum {S : Finset ι} {f : ι → E → F} {M : ι → ℝ}
    (h : ∀ i ∈ S, ABound r (f i) x (M i)) :
    ABound r (fun y => ∑ i ∈ S, f i y) x (∑ i ∈ S, M i) := by
  refine of_hol (HolBound.sum fun i hi => (h i hi).extend) (fun _ _ => ?_)
  simp only [extend_ofReal]
  exact (map_sum ofRealL _ _).symm

theorem tsum [CompleteSpace F] {f : ι → E → F} {x : E} {M : ι → ℝ} {L : ℝ}
    (hs : HasSum M L) (h : ∀ i, ABound r (f i) x (M i)) :
    ABound r (fun y => ∑' i, f i y) x L := by
  refine of_hol (HolBound.tsum hs fun i => (h i).extend) (fun y hy => ?_)
  have hsum : Summable (fun i => f i y) :=
    hs.summable.of_norm_bounded fun i => (h i).bound y hy
  simp only [extend_ofReal]
  exact (ofRealL.map_tsum hsum).symm

theorem clm (A : F →L[ℝ] G) (h : ABound r f x M) :
    ABound r (fun y => A (f y)) x (‖A‖ * M) := by
  rw [← Cplx.map.norm_map A]
  exact of_hol (h.extend.clm (Cplx.map A)) (fun _ _ => by rw [extend_ofReal, map_ofReal])

theorem clm_apply {A : E → F →L[ℝ] G}
    (h : ABound r A x M) (h' : ABound r f x N) :
    ABound r (fun y => A y (f y)) x (2 * M * N) := by
  have ha : HolBound r (fun z => clmEquiv (Cplx.extend A z)) (ofReal x) (2 * M) :=
    ⟨(h.extend.clm clmEquiv.toContinuousLinearMap).analytic, fun z hz =>
      (norm_clmEquiv_le _).trans (mul_le_mul_of_nonneg_left (h.extend.bound z hz) (by norm_num))⟩
  refine of_hol (ha.clm_apply h'.extend) (fun _ _ => ?_)
  rw [extend_ofReal, extend_ofReal, clmEquiv_ofReal, map_ofReal]

theorem bilin {g : E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (h : ABound r f x M) (h' : ABound r g x N) :
    ABound r (fun y => B (f y) (g y)) x (2 * ‖B‖ * M * N) := by
  rw [mul_assoc 2]
  exact (h.clm B).clm_apply h'

theorem smul {g : E → ℝ} (h : ABound r g x M) (h' : ABound r f x N) :
    ABound r (fun y => g y • f y) x (M * N) := by
  refine of_hol ((h.extend.iso realEquiv).smul h'.extend) (fun _ _ => ?_)
  rw [extend_ofReal, extend_ofReal, realEquiv_ofReal, Complex.coe_smul, ofReal_smul]

theorem mul {f g : E → ℝ} (h : ABound r f x M) (h' : ABound r g x N) :
    ABound r (fun y => f y * g y) x (M * N) :=
  h.smul h'

theorem pow {f : E → ℝ} (h : ABound r f x M) (n : ℕ) :
    ABound r (fun y => f y ^ n) x (M ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, norm_one] using (const (x := x) (r := r) (1 : ℝ))
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem prodMk {g : E → G} (h : ABound r f x M) (h' : ABound r g x N) :
    ABound r (fun y => (f y, g y)) x (max M N) := by
  refine of_hol ((h.extend.prodMk h'.extend).iso prodEquiv.symm) (fun _ _ => ?_)
  rw [extend_ofReal, extend_ofReal, prodEquiv_symm_ofReal]

theorem fst {f : E → F × G} (h : ABound r f x M) :
    ABound r (fun y => (f y).1) x M :=
  of_hol (h.extend.iso prodEquiv).fst (fun _ _ => by rw [extend_ofReal]; rfl)

theorem snd {f : E → F × G} (h : ABound r f x M) :
    ABound r (fun y => (f y).2) x M :=
  of_hol (h.extend.iso prodEquiv).snd (fun _ _ => by rw [extend_ofReal]; rfl)

section
variable {V : ι → Type*} [Fintype ι]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {f : E → (i : ι) → V i}

theorem pi (hM : 0 ≤ M) (h : ∀ i, ABound r (fun y => f y i) x M) :
    ABound r f x M := by
  have hg : HolBound r (fun z i => Cplx.extend (fun y => f y i) z) (ofReal x) M :=
    .pi hM fun i => (h i).extend
  refine of_hol (hg.iso (piEquiv V).symm) (fun _ _ => ?_)
  simp only [extend_ofReal]
  rfl

theorem apply (h : ABound r f x M) (i : ι) :
    ABound r (fun y => f y i) x M :=
  of_hol ((h.extend.iso (piEquiv V)).apply i) (fun _ _ => by rw [extend_ofReal]; rfl)

end

protected theorem id : ABound r (fun y => y) x (‖x‖ + r) := by
  rw [← norm_ofReal x]
  exact of_hol HolBound.id (fun _ _ => rfl)

theorem sub_center : ABound r (fun y => y - x) x r :=
  of_hol HolBound.sub_center (fun _ _ => (ofReal_sub ..).symm)

/-! ### Cauchy and Schwarz -/

theorem norm_fderiv_le (h : ABound r f x M) (hr : 0 < r) :
    ‖fderiv ℝ f x‖ ≤ M / r := by
  have hd := h.extend.norm_fderiv_le hr
  rwa [fderiv_extend_ofReal (h.extend.analyticAt hr).differentiableAt, Cplx.map.norm_map] at hd

protected theorem fderiv (h : ABound r f x M) (hs : s < r) :
    ABound s (fderiv ℝ f) x (M / (r - s)) := by
  have ha := (h.extend.shrink hs.le).analytic
  refine ⟨analyticOnNhd_extend_fderiv ha, fun z hz => ?_⟩
  rw [extend_fderiv ha hz]
  exact (norm_clmEquiv_symm_le _).trans ((h.extend.fderiv hs).bound z hz)

theorem norm_iteratedFDeriv_le (h : ABound r f x M) (hr : 0 < r) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (n / r) ^ n * M :=
  (norm_iteratedFDeriv_extend_ofReal (h.extend.contDiffAt hr)).trans
    (h.extend.norm_iteratedFDeriv_le hr n)

theorem cScaled (h : ABound r f x M) (hr : 0 < r)
    (k : ℕ) : CScaled k r f x ((k : ℝ) ^ k * M) := by
  refine ⟨h.contDiffAt hr, fun j hj => ?_⟩
  rw [abs_of_pos hr]
  refine le_trans ?_ (h.extend.bound_iterated_scaled hr hj)
  exact mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_extend_ofReal (h.extend.contDiffAt hr))
    (by positivity)

theorem schwarz (h : ABound r f x M) (hx : f x = 0) (hy : y ∈ ball x r) :
    ‖f y‖ ≤ M * dist y x / r := by
  simpa only [extend_ofReal, norm_ofReal, dist_ofReal] using
    h.extend.schwarz (by rw [extend_ofReal, hx]; rfl) (ofReal_mem_ball.mpr hy)

theorem schwarz_bound (h : ABound r f x M) (hx : f x = 0) (hs : s ≤ r) :
    ABound s f x (M * s / r) :=
  h.extend.schwarz_bound (by rw [extend_ofReal, hx]; rfl) hs

theorem variation (h : ABound r f x M) (hs : s ≤ r) :
    ABound s (fun y => f y - f x) x (2 * M * s / r) :=
  of_hol (h.extend.variation hs) (fun _ _ => by rw [extend_ofReal, extend_ofReal, ofReal_sub])

theorem lip (h : ABound r f x M) (hs : s < r)
    {z : E} (hy : y ∈ closedBall x s) (hz : z ∈ closedBall x s) :
    dist (f y) (f z) ≤ M / (r - s) * dist y z := by
  have h' := h.extend.lip hs (y := ofReal y) (z := ofReal z)
    (by rwa [mem_closedBall, dist_ofReal]) (by rwa [mem_closedBall, dist_ofReal])
  rwa [extend_ofReal, extend_ofReal, dist_ofReal, dist_ofReal] at h'

/-! ### Composition -/

private theorem addBack {c : F} (h : ABound r (fun y => f y - c) x M) :
    ABound r f x (M + ‖c‖) :=
  (h.add (const c)).congr fun _ _ => (sub_add_cancel ..).symm

/-- Re-express an extension on a product as a function on complexified factors. -/
theorem hol_prod {f : E × F → G} {y : F} (h : ABound r f (x,y) M) :
    ∃ g : Cplx E × Cplx F → Cplx G, HolBound r g (ofReal x, ofReal y) M ∧
      ∀ a b, g (ofReal a, ofReal b) = ofReal (f (a,b)) :=
  ⟨fun z => Cplx.extend f (prodEquiv.symm z),
    HolBound.comp_iso (f := Cplx.extend f) (z := (ofReal x, ofReal y)) prodEquiv.symm h.extend,
    fun _ _ => extend_ofReal _ _⟩

theorem hol_sub_const {c : F} (h : ABound r (fun y => f y - c) x M) :
    HolBound r (fun z => Cplx.extend f z - ofReal c) (ofReal x) M :=
  h.hol (h.addBack.extend.analytic.sub analyticOnNhd_const)
    (fun _ _ => by rw [extend_ofReal, ofReal_sub])

theorem comp_mapsTo {g : F → G} {c : F}
    (hg : ABound s g c N)
    (ha : AnalyticOnNhd ℂ (Cplx.extend f) (ball (ofReal x) r))
    (hm : MapsTo (Cplx.extend f) (ball (ofReal x) r) (ball (ofReal c) s)) :
    ABound r (fun y => g (f y)) x N :=
  of_hol (hg.extend.comp_mapsTo ha hm) (fun _ _ => by rw [extend_ofReal, extend_ofReal])

theorem comp {g : F → G}
    (hg : ABound s g (f x) N)
    (hf : ABound r (fun y => f y - f x) x s)
    (hs : 0 < s) :
    ABound r (fun y => g (f y)) x N := by
  have hg' := hg.extend
  have hf' := hf.hol_sub_const
  rw [← extend_ofReal] at hg' hf'
  exact of_hol (hg'.comp hf' hs) (fun _ _ => by rw [extend_ofReal, extend_ofReal])

theorem comp_lt {g : F → G} {c : F}
    (hg : ABound s g c N)
    (hf : ABound r (fun y => f y - c) x M)
    (hs : M < s) :
    ABound r (fun y => g (f y)) x N :=
  of_hol (hg.extend.comp_lt hf.hol_sub_const hs)
    (fun _ _ => by rw [extend_ofReal, extend_ofReal])

theorem comp_zero {g : F → G}
    (hg : ABound s g 0 N)
    (hf : ABound r f x M)
    (hs : M < s) :
    ABound r (fun y => g (f y)) x N :=
  hg.comp_lt (by simpa only [sub_zero] using hf) hs

theorem translate {c : E} (h : ABound r f (c + x) M) :
    ABound r (fun y => f (c + y)) x M := by
  have h' := h.extend
  rw [ofReal_add] at h'
  exact of_hol h'.translate (fun _ _ => by rw [← ofReal_add, extend_ofReal])

theorem comp_clm {A : G →L[ℝ] E} {z : G} (h : ABound r f (A z) M)
    (hr : 0 < r) (ha : ‖A‖ * s ≤ r) :
    ABound s (fun y => f (A y)) z M := by
  refine h.comp ?_ hr
  exact ((sub_center.clm A).mono ha).congr (fun y _ => (map_sub A y z).symm)

/-- Lipschitz composition estimate using bounds relative to a reference point. -/
theorem comp_sub {g : F → G} {c : F} {ε : ℝ}
    (hg : ABound s g c N)
    (hf : ABound r (fun y => f y - c) x M)
    (hf' : ABound r (fun y => f' y - c) x M)
    (h : ABound r (fun y => f y - f' y) x ε)
    (hs : M < s) :
    ABound r (fun y => g (f y) - g (f' y)) x (N / (s - M) * ε) := by
  have hsub := h.hol (hf.addBack.extend.analytic.sub hf'.addBack.extend.analytic)
    (fun _ _ => by rw [Pi.sub_apply, extend_ofReal, extend_ofReal, ofReal_sub])
  refine of_hol (hg.extend.comp_sub hf.hol_sub_const hf'.hol_sub_const hsub hs) (fun _ _ => ?_)
  rw [extend_ofReal, extend_ofReal, extend_ofReal, extend_ofReal, ofReal_sub]

theorem slice_sub {f : G × E → F} {s t : G} {x : E} {M : ℝ}
    (h : ABound r f (s, x) M) (ht : t ∈ ball s r) :
    ABound r (fun y => f (t, y) - f (s, y)) x (2 * M * dist t s / r) := by
  obtain ⟨g, hg, he⟩ := h.hol_prod
  rw [← dist_ofReal t s]
  exact of_hol (hg.slice_sub (ofReal_mem_ball.mpr ht)) (fun _ _ => by rw [he, he, ofReal_sub])

theorem inv {f : E → ℝ} {c : ℝ}
    (h : ABound r (fun y => f y - c) x M) (hc : M < ‖c‖) :
    ABound r (fun y => (f y)⁻¹) x ((‖c‖ - M)⁻¹) := by
  have hf : HolBound r (fun z => realEquiv (Cplx.extend f z) - (c : ℂ)) (ofReal x) M :=
    (h.hol_sub_const.iso realEquiv).congr (fun _ _ => by simp only [map_sub, realEquiv_ofReal])
  rw [← Complex.norm_real] at hc ⊢
  refine of_hol ((hf.inv hc).iso realEquiv.symm) (fun _ _ => ?_)
  apply realEquiv.injective
  rw [realEquiv.apply_symm_apply, extend_ofReal, realEquiv_ofReal,
    realEquiv_ofReal, Complex.ofReal_inv]

end ABound

/-! ### Existence -/

theorem exists_aBound [CompleteSpace F] (hf : AnalyticAt ℝ f x) :
    ∃ r > 0, ∃ M > 0, ABound r f x M := by
  have ha := AnalyticAt.extend hf
  obtain ⟨M, hM⟩ := exists_gt ‖Cplx.extend f (Cplx.ofReal x)‖
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and
    (ha.continuousAt.norm.eventually (gt_mem_nhds hM)))
  exact ⟨r, hr, M, (norm_nonneg _).trans_lt hM, fun _ hy => (h hy).1, fun _ hy => (h hy).2.le⟩

theorem exists_aBound_compact [CompleteSpace F] {s : Set E}
    (hf : AnalyticOnNhd ℝ f s) (hs : IsCompact s) :
    ∃ r > 0, ∃ M > 0, ∀ x ∈ s, ABound r f x M := by
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, 1, one_pos, fun _ hx => hx.elim⟩
  · exact fun _ _ h ⟨r, hr, M, hM, h₁⟩ => ⟨r, hr, M, hM, fun x hx => h₁ x (h hx)⟩
  · rintro _ _ ⟨r, hr, M, hM, h₁⟩ ⟨s, hs', N, hN, h₂⟩
    refine ⟨min r s, lt_min hr hs', max M N, hM.trans_le (le_max_left ..), ?_⟩
    rintro x (hx|hx)
    · exact ((h₁ x hx).shrink (min_le_left ..)).mono (le_max_left ..)
    · exact ((h₂ x hx).shrink (min_le_right ..)).mono (le_max_right ..)
  · intro x hx
    obtain ⟨r, hr, M, hM, h⟩ := exists_aBound (hf x hx)
    exact ⟨ball x (r/2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),
      r/2, half_pos hr, M, hM, fun y hy => h.move (by est [mem_ball.mp hy])⟩

/-! ### Analytic fixed points -/

theorem rootNear_eq_of_ball {X Y : Type*} [PseudoMetricSpace X] [Zero Y]
    {F : X → Y} {x y : X}
    (hy : F y = 0) (hd : 2 * dist y x < r)
    (hu : ∀ z ∈ ball x r, F z = 0 → z = y) :
    rootNear F x = y := by
  have h : ∃ w, F w = 0 ∧ ∀ z, F z = 0 → dist w x ≤ 2 * dist z x := by
    refine ⟨y, hy, fun z hz => ?_⟩
    rcases lt_or_ge (dist z x) r with ht | ht
    · rw [hu z ht hz]
      exact le_mul_of_one_le_left dist_nonneg (by norm_num)
    · linarith only [ht, hd, dist_nonneg (x := y) (y := x)]
  unfold rootNear
  rw [dite_eq_left h]
  exact hu _ ((h.choose_spec.2 y hy).trans_lt hd) h.choose_spec.1

namespace ABound
open Cplx
variable [CompleteSpace F] {f : E × F → F}

/-- If the analytic map is small enough that it is automatically a contraction in
the second variable (on the closed ball of radius M), it has unique small fixed points depending
analytically on the first variable, with no loss of radius. -/
theorem fixed (h : ABound r f (x, 0) M) (hr : 0 < r) (hM : M < r / 2) :
    let q := fun a => rootNear (fun y => y - f (a, y)) 0
    ABound r q x M ∧
      ∀ a ∈ ball x r, q a = f (a, q a) ∧ ∀ y, ‖y‖ < r → y = f (a, y) → y = q a := by
  intro q
  obtain ⟨fC, hc, ferr⟩ := h.hol_prod
  rw [ofReal_zero] at hc
  obtain ⟨g, hg, hs⟩ := hc.exists_fixed hr hM
  suffices ∀ a ∈ ball x r,
      g (ofReal a) = ofReal (q a) ∧
      q a = f (a, q a) ∧ ∀ y, ‖y‖ < r → y = f (a, y) → y = q a from
    ⟨of_hol hg (fun a ha => (this a ha).1), fun a ha => (this a ha).2⟩

  intro a ha
  have ha' := ofReal_mem_ball.mpr ha
  obtain ⟨he, hu, ht⟩ := hs _ ha'
  -- Iteration preserves reality, hence so does the solution g.
  have hrange : g (ofReal a) ∈ range ofReal := by
    refine ofRealLI.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto ht
      (Eventually.of_forall fun n => ?_)
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      rw [Function.iterate_succ_apply', ← hy]
      exact ⟨_, (ferr a y).symm⟩

  obtain ⟨y, hy⟩ := hrange
  rw [← hy] at he hu
  have ye : y = f (a, y) := ofRealLI.injective (he.symm.trans (ferr a y))

  have yu z (hz : ‖z‖ < r) (ze : z = f (a, z)) : z = y :=
    ofRealLI.injective (hu (ofReal z) (by rwa [norm_ofReal]) (by rw [ferr, ← ze]))
  have yd : dist y 0 ≤ M := by
    rw [dist_zero_right, ← norm_ofReal, hy]
    exact hg.bound _ ha'
  have hq : q a = y :=
    rootNear_eq_of_ball (r := r) (sub_eq_zero.mpr ye) (by est [yd, hM])
      (fun z hz he' => yu z (by rwa [mem_ball, dist_zero_right] at hz) (sub_eq_zero.mp he'))
  rw [hq]
  exact ⟨hy.symm, ye, yu⟩

/-- Distance from an approximate solution to the true one is at most twice the residual
bound, as an estimate on analytic extensions. -/
theorem fixed_sub (h : ABound r f (x, 0) M) (hr : 0 < r) (hM : M ≤ r / 4)
    {p : E → F} (hp : ABound r p x (r / 2))
    (he : ABound r (fun a => p a - f (a, p a)) x N) :
    ABound r (fun a => rootNear (fun y => y - f (a, y)) 0 - p a) x (2 * N) := by
  let q a := rootNear (fun y => y - f (a, y)) 0
  obtain ⟨fC, hc, ferr⟩ := h.hol_prod
  rw [ofReal_zero] at hc
  have half : r/2 < r := by est [hr]
  have small : M < r/2 := by est [hr, hM]
  obtain ⟨hq₀, hfix⟩ := h.fixed hr small
  have hq : ABound r q x (r/2) := hq₀.mono small.le
  have heq : ABound r (fun a => q a - f (a, q a)) x 0 :=
    zero.congr fun a ha => sub_eq_zero.mpr (hfix a ha).1

  refine of_hol (g := fun z => Cplx.extend q z - Cplx.extend p z)
    ⟨hq.extend.analytic.sub hp.extend.analytic, ?_⟩
    (fun _ _ => by rw [extend_ofReal, extend_ofReal, ofReal_sub])
  intro z hz
  -- Transfer the residual bounds (in particular the fixed-point equation) to z.
  have res {u : E → F} {R : ℝ} (hu : ABound r u x (r/2))
      (he : ABound r (fun a => u a - f (a, u a)) x R) :
      ‖Cplx.extend u z - fC (z, Cplx.extend u z)‖ ≤ R :=
    (he.hol (hu.extend.sub (hc.subst_snd hu.extend half)).analytic
      (fun _ _ => by rw [extend_ofReal, ferr, ofReal_sub])).bound z hz

  have bound : M / (r - r/2) ≤ 1/2 :=
    (div_le_iff₀ (sub_pos.mpr half)).mpr (by est [hM])
  have step : dist (fC (z, Cplx.extend q z)) (fC (z, Cplx.extend p z)) ≤
      (1/2) * dist (Cplx.extend q z) (Cplx.extend p z) := by
    refine ((hc.slice hz).lip half ?_ ?_).trans (mul_le_mul_of_nonneg_right bound dist_nonneg)
    · rw [mem_closedBall, dist_zero_right]
      exact hq.extend.bound z hz
    · rw [mem_closedBall, dist_zero_right]
      exact hp.extend.bound z hz
  have tp := res hp he
  have tq := res hq heq
  rw [← dist_eq_norm_sub] at tp tq ⊢
  rw [dist_comm] at tp
  linarith only [tp, tq, step,
    dist_triangle4 (Cplx.extend q z) (fC (z, Cplx.extend q z))
      (fC (z, Cplx.extend p z)) (Cplx.extend p z)]

end ABound
end OAI.MathematicalPhysics.NewtonianGravity
