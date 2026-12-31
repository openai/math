module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Uniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import Mathlib.MeasureTheory.Group.Integral -- internal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Making weak representatives from actions

Mollify on the distribution side using a smooth compactly supported
approximate identity and cutoff exhaustion. This gives linear representatives
which work equally well for smooth families. The cutoff exhaustion does not
affect locality of limiting identities.

On open domains, a mollified action is a valid weak representative and
recovers that action in the weak limit. Key tool
`moll_bound_of_translate`: testing in a fixed compactum and with the
mollification index sufficiently large amounts to averaging the
results of testing by small translates. So closed-ball bounds transfer.

Mollification also produces representatives attaining the intrinsic
wavefront set; see the classical WF modules.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology
open Internal -- internal

-- Keep uniform section hypotheses: all spaces finite dimensional, with
-- the same coordinates and measure even in purely preliminary lemmas.

set_option linter.unusedSectionVars false

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
include ι
variable {D : Set E}

/-! ### Setup -/

-- begin internal

private theorem exhaust_spec (D : Set E) :
    (∀ n, Test D (exhaust D n)) ∧
    ∀ S, IsCompact S → S ⊆ interior D → ∀ᶠ n in atTop, ∀ x ∈ S, exhaust D n x = 1 := by
  refine Classical.epsilon_spec (p := fun χ : ℕ → E → ℝ => (∀ n : ℕ, Test D (χ n)) ∧
    ∀ S, IsCompact S → S ⊆ interior D → ∀ᶠ n in atTop, ∀ x ∈ S, χ n x = 1) ?_
  have : LocallyCompactSpace ↥(interior D) := isOpen_interior.locallyCompactSpace
  let K := CompactExhaustion.choice ↥(interior D)
  let i := @Subtype.val E (· ∈ interior D)
  choose χ t e using fun n =>
    exists_test_one ((K.isCompact n).image (f := i) continuous_subtype_val)
      (D := D) (by rintro _ ⟨x, _, rfl⟩; exact x.2)
  refine ⟨χ, t, fun S h hs => ?_⟩
  have hc : IsCompact (i ⁻¹' S) :=
    IsInducing.subtypeVal.isCompact_preimage' h (fun _ hx => ⟨⟨_, hs hx⟩, rfl⟩)
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hc
  exact (eventually_ge_atTop n).mono fun k hk x hx =>
    (e k x ⟨⟨x, hs hx⟩, K.subset hk (hn hx), rfl⟩).self_of_nhds

-- end internal

theorem exhaust_test (D : Set E) (n : ℕ) : Test D (exhaust D n) := /-impl-/
  (exhaust_spec D).1 n

theorem exhaust_eq {S} (hc : IsCompact S) (hs : S ⊆ interior D) :
    ∀ᶠ n in atTop, ∀ x ∈ S, exhaust D n x = 1 := /-impl-/
  (exhaust_spec D).2 _ hc hs

theorem exists_test_density {x : E} (hx : D ∈ 𝓝 x) :
    ∃ ρ : E → ℝ, Test D ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 := /-impl-/ by
  obtain ⟨f, t, b, e⟩ := bump_one isCompact_singleton
    (Set.singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hx))
  have := IsAxesVolume.haar E
  have h := integral_pos_of_integrable_nonneg_nonzero
    t.smooth.continuous t.integrable (fun x => (b x).1)
    ((e x rfl).self_of_nhds ▸ one_ne_zero)
  refine ⟨_, t.const_smul (∫ x, f x)⁻¹,
    fun x => mul_nonneg (inv_pos.mpr h).le (b x).1, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, inv_mul_cancel₀ h.ne']

variable (E)

-- begin internal

private theorem kernel_spec (n : ℕ) :
    Test (Metric.ball 0 (1/(n+1))) (kernel E n) ∧
    (∀ x, 0 ≤ kernel E n x) ∧ (∫ x, kernel E n x) = 1 := by
  refine Classical.epsilon_spec (p := fun ρ : E → ℝ =>
    Test (Metric.ball 0 (1/(n+1))) ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1) ?_
  exact exists_test_density (Metric.ball_mem_nhds _ (by positivity))

-- end internal

theorem kernel_test (n : ℕ) :
    Test (Metric.ball 0 (1/(n+1))) (kernel E n) := /-impl-/
  (kernel_spec E n).1

theorem kernel_nonneg (n : ℕ) (x : E) : 0 ≤ kernel E n x := /-impl-/
  (kernel_spec E n).2.1 _

theorem integral_kernel (n : ℕ) : (∫ x, kernel E n x) = 1 := /-impl-/
  (kernel_spec E n).2.2

variable {E}

-- begin internal

private theorem mtest_family
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
    {s : Set P} (D : Set E) (n : ℕ) {f : P → E} (hf : ContDiff ℝ ∞ f) :
    TestFamily s D (fun z => mtest D n (f z.1) z.2) := by
  refine (exhaust_test D n).mul_family (g := fun z => kernel E n (f z.1 - z.2)) ?_
  exact fun _ _ => ((kernel_test E n).smooth.comp
    ((hf.comp contDiff_fst).sub contDiff_snd)).contDiffAt

-- end internal

theorem test_mtest (D : Set E) (n : ℕ) (x : E) :
    Test D (mtest D n x) := /-impl-/
  (mtest_family D n contDiff_id).test (Set.mem_univ x)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {x : E}

theorem moll_congr {L R : (E → ℝ) → V}
    (h : ∀ ⦃φ⦄, Test D φ → L φ = R φ) [Tick] :
    moll D L = moll D R := /-impl-/
  funext (fun x => h (test_mtest D _ x))

/-! ### Weak limit of a mollification -/

section
variable {L : (E → ℝ) → V}

theorem Action.moll_smooth (h : Action D L) [Tick] :
    ContDiff ℝ ∞ (moll D L) := /-impl-/
  contDiff_iff_contDiffAt.mpr fun x =>
    h.smooth_test isOpen_univ (mtest_family D Tick.n contDiff_id) x (Set.mem_univ _)

-- begin internal

private theorem commute (h : Action D L) {S : Set E} {φ : E → ℝ} (t : Test S φ)
    {g : E × E → ℝ} (u : TestFamily Set.univ D g) :
    (∫ x, φ x • L (fun y => g (x, y))) = L (fun y => ∫ x, φ x * g (x, y)) := by
  have v : Test (Set.univ ×ˢ D) (fun z => φ z.1 * g z) := by
    obtain ⟨T, c, d, m⟩ := u.supp
    refine Test.of_supp ?_ (t.compact.prod c) (fun _ hz => ⟨trivial, d hz.2⟩) ?_
    · exact contDiff_iff_contDiffAt.mpr fun z =>
        (t.smooth.comp contDiff_fst).contDiffAt.mul (u.smooth z ⟨trivial, trivial⟩)
    · rintro ⟨x, y⟩ hz
      obtain ⟨a, b⟩ := mul_ne_zero_iff.mp hz
      exact ⟨subset_closure a, m _ trivial _ b⟩
  rw [← h.integral_test v]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (h.smul (u.test (Set.mem_univ x)) (φ x)).symm)

private theorem moll_bound (h : Action D L) (n : ℕ)
    {S : Set E} {φ : E → ℝ} (t : Test S φ) (c : V) (b : ℝ)
    (hb : ∀ z, kernel E n z ≠ 0 → ‖L (fun y => exhaust D n y * φ (y + z)) - c‖ ≤ b) :
    ‖probe (seq (moll D L) n) φ - c‖ ≤ b := by
  have := IsAxesVolume.haar E
  have k := kernel_test E n
  let f (z : E) := L (fun y => exhaust D n y * φ (y + z))
  have u : TestFamily Set.univ D (fun z => exhaust D n z.2 * φ (z.2 + z.1)) :=
    (exhaust_test D n).mul_family fun _ _ =>
      (t.smooth.comp (contDiff_snd.add contDiff_fst)).contDiffAt
  have e : probe (seq (moll D L) n) φ = ∫ z, kernel E n z • f z := by
    refine (commute h t (mtest_family D n contDiff_id)).trans
      ((congrArg L ?_).trans (commute h k u).symm)
    funext y
    rw [← integral_add_left_eq_self _ y]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [mtest, id_eq, add_sub_cancel_left]
    ring
  have g : COn ⊤ f Set.univ := h.smooth_test isOpen_univ u
  have i := (k.smul_right (φ := f) fun z _ => g z trivial).integrable
  have e₁ : (∫ z, kernel E n z • c) = c := by
    rw [integral_smul_const, integral_kernel, one_smul]
  rw [e, ← e₁, ← integral_sub i (k.integrable.smul_const c)]
  refine (norm_integral_le_of_norm_le (k.integrable.mul_const b)
    (Eventually.of_forall fun z => ?_)).trans ?_
  · have p := kernel_nonneg E n z
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg p]
    by_cases h : kernel E n z = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hb z h) p
  · rw [integral_mul_const, integral_kernel, one_mul]

private theorem translate_region {S : Set E} (hc : IsCompact S) (hd : IsOpen D) (hs : S ⊆ D) :
    ∃ R ∈ 𝓝 (0 : E), ∃ T, IsCompact T ∧ T ⊆ D ∧ ∀ z ∈ R, ∀ y, y + z ∈ S → y ∈ T := by
  obtain ⟨T, c, h, d⟩ := exists_compact_between hc hd hs
  have e : ∀ᶠ z in 𝓝 (0 : E), ∀ x ∈ S, x - z ∈ T :=
    hc.eventually_forall_of_forall_eventually fun x hx =>
      (continuous_snd.sub continuous_fst).continuousAt (by
        simpa using mem_interior_iff_mem_nhds.mp (h hx))
  exact ⟨_, e, T, c, d, fun z hz y hy => by simpa using hz (y + z) hy⟩

-- end internal

theorem Test.translate_family {φ : E → ℝ} (t : Test D φ) (hd : IsOpen D) :
    ∃ R, IsOpen R ∧ (0 : E) ∈ R ∧ TestFamily R D (fun z => φ (z.2 + z.1)) := /-impl-/ by
  obtain ⟨R, hr, T, c, d, e⟩ := translate_region t.compact hd t.supp
  exact ⟨interior R, isOpen_interior, mem_interior_iff_mem_nhds.mpr hr,
    fun _ _ => (t.smooth.comp (contDiff_snd.add contDiff_fst)).contDiffAt, T, c, d,
    fun z hz y hy => e z (interior_subset hz) y (subset_closure hy)⟩

variable (V) in
/-- Any bound on actions of small translates transfers to sufficiently fine mollification. -/
theorem moll_bound_of_translate {S R : Set E} (hc : IsCompact S) (hd : IsOpen D) (hs : S ⊆ D)
    (hr : R ∈ 𝓝 (0 : E)) :
    ∀ᶠ n in atTop, ∀ ⦃F : (E → ℝ) → V⦄, Action D F → ∀ ⦃φ⦄, Test S φ →
      ∀ (c : V) ⦃b⦄, (∀ z ∈ R, ‖F (fun y => φ (y + z)) - c‖ ≤ b) →
      ‖probe (seq (moll D F) n) φ - c‖ ≤ b := /-impl-/ by
  obtain ⟨R', hr', T, k, d, e⟩ := translate_region hc hd hs
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (inter_mem hr hr')
  filter_upwards [exhaust_eq k (hd.interior_eq.symm ▸ d : T ⊆ interior D),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn small F h φ t c b hb
  apply moll_bound h n t
  intro z hz
  obtain ⟨m, m'⟩ := he (Metric.ball_subset_ball small.le ((kernel_test E n).mem hz))
  have eq : (fun y => exhaust D n y * φ (y + z)) = (fun y => φ (y + z)) := by
    funext y
    by_cases g : φ (y + z) = 0
    · rw [g, mul_zero]
    · rw [hn _ (e z m' _ (t.mem g)), one_mul]
  rw [eq]
  exact hb z m

-- begin internal

private theorem moll_tendsto (h : Action D L) (hd : IsOpen D) {φ} (t : Test D φ) :
    Tendsto (seq (probe (moll D L) φ)) atTop (𝓝 (L φ)) := by
  obtain ⟨R, o, m, f⟩ := t.translate_family hd
  have c : Tendsto (fun z => L (fun y => φ (y + z))) (𝓝 0) (𝓝 (L φ)) := by
    simpa only [ContinuousAt, add_zero] using (h.smooth_test o f 0 m).continuousAt
  rw [Metric.tendsto_nhds] at c ⊢
  simp only [dist_eq_norm] at c ⊢
  intro ε hp
  filter_upwards [moll_bound_of_translate V t.compact hd t.supp (c _ (half_pos hp))] with n hn
  exact (hn h ⟨t.smooth, t.compact, Set.Subset.rfl⟩ _ (fun z hz => hz.le)).trans_lt
    (half_lt_self hp)

-- end internal

theorem Action.moll_valid (h : Action D L) (hd : IsOpen D) :
    Valid D (moll D L) := /-impl-/
  ⟨fun _ _ => h.moll_smooth.contDiffAt,
    fun t => converges_of_tendsto (moll_tendsto h hd t)⟩

theorem Action.pair_moll (h : Action D L) (hd : IsOpen D)
    {φ} (hφ : Test D φ) :
    pair (moll D L) φ = L φ := /-impl-/
  wlim_eq (moll_tendsto h hd hφ)

theorem Valid.moll_eq {u : 𝒲 (E → V)} (h : Valid D u) (hd : IsOpen D) :
    WEqOn (moll D (pair u)) u D := /-impl-/
  fun _ hx => ⟨⟨D, hd.mem_nhds hx, h.action.moll_valid hd⟩, ⟨D, hd.mem_nhds hx, h⟩,
    D, hd.mem_nhds hx, fun _ t => h.action.pair_moll hd t⟩

end

/-! ### Mollifying families -/

variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
include κ
variable {s : Set P} {A : Type} {L : A → P → (E → ℝ) → V}

/-- At each index, uniform smooth bounds (on the family, on each compactum). -/
theorem ParamAction.moll_uniform (h : ParamAction s D L) (hs : IsOpen s) [Tick] :
    UniformOn (s ×ˢ Set.univ) (fun a => mollFamily D L a) := /-impl-/ by
  have g : ParamAction (s ×ˢ Set.univ) D (fun a (z : P × E) => L a z.1) :=
    ⟨fun a _ hz => h.action a hz.1, fun t => (h.uniform t).comp hs
      (fun _ _ => contDiffAt_fst) (fun _ hz => hz.1)⟩
  exact g.test_family (hs.prod isOpen_univ) (mtest_family D Tick.n contDiff_snd)

omit ι κ in
theorem Internal.bound_all {Q : ℕ → ℝ → Prop} (hm : ∀ n, Monotone (Q n))
    (h : ∀ n, ∃ C, Q n C) (ht : ∃ C, ∀ᶠ n in atTop, Q n C) :
    ∃ C, ∀ n, Q n C := /-impl-/ by
  obtain ⟨C, ht⟩ := ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  obtain ⟨B, _, hB⟩ := simultaneous (Set.finite_lt_nat N) hm (fun n _ => h n)
  refine ⟨max B C, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact hm n (le_max_left ..) (hB n hn)
  · exact hm n (le_max_right ..) (hN n hn)

-- begin internal

private theorem uniform_moll (h : ParamAction s D L) (hs : IsOpen s) (hd : IsOpen D)
    {r} (hc : IsCompact r) (hr : r ⊆ s) {φ} (t : Test D φ) :
    ∃ C, ∀ n a, ∀ p ∈ r, ‖probe (seq (moll D (L a p)) n) φ‖ ≤ C := by
  apply bound_all
  · exact fun _ _ _ l b a p hp => (b a p hp).trans l
  · intro n
    let : Tick := ⟨n⟩
    have f := Family.fixed (h.moll_uniform hs)
    obtain ⟨C, b⟩ := (f.uniform (t.mono (Set.subset_univ _))).bd hc hr []
    exact ⟨C, fun a => b (a, 0)⟩
  obtain ⟨R, o, m, f⟩ := t.translate_family hd
  obtain ⟨U, k, m', d⟩ := exists_compact_subset o m
  obtain ⟨S, c, e, g⟩ := f.localize
  obtain ⟨j, C, _, b⟩ := h.bounded hc hr c e
  obtain ⟨B, hb⟩ := g.cb_bound k d j
  refine ⟨C * B, ?_⟩
  filter_upwards [moll_bound_of_translate V t.compact hd t.supp
    (mem_interior_iff_mem_nhds.mp m')] with n hn a p hp
  simpa only [sub_zero] using hn (h.action a (hr hp)) ⟨t.smooth, t.compact, Set.Subset.rfl⟩ 0
    (fun z hz => by rw [sub_zero]; exact b (g.test (d hz)) (hb z hz) (a, ⟨p, hp⟩))

-- end internal

/-- Mollification gives a **valid** representative of a family on an open box.
Differentiation in parameters commutes with mollification here by definition. -/
theorem ParamAction.moll_pwOn (h : ParamAction s D L) (hs : IsOpen s) (hd : IsOpen D) :
    PWOn (mollFamily D L) s D := /-impl-/ by
  intro p hp x hx
  obtain ⟨r, k, m, d⟩ := exists_compact_subset hs hp
  refine ⟨r, mem_interior_iff_mem_nhds.mp m, D, hd.mem_nhds hx, ?_, ?_, ?_⟩
  · exact fun a _ z hz => (h.moll_uniform hs).smooth a z ⟨d hz.1, trivial⟩
  · intro a q hq w φ t
    exact (((h.pds hs w).action a (d hq)).moll_valid hd).conv t
  · intro w φ t
    obtain ⟨C, b⟩ := uniform_moll (h.pds hs w) hs hd k d t
    exact ⟨C, fun a => b Tick.n a⟩

theorem ParamAction.pair_moll (h : ParamAction s D L) (hd : IsOpen D)
    (a : A) {p : P} (hp : p ∈ s) {φ} (hφ : Test D φ) :
    pair (fun y => mollFamily D L a (p, y)) φ = L a p φ := /-impl-/
  (h.action a hp).pair_moll hd hφ

variable {u : A → 𝒲 (P × E → V)}

theorem PWOn.renew_pwOn (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D) :
    PWOn (renew D u) s D := /-impl-/
  (h.pair_action hs hd).moll_pwOn hs hd

theorem PWOn.renew_eq (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D)
    {p : P} (hp : p ∈ s) (hx : x ∈ D) :
    PWEq (renew D u) u p x := /-impl-/ by
  refine ⟨h.renew_pwOn hs hd p hp x hx, h p hp x hx, ?_⟩
  filter_upwards [(hs.prod hd).mem_nhds (show (p, x) ∈ _ from ⟨hp, hx⟩)] with z hz a
  exact (h.slice a hz.1).moll_eq hd z.2 hz.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
