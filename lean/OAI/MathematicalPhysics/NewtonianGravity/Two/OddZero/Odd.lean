module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.CrossDefs
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.Two.Wind
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter
open scoped ContDiff Topology

variable {f g : ℝ → ℝ} {x : ℝ}

namespace OddZero

lemma iff_factor :
    OddZero f x ↔ ∃ d : ℕ, Odd d ∧ ∃ u : ℝ → ℝ, CAt ∞ u x ∧ u x ≠ 0 ∧
      f =ᶠ[𝓝 x] fun t => (t - x) ^ d * u t := by
  constructor
  · rintro ⟨d, hd, u, hne, he⟩
    exact ⟨d, hd, u, he.mono (fun _ => And.left), hne, he.mono (fun _ => And.right)⟩
  · rintro ⟨d, hd, u, hu, hne, he⟩
    exact ⟨d, hd, u, hne, hu.ev.and he⟩

lemma eq_zero (hf : OddZero f x) : f x = 0 := by
  obtain ⟨_, hd, _, _, _, he⟩ := iff_factor.mp hf
  rw [he.eq_of_nhds, sub_self, zero_pow hd.pos.ne', zero_mul]

lemma cAt (hf : OddZero f x) : CAt ∞ f x := by
  obtain ⟨d, _, _, hu, _, he⟩ := iff_factor.mp hf
  exact (((CAt.id.sub .const).pow d).mul hu).congr_of_eventuallyEq he

lemma congr (hf : OddZero f x) (h : f =ᶠ[𝓝 x] g) : OddZero g x := by
  obtain ⟨d, hd, u, hu, hne, he⟩ := iff_factor.mp hf
  exact iff_factor.mpr ⟨d, hd, u, hu, hne, h.symm.trans he⟩

lemma sub_const : OddZero (fun t => t - x) x :=
  iff_factor.mpr ⟨1, odd_one, fun _ => 1, CAt.const, one_ne_zero,
    .of_forall (fun t => by simp only [pow_one, mul_one])⟩

lemma mul (hf : OddZero f x) (hg : CAt ∞ g x) (hne : g x ≠ 0) :
    OddZero (fun t => f t * g t) x := by
  obtain ⟨d, hd, u, hu, hu0, he⟩ := iff_factor.mp hf
  exact iff_factor.mpr ⟨d, hd, _, hu.mul hg, mul_ne_zero hu0 hne,
    he.mono (fun _ he' => by simp only [he', mul_assoc])⟩

lemma neg (hf : OddZero f x) : OddZero (fun t => -f t) x :=
  (hf.mul CAt.const (neg_ne_zero.mpr one_ne_zero)).congr (.of_forall (fun _ => mul_neg_one _))

/-! ### Factorization -/

private def Factor (f : ℝ → ℝ) (x : ℝ) (d : ℕ) : Prop :=
  ∃ u : ℝ → ℝ, CAt ∞ u x ∧ u x ≠ 0 ∧ f =ᶠ[𝓝 x] fun t => (t - x) ^ d * u t

private lemma factor_zero (hf : CAt ∞ f x) (h : f x ≠ 0) : Factor f x 0 :=
  ⟨f, hf, h, .of_forall (fun _ => by simp only [pow_zero, one_mul])⟩

private lemma Factor.succ {d : ℕ} (hg : Factor g x d)
    (he : f =ᶠ[𝓝 x] fun t => (t - x) * g t) : Factor f x (d + 1) := by
  obtain ⟨u, hu, hu0, h⟩ := hg
  exact ⟨u, hu, hu0, he.trans (h.mono fun _ ht => by simp only [ht, pow_succ', mul_assoc])⟩

private lemma peel (hf : CAt ∞ f x) (h : f x = 0) :
    ∃ g, CAt ∞ g x ∧ f =ᶠ[𝓝 x] fun t => (t - x) * g t := by
  refine ⟨fun t => secantL f x t 1,
    ((hf.secantL (by simp)).fun_comp x (.prodMk .const .id)).clm_apply .const, ?_⟩
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (ContDiffAt.eventually_secantL_apply hf.contDiffAt (by simp))] with t ht
  simp only [id] at ht
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, ht, h, sub_zero]

private lemma factor_limit {c : ℝ} {d : ℕ} (hf : CAt ∞ f x)
    (hg : Tendsto g (𝓝[≠] x) (𝓝 c)) (hne : c ≠ 0)
    (he : f =ᶠ[𝓝[≠] x] fun t => (t - x) ^ d * g t) : Factor f x d := by
  induction d generalizing f
  all_goals
    have hx := tendsto_nhds_unique_of_eventuallyEq hf.continuousAt.continuousWithinAt
      (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds).pow _ |>.mul hg) he
  case zero =>
    exact factor_zero hf (by rw [hx, pow_zero, one_mul]; exact hne)
  case succ d ih =>
    obtain ⟨u, hu, hu'⟩ := peel hf (by rw [hx, sub_self, zero_pow d.succ_ne_zero, zero_mul])
    refine Factor.succ (ih hu ?_) hu'
    filter_upwards [he, hu'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht' htne
    exact mul_left_cancel₀ (sub_ne_zero.mpr htne) (by rw [← ht', ht, pow_succ', mul_assoc])

/-- Asymptotic power criterion for smooth functions. -/
lemma of_limit {c : ℝ} {d : ℕ} (hf : CAt ∞ f x) (hd : Odd d)
    (h : Tendsto (fun t => f t / (t - x) ^ d) (𝓝[≠] x) (𝓝 c)) (hne : c ≠ 0) :
    OddZero f x := by
  refine iff_factor.mpr ⟨d, hd, factor_limit hf h hne ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr ht))]

/-- Transfer via asymptotic ratio. -/
lemma of_asympt (hf : OddZero f x) (hg : CAt ∞ g x) {c : ℝ}
    (h : Tendsto (fun t => g t / f t) (𝓝[≠] x) (𝓝 c)) (hne : c ≠ 0) : OddZero g x := by
  obtain ⟨d, hd, u, hu, hu0, he⟩ := iff_factor.mp hf
  refine iff_factor.mpr ⟨d, hd, factor_limit hg (Tendsto.mul hu.continuousAt.continuousWithinAt h)
    (mul_ne_zero hu0 hne) ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, h.eventually_ne hne] with t ht ht'
  have hn : f t ≠ 0 := fun he' => ht' (by rw [he', div_zero])
  rw [← mul_assoc, ← ht, mul_div_cancel₀ _ hn]

private lemma finite_le (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

private lemma peel_iter (hg : CAt ∞ g x) (he : f =ᶠ[𝓝 x] fun t => (t - x) * g t) (n : ℕ) :
    iteratedDeriv (n + 1) f x ≠ 0 ↔ iteratedDeriv n g x ≠ 0 := by
  have h (i : ℕ) : iteratedDeriv i (fun t => t - x) x = if i = 1 then 1 else 0 := by
    have := congrFun (iteratedDeriv_comp_sub_const i id x) x
    rw [iteratedDeriv_id, sub_self] at this
    refine this.trans ?_
    rcases eq_or_ne i 0 with rfl | hi
    · rfl
    · exact ite_eq_right hi
  rw [he.iteratedDeriv_eq, iteratedDeriv_fun_mul (f := fun t => t - x) (contDiffAt_id.sub contDiffAt_const)
      (hg.contDiffAt.of_le (finite_le _)), Finset.sum_eq_single_of_mem 1 (by simp)]
  · rw [h, ite_eq_left rfl, mul_one, Nat.choose_one_right, Nat.succ_sub_one]
    exact mul_ne_zero_iff_left (by positivity)
  · intro i _ hi
    rw [h, ite_eq_right hi, mul_zero, zero_mul]

private lemma factor_of_iter (hf : CAt ∞ f x) {n : ℕ} (hn : iteratedDeriv n f x ≠ 0) :
    ∃ d, Factor f x d := by
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_zero] at hn
    exact ⟨0, factor_zero hf hn⟩
  | succ n ih =>
    by_cases h : f x = 0
    · obtain ⟨u, hu, he⟩ := peel hf h
      obtain ⟨d, hd⟩ := ih hu ((peel_iter hu he n).mp hn)
      exact ⟨_, hd.succ he⟩
    · exact ⟨0, factor_zero hf h⟩

private lemma Factor.iter_ne {d : ℕ} (h : Factor f x d) :
    iteratedDeriv d f x ≠ 0 := by
  induction d generalizing f with
  | zero =>
    obtain ⟨_, _, hu0, he⟩ := h
    rw [iteratedDeriv_zero, he.eq_of_nhds, pow_zero, one_mul]
    exact hu0
  | succ d ih =>
    obtain ⟨u, hu, hu0, he⟩ := h
    apply (peel_iter (((CAt.id.sub (CAt.const (c := x))).pow d).mul hu) ?_ d).mpr
    · exact ih ⟨u, hu, hu0, .rfl⟩
    · simpa only [pow_succ', mul_assoc] using he

/-! ### Persistence -/

lemma frequently_pos (hf : OddZero f x) : ∃ᶠ t in 𝓝 x, 0 < f t := by
  obtain ⟨d, hd, u, hu, hu0, he⟩ := iff_factor.mp hf
  rcases lt_or_gt_of_ne hu0 with hn | hp
  · have h : ∀ᶠ t in 𝓝[<] x, 0 < f t := by
      filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
        hu.continuousAt.continuousWithinAt (gt_mem_nhds hn)] with t ht he hn'
      rw [he]
      exact mul_pos_of_neg_of_neg (hd.pow_neg (sub_neg.mpr ht)) hn'
    exact h.frequently.filter_mono nhdsWithin_le_nhds
  · have h : ∀ᶠ t in 𝓝[>] x, 0 < f t := by
      filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
        hu.continuousAt.continuousWithinAt (lt_mem_nhds hp)] with t ht he hp'
      rw [he]
      exact mul_pos (pow_pos (sub_pos.mpr ht) _) hp'
    exact h.frequently.filter_mono nhdsWithin_le_nhds

lemma frequently_neg (hf : OddZero f x) : ∃ᶠ t in 𝓝 x, f t < 0 :=
  hf.neg.frequently_pos.mono fun _ => neg_pos.mp

private lemma Factor.sign {d : ℕ} (h : Factor f x d) (ho : ¬ OddZero f x) :
    (∀ᶠ t in 𝓝 x, 0 ≤ f t) ∨ (∀ᶠ t in 𝓝 x, f t ≤ 0) := by
  have hd : Even d := Nat.not_odd_iff_even.mp fun hd => ho (iff_factor.mpr ⟨d, hd, h⟩)
  obtain ⟨u, hu, hu0, he⟩ := h
  rcases lt_or_gt_of_ne hu0 with hn | hp
  · right
    filter_upwards [hu.continuousAt (gt_mem_nhds hn), he] with t ht he
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (hd.pow_nonneg _) (le_of_lt ht)
  · left
    filter_upwards [hu.continuousAt (lt_mem_nhds hp), he] with t ht he
    rw [he]
    exact mul_nonneg (hd.pow_nonneg _) (le_of_lt ht)

private lemma Factor.frequently_ne {d : ℕ} (h : Factor f x d) :
    ∃ᶠ t in 𝓝 x, f t ≠ 0 := by
  obtain ⟨u, hu, hu0, he⟩ := h
  have : ∀ᶠ t in 𝓝[≠] x, f t ≠ 0 := by
    filter_upwards [hu.continuousAt.continuousWithinAt.tendsto.eventually_ne hu0,
      he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht he ht'
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ht')) ht
  exact this.frequently.filter_mono nhdsWithin_le_nhds

private lemma exists_odd {s : Set ℝ} (hs : IsPreconnected s)
    (hf : ∀ t ∈ s, ∃ d, Factor f t d)
    {a b : ℝ} (ha : a ∈ s) (hp : 0 < f a) (hb : b ∈ s) (hn : f b < 0) :
    ∃ t ∈ s, OddZero f t := by
  by_contra! h
  -- If no odd zero, we are locally of definite sign everywhere.
  have hsign : ∀ t ∈ s, (∀ᶠ y in 𝓝 t, 0 ≤ f y) ∨ (∀ᶠ y in 𝓝 t, f y ≤ 0) := by
    intro t ht
    obtain ⟨_, hd⟩ := hf t ht
    exact hd.sign (h t ht)
  have ha' := (hsign a ha).resolve_right fun h => hp.not_ge h.self_of_nhds
  have hb' := (hsign b hb).resolve_left fun h => hn.not_ge h.self_of_nhds
  obtain ⟨t, ht, hp', hn'⟩ := hs _ _ (isOpen_setOfPred_eventually_nhds (p := fun y => 0 ≤ f y))
    (isOpen_setOfPred_eventually_nhds (p := fun y => f y ≤ 0))
    (fun _ => hsign _) ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
  obtain ⟨_, hd⟩ := hf t ht
  apply hd.frequently_ne
  exact (Eventually.and hn' hp').mono (fun _ hv hne => hne (hv.1.antisymm hv.2))

section

variable {ι : Type*} {l : Filter ι} {g : ι → ℝ → ℝ}

private lemma test_both (hf : OddZero f x)
    (h : ∀ᶠ y in 𝓝 x, Tendsto (fun i => g i y) l (𝓝 (f y)))
    {P : ι × ℝ → Prop} (hP : ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∀ᶠ i in l, ∃ s, IsOpen s ∧ IsPreconnected s ∧ (∀ y ∈ s, P (i, y)) ∧
      (∃ a ∈ s, 0 < g i a) ∧ (∃ b ∈ s, g i b < 0) := by
  obtain ⟨p, hp, q, hq, H⟩ := eventually_prod_iff.mp hP
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.eventually_iff.mp (h.and hq)
  have hb := Metric.ball_mem_nhds x hr
  obtain ⟨a, ha, har⟩ := (hf.frequently_pos.and_eventually hb).exists
  obtain ⟨b, hb, hbr⟩ := (hf.frequently_neg.and_eventually hb).exists
  filter_upwards [hp, (hsub har).1 (lt_mem_nhds ha), (hsub hbr).1 (gt_mem_nhds hb)]
    with i hi ha hb
  exact ⟨_, Metric.isOpen_ball, (convex_ball ..).isPreconnected,
    fun _ hy => H hi (hsub hy).2, ⟨a, har, ha⟩, b, hbr, hb⟩

/-- Persistence: some odd zero in any neighborhood, under smooth convergence.
We keep one nonvanishing high derivative, so the vanishing orders stay finite. -/
lemma persist (hf : OddZero f x) (h : CConv ∞ l x g f) {s : Set ℝ} (hs : s ∈ 𝓝 x) :
    ∀ᶠ i in l, ∃ t ∈ s, OddZero (g i) t := by
  obtain ⟨d, _, hd⟩ := iff_factor.mp hf
  have htd : Tendsto (fun z => iteratedDeriv d (g z.1) z.2) (l ×ˢ 𝓝 x)
      (𝓝 (iteratedDeriv d f x)) := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    exact (h.tendsto_iteratedFDeriv d (finite_le _)).eval tendsto_const_nhds
  have he : ∀ᶠ z in l ×ˢ 𝓝 x, z.2 ∈ s ∧ ContDiffAt ℝ ∞ (g z.1) z.2 ∧
      iteratedDeriv d (g z.1) z.2 ≠ 0 :=
    Eventually.and (tendsto_snd hs) (h.eventually_contDiffAt.and
      (htd.eventually_ne (Factor.iter_ne hd)))
  filter_upwards [hf.test_both (h.eventually.mono (fun _ h => h.tendsto_center)) he] with i hi
  obtain ⟨_, hop, hcon, hv, ⟨a, ha, hp⟩, b, hb, hn⟩ := hi
  have hex := exists_odd hcon (fun _ ht => factor_of_iter
    (mem_of_superset (hop.mem_nhds ht) (fun _ hy => (hv _ hy).2.1)) (hv _ ht).2.2) ha hp hb hn
  obtain ⟨t, ht, ht'⟩ := hex
  exact ⟨t, (hv _ ht).1, ht'⟩

end

/-! ### Unfolding by varying the binding -/

private lemma critical_alg {a b b' d r u u' v : ℝ} (hne : a * b ≠ 0)
    (he : v * r * u = a * b)
    (he' : d * v * u + v * r * u' = a * b') :
    (d * u + r * u') * b - r * u * b' = 0 := by
  have hv : v ≠ 0 := by
    intro h
    exact hne (by rw [← he, h, zero_mul, zero_mul])
  apply mul_left_cancel₀ hv
  linear_combination b * he' - b' * he

private lemma regular (hf : OddZero f x) {b : Pair × ℝ → ℝ}
    (hb : CAt 1 b (0, x)) (hne : b (0, x) ≠ 0) :
    ∀ᶠ z in 𝓝 ((0 : Pair), x), ∀ a : ℝ, a ≠ 0 → f z.2 = a * b z →
      deriv (fun t => f t - a * b (z.1, t)) z.2 ≠ 0 := by
  obtain ⟨d, hd, u, hu, hu0, he⟩ := iff_factor.mp hf
  -- The Wronskian after dividing out (t-x)^(d-1).
  let W (z : Pair × ℝ) :=
    (d * u z.2 + (z.2 - x) * deriv u z.2) * b z -
      (z.2 - x) * u z.2 * (fderiv ℝ b z (0, 1))
  have hw : ContinuousAt W (0, x) := by
    have hu' := (hu.contDiffAt.derivWithin (m := ∞) (by simp)).continuousAt
    let z := ((0 : Pair), x)
    have hr := (continuousAt_snd (p := z)).sub (continuousAt_const (y := x))
    have h₁ := hu.continuousAt.comp (f := Prod.snd) (x := z) continuousAt_snd
    have h₂ := hu'.comp (f := Prod.snd) (x := z) continuousAt_snd
    have h₃ := (hb.contDiffAt.continuousAt_fderiv one_ne_zero)
    exact (((continuousAt_const.mul h₁).add (hr.mul h₂)).mul hb.continuousAt).sub
      ((hr.mul h₁).mul (h₃.clm_apply continuousAt_const))
  have hw0 : W (0, x) ≠ 0 := by
    simp [W, hu0, hne, hd.pos.ne']
  filter_upwards [hw.eventually_ne hw0, hb.ev, hb.continuousAt.eventually_ne hne,
    continuousAt_snd.eventually hu.ev, continuousAt_snd.eventually he.eventually_nhds]
    with z hw hz hne' hu he a ha hroot hcrit
  have df := ((((hasDerivAt_id' z.2).sub_const x).fun_pow d).mul
    (hu.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq he
  have db := (hz.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))
  have hcrit' := sub_eq_zero.mp ((df.sub (db.const_mul a)).deriv.symm.trans hcrit)
  have hp : (z.2 - x) ^ d = (z.2 - x) ^ (d - 1) * (z.2 - x) := by
    rw [← pow_succ, Nat.sub_add_cancel hd.pos]
  rw [mul_one, hp] at hcrit'
  rw [he.self_of_nhds, hp] at hroot
  exact hw (critical_alg (mul_ne_zero ha hne') hroot hcrit')

private lemma nearby_root (hf : OddZero f x) {b : Pair × ℝ → ℝ}
    (hb : CAt 1 b (0, x)) (hne : b (0, x) ≠ 0) {s} (hs : s ∈ 𝓝 ((0 : Pair), x)) :
    ∀ᶠ y in 𝓝 (0 : Pair), y.1 ≠ 0 →
      ∃ t, (y, t) ∈ s ∧ f t = y.1 * b (y, t) ∧
        deriv (fun t => f t - y.1 * b (y, t)) t ≠ 0 := by
  let F (z : Pair × ℝ) := f z.2 - z.1.1 * b z
  have hF : ∀ᶠ z in 𝓝 ((0 : Pair), x), ContinuousAt F z := by
    filter_upwards [hb.ev, continuousAt_snd.eventually hf.cAt.ev] with z hb hf
    exact (hf.continuousAt.comp continuousAt_snd).sub
      (continuousAt_fst.fst.mul hb.continuousAt)
  have he : ∀ᶠ t in 𝓝 x, Tendsto (fun y => F (y, t)) (𝓝 0) (𝓝 (f t)) := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hF] with t ht
    rw [show f t = F (0, t) by simp [F]]
    exact ht.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hp := hF.and ((hf.regular hb hne).and (eventually_mem_set.mpr hs))
  rw [nhds_prod_eq] at hp
  filter_upwards [hf.test_both (g := fun y t => F (y, t)) he hp] with y hy hy'
  obtain ⟨_, _, hcon, hv, ⟨t, ht, ht'⟩, u, hu, hu'⟩ := hy
  obtain ⟨r, hr, he⟩ := hcon.intermediate_value (f := fun t => F (y, t)) hu ht
    (fun _ hr => ((hv _ hr).1.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt) ⟨hu'.le, ht'.le⟩
  exact ⟨r, (hv _ hr).2.2, sub_eq_zero.mp he, (hv _ hr).2.1 _ hy' (sub_eq_zero.mp he)⟩

open Wind
variable {p : Pair}

/-- Making a crossing simple via a long wind. -/
lemma wind (hf : OddZero f x) (hg : ContDiffAt ℝ ∞ g x) (hp : Pos p)
    {s} (hs : s ∈ 𝓝 ((0 : Pair), x)) :
    ∀ᶠ n in atTop, ∃ t, (mesh n, t) ∈ s ∧ f t = wb p (mesh n) (g t) ∧
      deriv (fun t => f t - wb p (mesh n) (g t)) t ≠ 0 := by
  let b (z : Pair × ℝ) := factor p z.1.1 (z.1.2 * g z.2)
  have hr := hp.safe_zero (g x)
  have hb : ContDiffAt ℝ ∞ b (0, x) :=
    contDiffAt_factor contDiffAt_const contDiffAt_fst.fst
      (contDiffAt_fst.snd.mul (hg.comp (0, x) contDiffAt_snd)) hr
  have hb' : CAt 1 b (0, x) := ContDiffAt.cAt (hb.of_le (by simp)) (by decide)
  filter_upwards [tendsto_mesh.eventually (hf.nearby_root hb' hr.factor_pos.ne' hs),
    eventually_gt_atTop 0] with n h hn
  exact h (isMesh_mesh hn).fst_pos.ne'

/-! ### Wind under a regular constraint -/

private lemma shear {A : Pair →L[ℝ] ℝ} (h : A ≠ 0) : ∃ r, A (r, 1) ≠ 0 := by
  by_contra! he
  apply h
  apply ContinuousLinearMap.ext
  rintro ⟨a, b⟩
  have : ((a, b) : Pair) = (a, 1) + (b - 1) • ((0, 1) : Pair) := by
    apply Prod.ext <;> simp
  rw [this, map_add, he, map_smul, he, smul_zero, add_zero]
  rfl

variable {f g : Pair → ℝ}

/-- Find an arc of zeros of the constraint on which the binding has an odd zero.
For this we shear in the binding direction, then solve for the binding. -/
private lemma arc (ho : OddZero (fun t => f (t, 0)) x)
    (hf : CAt ∞ f (x, 0)) (hne : fderiv ℝ f (x, 0) ≠ 0) :
    ∃ p : ℝ → Pair, p x = (x, 0) ∧ CAt ∞ p x ∧ (∀ᶠ t in 𝓝 x, f (p t) = 0) ∧
      OddZero (fun t => (p t).2) x := by
  obtain ⟨r, hr⟩ := shear hne
  let S (z : Pair) := (z.1 + r * z.2, z.2)
  have hS : CAt ∞ S (x, 0) :=
    (cAt_fst.add (CAt.const.mul cAt_snd)).prodMk cAt_snd
  have h0 (y : ℝ) : S (y, 0) = (y, 0) := by simp [S]
  let F := f ∘ S
  have hf' : CAt ∞ f (S (x, 0)) := by rw [h0]; exact hf
  have hF : CAt ∞ F (x, 0) := hf'.comp _ hS
  have hF0 (y) : F (y, 0) = f (y, 0) := congrArg f (h0 y)
  have hd : deriv (fun b => F (x, b)) 0 ≠ 0 := by
    have hr' : HasDerivAt (fun b => x + r * b) r 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' 0).const_mul r).const_add x
    have hd : HasDerivAt (fun b => S (x, b)) (r, 1) 0 := hr'.prodMk (hasDerivAt_id' 0)
    have h : deriv (fun b => F (x, b)) 0 = fderiv ℝ f (S (x, 0)) (r, 1) :=
      ((hf'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun b => S (x, b)) 0 hd).deriv
    rw [h, h0]
    exact hr
  obtain ⟨b, hb0, hb, he, -⟩ := hF.exists_implicit (by simp)
    ((hF0 x).trans ho.eq_zero) (fderiv_isInvertible_real hd)
  let q (t) := (t, b t)
  have hq : CAt ∞ q x := CAt.id.prodMk hb
  have hq0 : q x = (x, 0) := Prod.ext rfl hb0
  refine ⟨S ∘ q, by rw [Function.comp_apply, hq0, h0],
    CAt.comp _ (by rw [hq0]; exact hS) hq, he, ?_⟩
  -- Divide by the secant unit: b(t) = -f(t, 0) / D(t).
  let D := divLast F ∘ q
  have hD : CAt ∞ D x := CAt.comp _ (by rw [hq0]; exact hF.divLast (by simp)) hq
  have hne : D x ≠ 0 := by
    rw [show D x = divLast F (q x) from rfl, hq0, divLast_zero]
    have h : deriv (fun b => F (x, b)) 0 = fderiv ℝ F (x, 0) (0, 1) :=
      ((hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id' 0))).deriv
    rwa [← h]
  apply (ho.neg.mul (hD.inv hne) (inv_ne_zero hne)).congr
  have ht : Tendsto q (𝓝 x) (𝓝 (x, 0)) := by rw [← hq0]; exact hq.continuousAt
  filter_upwards [he, hD.continuousAt.eventually_ne hne,
    ht.eventually (ContDiffAt.eventually_smul_divLast hF.contDiffAt (by simp))] with t he hn h
  change b t * D t = F (t, b t) - F (t, 0) at h
  rw [he, zero_sub, hF0] at h
  rw [← h, mul_inv_cancel_right₀ hn]
  rfl

private lemma onto {A B : Pair →L[ℝ] ℝ} (h : A ≠ 0)
    {v} (hv : A v = 0) (hv' : B v ≠ 0) : Function.Bijective (A.prod B) := by
  obtain ⟨r, hr⟩ := shear h
  have hs : Function.Surjective (A.prod B) := by
    rintro ⟨a, b⟩
    let w := (a / A (r, 1)) • ((r, 1) : Pair)
    have hw : A w = a := (map_smul A _ _).trans (div_mul_cancel₀ _ hr)
    refine ⟨w + ((b - B w) / B v) • v, Prod.ext ?_ ?_⟩
    · change A _ = a
      rw [map_add, hw, map_smul, hv, smul_zero, add_zero]
    · change B _ = b
      rw [map_add, map_smul _ _ v, smul_eq_mul, div_mul_cancel₀ _ hv', add_sub_cancel]
  exact ⟨(LinearMap.injective_iff_surjective (f := (A.prod B).toLinearMap)).mpr hs, hs⟩

private lemma jacobian {c : ℝ → Pair} {t} (hc : DifferentiableAt ℝ c t)
    (hf : DifferentiableAt ℝ f (c t)) (hg : DifferentiableAt ℝ g (c t))
    (hne : fderiv ℝ f (c t) ≠ 0) (he : ∀ᶠ s in 𝓝 t, f (c s) = 0)
    (hd : deriv (fun s => g (c s)) t ≠ 0) :
    Function.Bijective (fderiv ℝ (fun z => (f z, g z)) (c t)) := by
  rw [(hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv]
  apply onto hne (v := deriv c t)
  · exact (hf.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he)
  · rw [← (hg.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv]
    exact hd

/-- Unfolding under a regular constraint. `f` is the constraint function,
`g` the prescribed gap, both functions of a free parameter and the binding.
Assume the constraint with binding set to zero has an odd-order zero.
Then with a long wind we get a regular solution nearby. -/
lemma wind_pair (ho : OddZero (fun t => f (t, 0)) x)
    (hf : CAt ∞ f (x, 0)) (hne : fderiv ℝ f (x, 0) ≠ 0)
    (hg : CAt ∞ g (x, 0)) (hp : Pos p)
    {s} (hs : s ∈ 𝓝 ((0 : Pair), x, (0 : ℝ))) :
    ∀ᶠ n in atTop, ∃ z : Pair, (mesh n, z) ∈ s ∧ f z = 0 ∧ z.2 = wb p (mesh n) (g z) ∧
      Function.Bijective (fderiv ℝ (fun v => (f v, v.2 - wb p (mesh n) (g v))) z) := by
  obtain ⟨c, hc0, hc, he, ho⟩ := ho.arc hf hne
  rw [← hc0] at hf hne hg
  have hg' := hg.fun_comp _ hc
  have hcv : Tendsto (fun z : Pair × ℝ => c z.2) (𝓝 (0, x)) (𝓝 (c x)) :=
    hc.continuousAt.tendsto.comp continuousAt_snd
  have hv : ∀ᶠ z in 𝓝 ((0 : Pair), x),
      (z.1, c z.2) ∈ s ∧ (∀ᶠ t in 𝓝 z.2, f (c t) = 0) ∧
      DifferentiableAt ℝ c z.2 ∧ DifferentiableAt ℝ f (c z.2) ∧
      fderiv ℝ f (c z.2) ≠ 0 ∧
      DifferentiableAt ℝ (fun v => v.2 - wb p z.1 (g v)) (c z.2) := by
    have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
    rw [← hc0] at hs
    filter_upwards [(continuousAt_fst.tendsto.prodMk_nhds hcv) hs,
      continuousAt_snd.eventually he.eventually_nhds, continuousAt_snd.eventually hc.ev,
      hcv.eventually hf.ev,
      hcv.eventually ((hf.contDiffAt.continuousAt_fderiv hi).eventually_ne hne),
      hcv.eventually hg.ev,
      (hp.safe_zero _).eventually tendsto_const_nhds continuousAt_fst
        (hg.continuousAt.tendsto.comp hcv)]
      with z hs he hc hf hne hg hsafe
    exact ⟨hs, he, hc.differentiableAt hi, hf.differentiableAt hi, hne,
      differentiableAt_snd.sub
        ((contDiffAt_wb contDiffAt_const contDiffAt_const hg hsafe).differentiableAt hi)⟩
  filter_upwards [ho.wind hg'.contDiffAt hp hv] with n hn
  obtain ⟨t, ⟨hs, he, hc, hf, hne, hg⟩, hw, hd⟩ := hn
  exact ⟨c t, hs, he.self_of_nhds, hw, jacobian hc hf hg hne he hd⟩

end OddZero
end OAI.MathematicalPhysics.NewtonianGravity.Two
