module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Delta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.Unfold

/-!
# Density coincidences and costs

Almost surely the density of a seam doesn't coincide with a given
positive profile at any Weil label. This gives pointwise slack. Also y-cost calculation:
the y-cost from the density profile times y-delta integrates to
the second seam mass. We can approximate pointwise from above
by a profile in a fixed finite set with arbitrarily small excess
in cost.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
open P2 MeasureTheory Filter
variable {p : Nat.Primes}

namespace EdgeProfile

private lemma ae_exp_ne (p : Nat.Primes) (f : ℝ → ℝ) (hf : Measurable f)
    (c : ℝ) (hc : c ≠ 0) :
    ∀ᵐ z : PhasePair p, Real.exp z.1.time * f (z.2.time - z.1.time) ≠ c := by
  have h : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), Real.exp z.2 * f z.1 ≠ c := by
    rw [Measure.ae_prod_iff_ae_ae]
    swap
    · exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
    refine Eventually.of_forall fun t => ?_
    simp only [ae_iff, not_not]
    refine Set.Subsingleton.measure_zero ?_ volume
    intro x hx y hy
    exact Real.exp_injective <| mul_right_cancel₀
      (right_ne_zero_of_mul (ne_of_eq_of_ne hx hc)) (Eq.trans hx (Eq.symm hy))
  have h' := (measurePreserving_prod_sub _ _).quasiMeasurePreserving.ae
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  have ac : Phase.uniform p 0 ≪ volume :=
    Measure.absolutelyContinuous_restrict.smul_left _
  exact (Phase.measurePreserving_time.prod Phase.measurePreserving_time).quasiMeasurePreserving.ae
    ((ac.prod ac).ae_le h')

lemma ae_density_skips (p : Nat.Primes) (E : Seam) (c : ℝ) (hc : c ≠ 0) :
    ∀ᵐ z : PhasePair p, ∀ w, E.density z w ≠ c := by
  obtain ⟨F,h⟩ := E.level
  let g := Set.rangeSplitting (F.res : GQ → F.G)
  have ae : ∀ᵐ z : PhasePair p, ∀ d : ℤ, ∀ i : Set.range (F.res : GQ → F.G),
      Real.exp z.1.time * E ⟨-(z.2.time - z.1.time) + d * Phase.period p, g i⟩ ≠ c := by
    rw [ae_all_iff]
    intro d
    rw [ae_all_iff]
    intro i
    exact ae_exp_ne p (fun t => E ⟨-t + d * Phase.period p, g i⟩)
      (E.measurable.comp (TimeType.continuous_mk (by fun_prop) continuous_const).measurable) c hc
  filter_upwards [ae] with z hz
  intro w
  let i := Set.rangeFactorization (F.res : GQ → F.G) (Phase.label z w).g
  have e : E (Phase.label z w) =
      E ⟨-(z.2.time - z.1.time) + w.deg * Phase.period p, g i⟩ :=
    h (TimeType.ext (by simp) (Set.apply_rangeSplitting _ i).symm)
  rw [Seam.density, e]
  exact hz w.deg i

lemma ae_density_ne (h : EdgeProfile p) (E : Seam) :
    ∀ᵐ z, ∀ w, h w ≠ 0 → E.density z w ≠ h w := by
  have H : ∀ᵐ z : PhasePair p, ∀ c ∈ Set.range h \ {0}, ∀ w, E.density z w ≠ c :=
    (eventually_all_finite (h.finite_range.sdiff)).mpr fun c hc => ae_density_skips p E c hc.2
  filter_upwards [H] with z hz
  exact fun w hw => hz (h w) ⟨⟨w,rfl⟩,hw⟩ w

lemma Covers.ae_scale {h : EdgeProfile p} {E : Seam} {s : Set (PhasePair p)} (H : h.Covers E s) :
    ∀ᵐ z, z ∈ s → ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ z ∈ (h.scale t).overSet E := by
  filter_upwards [H,h.ae_density_ne E] with z hz he
  intro hs
  have lt (w) (hw : w ∈ h.support) : E.density z w / h w < 1 :=
    (div_lt_one (h.mem_support.mp hw)).mpr ((hz hs w).lt_of_ne (he w hw))
  obtain ⟨u,hu,hb⟩ : ∃ u : ℝ, u < 1 ∧ ∀ w ∈ h.support, E.density z w / h w ≤ u :=
    IsCompact.exists_forall_le' (α := OrderDual ℝ) h.compact
      ((E.density_loc z).continuous.continuousOn.div h.continuous.continuousOn
        (fun _ hw => hw)) lt
  refine ⟨max u 0, le_max_right .., max_lt hu zero_lt_one, fun w => ?_⟩
  rw [scale_apply h (le_max_right ..)]
  by_cases hw : h w = 0
  · simpa [hw] using hz hs w
  · exact (div_le_iff₀ ((h.nonneg w).lt_of_ne' hw)).mp ((hb w hw).trans (le_max_left ..))

variable (h k : EdgeProfile p)

/-- Cost in y-exponents of sampled products. -/
def yCost : ℝ := ∫ w, (p : ℝ)^w.deg * h w

lemma integrable_yCost : Integrable (fun w => (p : ℝ)^w.deg * h w) := by
  have hcont : Continuous (fun w : WeilGroup p => (p : ℝ)^w.deg) :=
    (continuous_of_discreteTopology (f := fun i : ℤ => (p : ℝ)^i)).comp WeilGroup.continuous_deg
  exact (hcont.mul h.continuous).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact h.compact (Function.support_mul_subset_right ..))

lemma yCost_nonneg : 0 ≤ h.yCost :=
  integral_nonneg fun w => mul_nonneg (by positivity) (h.nonneg _)

lemma yCost_mono {h k : EdgeProfile p} (hle : h ≤ k) : h.yCost ≤ k.yCost :=
  integral_mono h.integrable_yCost k.integrable_yCost fun w =>
    mul_le_mul_of_nonneg_left (hle w) (by positivity)

lemma yCost_scale {s : ℝ} (hs : 0 ≤ s) : (h.scale s).yCost = s * h.yCost := by
  simp [yCost, scale_apply _ hs, mul_left_comm _ s, integral_const_mul]


variable (E : Seam) (he : 0 ≤ E) (hc : E.Compact)

/-- Physical y-cost for a box at a phase pair. -/
def cost (z : PhasePair p) :=
  z.2.delta * (E.profile he hc z).yCost

lemma cost_nonneg (z : PhasePair p) : 0 ≤ cost E he hc z :=
  mul_nonneg z.2.delta_pos.le (yCost_nonneg _)

lemma cost_eq (z : PhasePair p) :
    cost E he hc z = Phase.foldAt (fun t => t.R * E t) z.2 z.1 := by
  unfold cost yCost Phase.foldAt
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1
  funext w
  change z.2.delta * ((p : ℝ)^w.deg * (Real.exp z.1.time * E (Phase.label z w))) =
    Phase.period p * ((Phase.label z w).R * E (Phase.label z w))
  rw [TimeType.R, Phase.label_t, Real.exp_add, sub_eq_add_neg, Real.exp_add]
  rw [Phase.period, ← Real.log_zpow, Real.exp_log
    (show 0 < (p : ℝ)^w.deg from zpow_pos (by exact_mod_cast p.2.pos) _)]
  unfold Phase.delta Phase.period
  ring

lemma measurable_cost : Measurable (cost (p := p) E he hc) := by
  have hg : Measurable (fun zw : PhasePair p × WeilGroup p =>
      (p : ℝ)^zw.2.deg * E.density zw.1 zw.2) :=
    ((measurable_of_countable (fun i : ℤ => (p : ℝ)^i)).comp
      (WeilGroup.continuous_deg.measurable.comp measurable_snd)).mul
      (by fun_prop)
  exact (by fun_prop : Measurable (fun z : PhasePair p => z.2.delta)).mul
    hg.stronglyMeasurable.integral_prod_right'.measurable

lemma cost_slice (r : Phase p) : ∫ q, cost E he hc (q,r) = E.nu := by
  simp only [cost_eq]
  exact Phase.integral_foldAt E.integrable_R _

lemma integrable_cost : Integrable (cost (p := p) E he hc) := by
  apply (integrable_prod_iff' (measurable_cost _ _ _).aestronglyMeasurable).mpr
  constructor
  · simp only [cost_eq]
    exact Eventually.of_forall (Phase.integrable_foldAt E.integrable_R)
  · simp_rw [Real.norm_of_nonneg (cost_nonneg ..), cost_slice]
    exact integrable_const _

lemma integral_cost (p : Nat.Primes) :
    ∫ z : PhasePair p, cost E he hc z = E.nu := by
  refine (integral_prod_symm _ (integrable_cost ..)).trans ?_
  simp [cost_slice]

lemma bounded_density (p : Nat.Primes) :
    ∃ C : ℝ, ∀ z : PhasePair p, ∀ w, E.density z w ≤ C := by
  obtain ⟨a,ha,C,h⟩ := E.tail
  have H (x : TimeAxis) : |E x| ≤ C := by
    have hk : 0 ≤ a * |x.t| + x.t / 2 := by
      nlinarith [abs_nonneg x.t, neg_le_abs x.t]
    exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp hk)).trans
      (Profile.Bound.iff'.mp h x)
  refine ⟨Real.exp (Phase.period p) * C, fun z w => ?_⟩
  exact mul_le_mul_of_nonneg (Real.exp_le_exp.mpr z.1.time_mem.2.le)
    ((le_abs_self _).trans (H _)) (Real.exp_pos _).le ((abs_nonneg _).trans (H 1))

def round (r : ℝ) (hr : 0 < r) (h : EdgeProfile p) : EdgeProfile p where
  toFun w := (⌈h w / r⌉₊ : ℝ) * r
  nonneg' _ := mul_nonneg (by positivity) hr.le
  loc' := h.loc.comp (fun c => (⌈c / r⌉₊ : ℝ) * r)
  compact' := h.compact.of_isClosed_subset
    ((h.loc.comp (fun c => (⌈c / r⌉₊ : ℝ) * r)) {0}).isClosed_compl (by
      intro w hw e
      exact hw (by simp [e]))

lemma le_round (r : ℝ) (hr : 0 < r) (h : EdgeProfile p) :
    h ≤ round r hr h := fun _ => (div_le_iff₀ hr).mp (Nat.le_ceil _)

lemma round_le (r : ℝ) (hr : 0 < r) (h : EdgeProfile p) (w) :
    round r hr h w ≤ h w + r :=
  (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (div_nonneg (h.nonneg w) hr.le)).le hr.le).trans
    (by rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul])

include hc in
lemma finite_trace (p : Nat.Primes) :
    (Set.range (fun w : WeilGroup p => (E.density · w))).Finite := by
  obtain ⟨K,hK,h⟩ := E.density_on_compact p hc
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine ((E.density_loc_all.comp_continuous
    (continuous_subtype_val (p := (· ∈ K)))).range_finite.insert 0).subset ?_
  rintro _ ⟨w,rfl⟩
  by_cases hw : w ∈ K
  · exact Or.inr ⟨⟨w,hw⟩,rfl⟩
  · exact Or.inl (funext fun z => by_contra fun e => hw (h z e))

private lemma finite_of_code {X Y Z : Type*} [Finite Z] {f : X → Y} (k : X → Z)
    (h : ∀ x y, k x = k y → f x = f y) : (Set.range f).Finite :=
  (Set.finite_range (f ∘ Set.rangeSplitting k)).subset (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,h _ _ (Set.apply_rangeSplitting k (Set.rangeFactorization k x))⟩)

lemma finite_round (p : Nat.Primes) (r : ℝ) (hr : 0 < r) :
    (Set.range (fun z : PhasePair p => round r hr (E.profile he hc z))).Finite := by
  obtain ⟨C,hC⟩ := bounded_density E p
  let tr := fun w : WeilGroup p => (E.density · w)
  let : Finite (Set.range tr) := (finite_trace E hc p).to_subtype
  let k := fun z : PhasePair p => fun t : Set.range tr =>
    (⟨⌈t.val z / r⌉₊, by
      rcases t with ⟨_,w,rfl⟩
      exact Nat.lt_succ_of_le
        (Nat.ceil_mono (div_le_div_of_nonneg_right (hC z w) hr.le))⟩ : Fin (⌈C / r⌉₊ + 1))
  refine finite_of_code k fun z z' e => ext fun w => ?_
  exact congrArg (fun g : Set.range tr → Fin _ =>
    ((g (Set.rangeFactorization tr w)).val : ℝ) * r) e

lemma finite_approx (p : Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set (EdgeProfile p), S.Finite ∧ ∀ z, ∃ h ∈ S,
      z ∈ h.overSet E ∧ h.yCost < (E.profile he hc z).yCost + ε := by
  obtain ⟨K,hK,h⟩ := E.density_on_compact p hc
  let f := K.indicator (fun w => (p : ℝ)^w.deg)
  have hi : Integrable f :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (((continuous_of_discreteTopology (f := fun i : ℤ => (p : ℝ)^i)).comp
        WeilGroup.continuous_deg).continuousOn.integrableOn_compact hK)
  have hi0 : 0 ≤ ∫ w, f w :=
    integral_nonneg (Set.indicator_nonneg (fun w _ => by positivity))
  obtain ⟨r,hr,hle⟩ := exists_between (div_pos hε (show 0 < (∫ w, f w) + 1 by linarith))
  refine ⟨_, finite_round E he hc p r hr, fun z => ?_⟩
  let k := E.profile he hc z
  refine ⟨round r hr k, ⟨z,rfl⟩, le_round r hr k, ?_⟩
  have ht : r * (∫ w, f w) < ε := by
    rw [lt_div_iff₀ (by positivity)] at hle
    linarith
  change (round r hr k).yCost < k.yCost + ε
  refine lt_of_le_of_lt ?_ (by gcongr : k.yCost + r * (∫ w, f w) < k.yCost + ε)
  rw [yCost, yCost, ← integral_const_mul, ← integral_add k.integrable_yCost (hi.const_mul r)]
  apply integral_mono (integrable_yCost _) (k.integrable_yCost.add (hi.const_mul r))
  intro w
  change _ ≤ _ + r * f w
  by_cases hw : w ∈ K
  · rw [show f w = (p : ℝ)^w.deg from Set.indicator_of_mem hw _, mul_comm r, ← mul_add]
    exact mul_le_mul_of_nonneg_left (round_le ..) (by positivity)
  · have heq : k w = 0 := by_contra fun h' => hw (h z h')
    have heq' : round r hr k w = 0 := by
      change (⌈k w / r⌉₊ : ℝ) * r = 0
      simp [heq]
    simp [heq', heq, f, hw]

end EdgeProfile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
