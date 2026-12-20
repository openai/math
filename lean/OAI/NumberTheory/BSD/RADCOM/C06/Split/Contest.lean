module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Energy

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology
noncomputable section

@[expose] public section

def Narrow (σ : SLaw) (δ : ℝ) : Prop :=
  ∃ t, σ.Lower t ∧ σ.Upper (t + δ)

structure Contest (G S : Type*) [MeasurableSpace G] where
  Valid : S → Prop
  left : S → SLaw
  right : S → SLaw
  law : S → FiniteMeasure G
  part : S → Set G → SLaw

end

variable {S : Type*}

private theorem small_res {f : ℝ → Set ℝ} {l : Filter ℝ} (σ : SLaw) (C : ℝ)
    (lim : Tendsto (σ.μ ∘ f) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, C * (σ.restrict (f t)).mass < ε := by
  have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_mul C
  rw [ENNReal.toReal_zero, mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with t ht
  change C * (σ.μ.restrict _).real univ < ε
  rw [measureReal_restrict_apply_univ]
  exact ht

private theorem lim_low (σ : SLaw) : Tendsto (σ.μ ∘ Iio) atBot (𝓝 0) := by
  have h : (⋂ t : ℝ, Iio t) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => lt_irrefl x (mem_iInter.mp hx x)
  rw [← measure_empty (μ := σ.μ), ← h]
  exact tendsto_measure_iInter_atBot (fun _ => measurableSet_Iio.nullMeasurableSet)
    (fun _ _ => Iio_subset_Iio) ⟨0, measure_ne_top _ _⟩

private theorem lim_high (σ : SLaw) : Tendsto (σ.μ ∘ Ici) atTop (𝓝 0) := by
  have h : (⋂ t : ℝ, Ici t) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => not_lt_of_ge (mem_iInter.mp hx (x+1))
      (lt_add_one x)
  rw [← measure_empty (μ := σ.μ), ← h]
  exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ => Ici_subset_Ici.mpr) ⟨0, measure_ne_top _ _⟩

private theorem narrow_one
    (σ : S → SLaw) (P : S → Prop) (f : S → ℝ) (C : ℝ)
    (bd : ∀ x, P x → f x ≤ C * (σ x).mass)
    (cut : ∀ x, P x → ∀ t, ∃ y z, P y ∧ P z ∧ f x ≤ f y + f z ∧
      σ y = (σ x).restrict (Ici t) ∧ σ z = (σ x).restrict (Iio t))
    {x : S} (hx : P x) (hf : 0 < f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, P y ∧ 0 < f y ∧ Narrow (σ y) δ := by
  by_contra! bad
  obtain ⟨t, ht⟩ := (small_res (σ x) C (lim_low _) hf).exists
  obtain ⟨y, z, hy, hz, hyz, ey, ez⟩ := cut x hx t
  have hfy : 0 < f y := by
    rw [← ez] at ht
    linarith only [bd z hz, hyz, ht]
  let l (n : ℕ) := t + n * δ
  have step (n : ℕ) : l (n+1) = l n + δ := by dsimp [l]; push_cast; ring
  have seq (n : ℕ) : ∃ a, P a ∧ f y ≤ f a ∧ σ a = (σ x).restrict (Ici (l n)) := by
    induction n with
    | zero => exact ⟨y, hy, le_rfl, by simpa [l]⟩
    | succ n ih =>
      obtain ⟨a, ha, hfa, ea⟩ := ih
      obtain ⟨b, c, hb, hc, hbc, eb, ec⟩ := cut a ha (l (n+1))
      refine ⟨b, hb, hfa.trans (hbc.trans (add_le_of_nonpos_right ?_)), ?_⟩
      · by_contra! hfc
        apply bad c hc hfc
        rw [ec, ea, step]
        exact ⟨l n, ae_restrict_of_ae (ae_restrict_mem measurableSet_Ici),
          (ae_restrict_mem measurableSet_Iio).mono fun _ ht => le_of_lt ht⟩
      · rw [eb, ea]
        apply SLaw.ext
        exact (Measure.restrict_restrict measurableSet_Ici).trans
          (congrArg _ (inter_eq_self_of_subset_left (Ici_subset_Ici.mpr (by rw [step]; simp [hδ.le]))))
  have hl : Tendsto l atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  obtain ⟨n, hn⟩ := (hl.eventually (small_res (σ x) C (lim_high _) hfy)).exists
  obtain ⟨a, ha, hfa, ea⟩ := seq n
  exact not_lt_of_ge (hfa.trans (bd a ha)) (ea ▸ hn)

namespace Contest

variable {G : Type*} [MeasurableSpace G] (c : Contest G S)

@[expose] public section

def total (x : S) : SLaw := c.left x * c.right x

def mass (x : S) : ℝ := (c.law x).mass

def prob [Nonempty G] (x : S) : ProbabilityMeasure G := (c.law x).normalize

structure Fork (x y z : S) : Prop where
  valid_left : c.Valid y
  valid_right : c.Valid z
  law_add : c.law x = c.law y + c.law z
  part_add {E : Set G} : MeasurableSet E → c.part x E = c.part y E + c.part z E

structure Regular : Prop where
  mass {x} : c.Valid x → c.mass x = (c.left x).mass * (c.right x).mass
  part_mass {x} {E : Set G} : c.Valid x → MeasurableSet E →
    (c.part x E).mass = c.law x E
  part_compl {x} {E : Set G} : c.Valid x → MeasurableSet E →
    c.part x E + c.part x Eᶜ = c.total x
  cut_left {x} : c.Valid x → ∀ t, ∃ y z, c.Fork x y z ∧
    c.left y = (c.left x).restrict (Ici t) ∧ c.left z = (c.left x).restrict (Iio t) ∧
    c.right y = c.right x ∧ c.right z = c.right x
  cut_right {x} : c.Valid x → ∀ t, ∃ y z, c.Fork x y z ∧
    c.right y = (c.right x).restrict (Ici t) ∧ c.right z = (c.right x).restrict (Iio t) ∧
    c.left y = c.left x ∧ c.left z = c.left x

end

public theorem mass_nonneg (x : S) : 0 ≤ c.mass x := NNReal.coe_nonneg _

variable {c} {x y z : S}

public theorem mass_add (h : c.law x = c.law y + c.law z) :
    c.mass x = c.mass y + c.mass z := by
  unfold mass
  rw [h]
  exact measureReal_add_apply

public theorem Regular.total_add (hc : c.Regular) (hx : c.Valid x) (h : c.Fork x y z) :
    c.total x = c.total y + c.total z := by
  rw [← hc.part_compl hx .univ, ← hc.part_compl h.valid_left .univ,
    ← hc.part_compl h.valid_right .univ, h.part_add .univ, h.part_add MeasurableSet.univ.compl,
    add_add_add_comm]

public theorem Regular.total_mass (hc : c.Regular) (hx : c.Valid x) :
    (c.total x).mass = c.mass x := by
  have add (σ τ : SLaw) : (σ + τ).mass = σ.mass + τ.mass := measureReal_add_apply
  rw [← hc.part_compl hx .univ, add, compl_univ, hc.part_mass hx .empty, hc.part_mass hx .univ]
  change (c.law x : Measure G).real _ + (c.law x : Measure G).real ∅ = _
  rw [measureReal_empty, add_zero]
  rfl

private theorem Regular.narrow (hc : c.Regular)
    (P : S → Prop) (f : S → ℝ) (C : ℝ)
    (bd : ∀ x, c.Valid x → P x → f x ≤ C * c.mass x)
    (cut : ∀ x y z, c.Valid x → P x → c.Fork x y z → P y ∧ P z ∧ f x ≤ f y + f z)
    (hx : c.Valid x) (hp : P x) (hf : 0 < f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, c.Valid y ∧ P y ∧ 0 < f y ∧ Narrow (c.left y) δ ∧ Narrow (c.right y) δ := by
  obtain ⟨w, ⟨hw, hpw, -⟩, hfw, hnw⟩ := narrow_one c.left
    (fun y => c.Valid y ∧ P y ∧ c.right y = c.right x) f (C * (c.right x).mass)
    (fun y ⟨hy, hpy, he⟩ => by rw [mul_right_comm, ← he, mul_assoc, ← hc.mass hy]; exact bd y hy hpy)
    (fun _ ⟨hv, hp, he⟩ t => by
      obtain ⟨y, z, h, ly, lz, ry, rz⟩ := hc.cut_left hv t
      obtain ⟨hy, hz, hadd⟩ := cut _ _ _ hv hp h
      exact ⟨y, z, ⟨h.valid_left, hy, ry.trans he⟩, ⟨h.valid_right, hz, rz.trans he⟩, hadd, ly, lz⟩)
    ⟨hx, hp, rfl⟩ hf hδ
  obtain ⟨u, ⟨hu, hpu, e⟩, hfu, hnu⟩ := narrow_one c.right
    (fun y => c.Valid y ∧ P y ∧ c.left y = c.left w) f (C * (c.left w).mass)
    (fun y ⟨hy, hpy, he⟩ => by rw [← he, mul_assoc, ← hc.mass hy]; exact bd y hy hpy)
    (fun _ ⟨hv, hp, he⟩ t => by
      obtain ⟨y, z, h, ly, lz, ry, rz⟩ := hc.cut_right hv t
      obtain ⟨hy, hz, hadd⟩ := cut _ _ _ hv hp h
      exact ⟨y, z, ⟨h.valid_left, hy, ry.trans he⟩, ⟨h.valid_right, hz, rz.trans he⟩, hadd, ly, lz⟩)
    ⟨hw, hpw, rfl⟩ hfw hδ
  exact ⟨u, hu, hpu, hfu, e ▸ hnw, hnu⟩

variable {p : ProbabilityMeasure G}

/-- The edge law is proportional to `p`, including rank-zero case. -/
@[expose] public def Matches (c : Contest G S) (p : ProbabilityMeasure G) (x : S) : Prop :=
  c.law x = (c.law x).mass • p.toFiniteMeasure

public theorem Matches.smul (hx : c.Matches p x) (k : ℝ≥0) (h : c.law y = k • c.law x) :
    c.Matches p y := by
  have hm : (c.law y).mass = k * (c.law x).mass := h ▸ FiniteMeasure.smul_apply k (c.law x) univ
  rw [Matches, hm, mul_smul, ← hx, h]

public theorem Matches.apply (hx : c.Matches p x) (E : Set G) :
    c.law x E = (c.law x).mass * p E := by
  conv_lhs => rw [hx]
  exact FiniteMeasure.smul_apply _ _ _

variable [Nonempty G]

public theorem matches_prob (c : Contest G S) (x : S) : c.Matches (c.prob x) x :=
  (c.law x).self_eq_mass_smul_normalize

public theorem Matches.prob (hx : c.Matches p x) (h : 0 < c.mass x) : c.prob x = p := by
  refine ProbabilityMeasure.eq_of_forall_apply_eq _ _ fun E hE => ?_
  have hpos : 0 < (c.law x).mass := NNReal.coe_pos.mp h
  exact mul_left_cancel₀ hpos.ne' (((c.matches_prob x).apply E).symm.trans (hx.apply E))

public theorem matches_of_eq (h : 0 < c.mass x → c.prob x = p) : c.Matches p x := by
  rcases (c.mass_nonneg x).eq_or_lt with eq|lt
  · unfold Matches
    conv_lhs => rw [c.matches_prob x]
    rw [NNReal.coe_eq_zero.mp eq.symm, zero_smul, zero_smul]
  · exact h lt ▸ c.matches_prob x

variable [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G]

@[expose] public def MaxLaw (c : Contest G S) (p : ProbabilityMeasure G) : Prop :=
  ∀ x, c.Valid x → c.mass x * energy (c.prob x) ≤ c.mass x * energy p

variable [BorelSpace G]

public theorem MaxLaw.matches_left (hp : c.MaxLaw p) (hx : c.Matches p x)
    (hy : c.Valid y) (hz : c.Valid z) (h : c.law x = c.law y + c.law z) :
    c.Matches p y := by
  refine matches_of_eq fun hpos => ?_
  have hxpos : 0 < c.mass x := (mass_add h).symm ▸
    add_pos_of_pos_of_nonneg hpos (c.mass_nonneg z)
  rw [← hx.prob hxpos, prob, prob, h]
  refine normalize_eq_of_le_energy_add _ _ ?_ hpos
  rw [← h]
  change c.mass y * energy (c.prob y) + c.mass z * energy (c.prob z) ≤
    c.mass x * energy (c.prob x)
  rw [hx.prob hxpos, mass_add h, add_mul]
  exact add_le_add (hp _ hy) (hp _ hz)

public theorem MaxLaw.matches_add (hp : c.MaxLaw p) (hx : c.Matches p x)
    (hy : c.Valid y) (hz : c.Valid z) (h : c.law x = c.law y + c.law z) :
    c.Matches p y ∧ c.Matches p z :=
  ⟨hp.matches_left hx hy hz h, hp.matches_left hx hz hy (h.trans (add_comm _ _))⟩

private def scores (c : Contest G S) : Set ℝ :=
  (fun x => energy (c.prob x)) '' {x | c.Valid x ∧ 0 < c.mass x}

private theorem Regular.narrow_score (hc : c.Regular)
    (hne : (c.scores).Nonempty) (t : ℝ) (ht : t < sSup c.scores)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ x, c.Valid x ∧ 0 < c.mass x ∧ t < energy (c.prob x) ∧
      Narrow (c.left x) δ ∧ Narrow (c.right x) δ := by
  obtain ⟨_, ⟨x, ⟨hx, hxpos⟩, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup hne ht
  obtain ⟨w, hw, -, hfw, hn⟩ := hc.narrow (fun _ => True)
    (fun y => c.mass y * (energy (c.prob y) - t)) (2 - t)
    (fun y _ _ => (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (energy_le_two (c.prob y)) t)
      (c.mass_nonneg y)).trans_eq (mul_comm _ _))
    (fun x y z _ _ h => ⟨trivial, trivial, by
      rw [mul_sub, mul_sub, mul_sub, sub_add_sub_comm, ← add_mul, ← mass_add h.law_add]
      unfold Contest.mass prob
      rw [h.law_add]
      exact sub_le_sub_right (energy_add_le _ _) _⟩)
    hx trivial (mul_pos hxpos (sub_pos.mpr hxlt)) hδ
  have hwlt := pos_of_mul_pos_right hfw (c.mass_nonneg w)
  exact ⟨w, hw, pos_of_mul_pos_left hfw hwlt.le, sub_pos.mp hwlt, hn⟩

/-- Maximizer concentrated at unit slopes for both anchors.
`hcomp` will follow from shifting, scaling and the arithmetic ultralimit property. -/
public theorem Regular.exists_max (hc : c.Regular) (hne : ∃ x, c.Valid x ∧ 0 < c.mass x)
    (hcomp : ∀ (δ : ℕ → ℝ), (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ (w : ℕ → S), (∀ n, c.Valid (w n)) → (∀ n, 0 < c.mass (w n)) →
      (∀ n, Narrow (c.left (w n)) (δ n)) → (∀ n, Narrow (c.right (w n)) (δ n)) →
      ∃ x, c.Valid x ∧ c.left x = 1 ∧ c.right x = 1 ∧
        ∃ f : Filter ℕ, f.NeBot ∧ f ≤ atTop ∧
          Tendsto (fun n => c.prob (w n)) f (𝓝 (c.prob x))) :
    ∃ x, c.Valid x ∧ c.left x = 1 ∧ c.right x = 1 ∧ c.MaxLaw (c.prob x) := by
  obtain ⟨δ, -, hδ, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let S := sSup c.scores
  choose w hw hm hen hl hr using fun n =>
    hc.narrow_score (Nonempty.image _ hne) (S - δ n)
      (sub_lt_self _ (hδ n)) (δ n) (hδ n)
  obtain ⟨x, hx, el, er, f, hf, htop, t⟩ := hcomp δ hδ lim w hw hm hl hr
  have ge : S ≤ energy (c.prob x) := by
    have l := (lim.mono_left htop).const_sub S
    rw [sub_zero] at l
    exact le_of_tendsto_of_tendsto' l ((continuous_energy.tendsto _).comp t)
      (fun n => (hen n).le)
  have bd : BddAbove c.scores := ⟨2, by rintro _ ⟨_, -, rfl⟩; exact energy_le_two _⟩
  refine ⟨x, hx, el, er, fun y hy => ?_⟩
  rcases (c.mass_nonneg y).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left ((le_csSup bd ⟨y, ⟨hy, h⟩, rfl⟩).trans ge) h.le

private theorem thin_eq (σ τ : SLaw) (hm : σ.mass = τ.mass)
    (h : ∀ K U ε, 0 < ε → Metric.thickening ε K ⊆ U → σ.μ.real K ≤ τ.μ.real U) :
    σ = τ := by
  refine SLaw.ext (Measure.eq_of_le_of_measure_univ_eq ?_
    ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hm))
  refine Measure.le_iff.mpr fun A hA => ?_
  by_contra! lt
  obtain ⟨U, hu, ho, lt'⟩ := A.exists_isOpen_lt_of_lt _ lt
  obtain ⟨K, hk, hc, lt''⟩ := Measure.InnerRegular.innerRegular hA _ lt'
  obtain ⟨ε, hε, he⟩ := hc.exists_thickening_subset_open ho (hk.trans hu)
  exact not_lt_of_ge (h _ _ _ hε he)
    ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr lt'')

private theorem mul_support {ε : ℝ} {σ τ : SLaw} (hσ : Narrow σ (ε/3))
    (hτ : Narrow τ (ε/3)) :
    ∃ t, ∀ᵐ x ∂(σ*τ).μ, x ∈ Icc t (t + 2*(ε/3)) := by
  obtain ⟨l, hl, hu⟩ := hσ
  obtain ⟨r, hr, hv⟩ := hτ
  unfold SLaw.Lower SLaw.Upper at *
  refine ⟨l+r, (ae_map_iff (by fun_prop) measurableSet_Icc).mpr
    ((Measure.ae_prod_iff_ae_ae (measurable_add measurableSet_Icc)).mpr ?_)⟩
  filter_upwards [hl, hu] with x h₁ h₂
  filter_upwards [hr, hv] with y h₃ h₄
  exact ⟨add_le_add h₁ h₃, (add_le_add h₂ h₄).trans_eq (by ring)⟩

private theorem thin_small {σ τ : SLaw} {k : ℝ≥0} {K U : Set ℝ} {ε t : ℝ}
    (hm : σ.mass = (k • τ).mass) (hs : σ.μ ≤ τ.μ)
    (hτ : ∀ᵐ x ∂τ.μ, x ∈ Icc t (t + 2*(ε/3)))
    (hε : 0 < ε) (hu : Metric.thickening ε K ⊆ U) :
    σ.μ.real K ≤ (k • τ).μ.real U := by
  by_cases h : ∃ a ∈ K, a ∈ Icc t (t + 2*(ε/3))
  · obtain ⟨a, ha, ha₁, ha₂⟩ := h
    refine (measureReal_mono (subset_univ K)).trans (hm.trans ?_).le
    unfold SLaw.mass Measure.real
    rw [SLaw.μ_smul, Measure.smul_apply, Measure.smul_apply]
    have e : τ.μ univ = τ.μ U := measure_congr (hτ.mono fun x ⟨hx₁, hx₂⟩ => by
      refine propext (iff_of_true (mem_univ x) (hu (Metric.mem_thickening_iff.mpr ⟨a, ha, ?_⟩)))
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith only [ha₁, ha₂, hx₁, hx₂, hε])
    rw [e]
  · have e : K =ᵐ[σ.μ] (∅ : Set ℝ) := ae_mono hs (hτ.mono fun x hx =>
      propext (iff_of_false (fun ha => h ⟨x, ha, hx⟩) (notMem_empty x)))
    rw [measureReal_congr e, measureReal_empty]
    exact measureReal_nonneg

/-- Conditioning estimate: the slope law on the event summand is just scaled. -/
public theorem Regular.part_eq (hc : c.Regular) (hp : c.MaxLaw p)
    (hx : c.Valid x) (hm : c.Matches p x) {E : Set G} (hE : MeasurableSet E) :
    c.part x E = (p E) • c.total x := by
  have mass {y} (hy : c.Valid y) (h : c.Matches p y) :
      (c.part y E).mass = (p E • c.total y).mass := by
    rw [hc.part_mass hy hE, h.apply E, NNReal.coe_mul, mul_comm]
    change _ * c.mass y = _
    rw [← hc.total_mass hy]
    generalize p E = k
    simp [SLaw.mass, Measure.real]
  refine thin_eq _ _ (mass hx hm) fun K U ε hε hu => ?_
  by_contra! lt
  obtain ⟨y, hy, hmy, pos, hl, hr⟩ := hc.narrow (c.Matches p)
    (fun y => (c.part y E).μ.real K - (p E • c.total y).μ.real U) 1
    (fun y hy _ => by
      refine sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg ?_ measureReal_nonneg)
      refine (measureReal_mono (subset_univ K)).trans ?_
      change (c.part y E).mass ≤ _
      rw [hc.part_mass hy hE, one_mul]
      exact measureReal_mono (subset_univ E))
    (fun _ _ _ hx hm h => by
      obtain ⟨my, mz⟩ := hp.matches_add hm h.valid_left h.valid_right h.law_add
      refine ⟨my, mz, ?_⟩
      rw [h.part_add hE, hc.total_add hx h, smul_add, SLaw.μ_add, SLaw.μ_add,
        measureReal_add_apply, measureReal_add_apply, add_sub_add_comm])
    hx hm (sub_pos.mpr lt) (show 0 < ε/3 by positivity)
  obtain ⟨_, ht⟩ := mul_support hl hr
  refine not_lt_of_ge (thin_small (mass hy hmy) ?_ ht hε hu) (sub_pos.mp pos)
  rw [← hc.part_compl hy hE, SLaw.μ_add]
  exact fun _ => le_self_add

end Contest
end
end OAI.NumberTheory.BSD.RADCOM.Split
