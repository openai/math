module

public import OAI.NumberTheory.RankCircuits.Momentum.Defs
import OAI.NumberTheory.RankCircuits.Momentum
public import OAI.NumberTheory.RankCircuits.Spectrum.Action
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Timbre

open Set Filter Topology MeasureTheory
open RankCircuits Spectrum Momentum
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- As in RankCircuits.Virtual.wall_null; avoid importing the bank/split theory.
lemma ae_wall {u : E} (hu : u ≠ 0) (b : ℝ) :
    ∀ᵐ k ∂Λ E, ⟪u,k⟫ ≠ b := by
  let wall : AffineSubspace ℝ E := ⟨{k | ⟪u,k⟫ = b}, by
    intro c x y z hx hy hz
    simp only [mem_ofPred_eq,vsub_eq_sub,vadd_eq_add] at *
    rw [inner_add_right,inner_smul_right,inner_sub_right,hx,hy,hz]
    ring⟩
  rw [ae_iff]
  simp only [ne_eq,not_not]
  refine ac_Λ E (Measure.addHaar_affineSubspace _ wall ?_)
  intro h
  have he (k : E) : ⟪u,k⟫ = b := show k ∈ wall from by rw [h]; trivial
  exact hu (inner_self_eq_zero.mp (by rw [he,← he 0,inner_zero_right]))

lemma lambda_small {s : Set E} (hs : sᶜ ∈ 𝓝 (0 : E)) : Λ E s < ⊤ := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hs
  refine lt_of_le_of_lt (measure_mono ?_) (Λ_tail_lt_top E (half_pos hr))
  intro x hx
  exact (half_lt_self hr).trans_le (not_lt.mp fun hx' => h (by simpa) hx)

lemma lambda_cell {s : Set E} (hs : IsCell s) (h0 : 0 ∉ s) : Λ E s < ⊤ :=
  lambda_small (mem_interior_iff_mem_nhds.mp (by rw [interior_compl]; exact fun h => h0 (hs.closedAt_zero h)))

lemma lambda_bounded {f : E → ℝ} (hf : Continuous f) (h : f 0 < 0)
    {C} (hu : ∀ x, f x ≤ C) : Integrable (fun x => max (f x) 0) (Λ E) := by
  let s := {x | 0 < f x}
  have hs : Λ E s < ⊤ := lambda_small <| (hf.continuousAt.eventually
    (gt_mem_nhds h)).mono (fun _ hx => not_lt.mpr (le_of_lt hx))
  have hi : Integrable (s.indicator (fun _ => max C 0)) (Λ E) :=
    (integrable_indicator_iff (measurableSet_lt measurable_const hf.measurable)).mpr
      (integrableOn_const hs.ne)
  refine hi.mono' (hf.max continuous_const).aestronglyMeasurable <| Eventually.of_forall fun x => ?_
  by_cases hx : 0 < f x
  · rw [indicator_of_mem (show x ∈ s from hx)]
    cash [hu x]
  · rw [indicator_of_notMem (show x ∉ s from hx)]
    cash

open TopologicalSpace

private lemma seq_max {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (P : (X → ℝ) → Prop)
    (hc : ∀ g, P g → Continuous g)
    (hs : ∀ g k, P g → P k → P (fun x => max (g x) (k x)))
    {g₀} (hp : P g₀) :
    ∃ g : ℕ → X → ℝ, (∀ n, P (g n)) ∧ (∀ n x, g₀ x ≤ g n x) ∧
      ∀ x r, (∃ k, P k ∧ r < k x) → ∀ᶠ n in atTop, r < g n x := by
  let U (k : Subtype P) : Set (X × ℝ) := {z | z.2 < k.1 z.1}
  obtain ⟨s, count, cover⟩ := isOpen_iUnion_countable U
    (fun k => isOpen_lt continuous_snd ((hc _ k.property).comp continuous_fst))
  obtain ⟨f, hf⟩ := (count.insert ⟨_,hp⟩).exists_eq_range (insert_nonempty ..)
  let g : ℕ → X → ℝ := Nat.rec g₀ (fun n g x => max (g x) ((f n).1 x))
  have mg : Monotone g := monotone_nat_of_le_succ fun n x => le_max_left ..
  refine ⟨g, fun n => ?_, fun n x => mg (Nat.zero_le n) x, ?_⟩
  · induction n with
    | zero => exact hp
    | succ n ih => exact hs _ _ ih (f n).property
  · rintro x r ⟨k, hk, h⟩
    have mem : (x,r) ∈ ⋃ i ∈ s, U i := cover.symm ▸ mem_iUnion.mpr ⟨⟨k,hk⟩, h⟩
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp mem
    obtain ⟨m, rfl⟩ : i ∈ range f := by rw [← hf]; exact mem_insert_of_mem _ hi
    filter_upwards [eventually_ge_atTop (m+1)] with n hn
    exact lt_of_lt_of_le hi' ((le_max_right ..).trans (mg hn x))

/-- Truncate a `max`-closed family of available profiles to one that meets
a slightly relaxed budget for placing a new request. -/
lemma exists_profile_lambda
    (P : (E → ℝ) → Prop)
    (hc : ∀ g, P g → Continuous g)
    (hs : ∀ g k, P g → P k → P (fun x => max (g x) (k x)))
    (hb : ∃ a, P (fun _ => a))
    {f H : E → ℝ} (cf : Continuous f) (bf : BddAbove (range f))
    (hz : ∃ g, P g ∧ f 0 < g 0)
    (iH : Integrable H (Λ E))
    (pay : ∀ᵐ x ∂Λ E, 0 ≤ H x ∧ ∀ r < f x - H x, ∃ g, P g ∧ r < g x)
    {c : ℝ} (budget : ∫ x, H x ∂Λ E < c) :
    ∃ g, P g ∧ f 0 < g 0 ∧
      Integrable (fun x => max (f x - g x) 0) (Λ E) ∧
      ∫ x, max (f x - g x) 0 ∂Λ E ≤ c := by
  obtain ⟨a, ha⟩ := hb
  obtain ⟨k, hk, hk0⟩ := hz
  obtain ⟨b, hb⟩ := bf
  let v (g : E → ℝ) (x) := max (f x - g x) 0
  let g₀ x := max (k x) a
  have pg : P g₀ := hs _ _ hk ha
  have gz : f 0 < g₀ 0 := hk0.trans_le (le_max_left ..)
  have iv : Integrable (v g₀) (Λ E) :=
    lambda_bounded (cf.sub (hc _ pg)) (sub_neg.mpr gz) (C := b - a)
      fun x => sub_le_sub (hb (mem_range_self _)) (le_max_right ..)
  obtain ⟨g, good, up, exh⟩ := seq_max P hc hs pg
  have bd (n) (x) : ‖v (g n) x‖ ≤ v g₀ x := by unfold v; cash [up n x]
  have ig (n) : Integrable (v (g n)) (Λ E) := iv.mono'
    ((cf.sub (hc _ (good n))).max continuous_const).aestronglyMeasurable
    (Eventually.of_forall (bd n))
  let w n x := max (H x) (v (g n) x)
  have iw (n) : Integrable (w n) (Λ E) := iH.sup (ig n)
  have lim : Tendsto (fun n => ∫ x, w n x ∂Λ E) atTop (𝓝 (∫ x, H x ∂Λ E)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (iw n).1)
      (iH.add iv) (fun n => ?_) ?_
    · filter_upwards [pay] with x hx
      change ‖max _ _‖ ≤ H x + _
      cash [hx.1, bd n x]
    · filter_upwards [pay] with x hx
      refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (le_max_left ..), ?_⟩
      intro r hr
      filter_upwards [exh x (f x - r) (hx.2 _ (by cash))] with n hn
      unfold w v
      cash [hx.1]
  obtain ⟨n, hn⟩ := (lim.eventually (ge_mem_nhds budget)).exists
  exact ⟨_, good n, gz.trans_le (up n 0), ig n,
    (integral_mono (ig n) (iw n) (fun _ => le_max_right ..)).trans hn⟩

lemma exists_profile
    (P : (E → ℝ) → Prop)
    (hc : ∀ g, P g → Continuous g)
    (hs : ∀ g k, P g → P k → P (fun x => max (g x) (k x)))
    (hb : ∃ a, P (fun _ => a))
    {f H : E → ℝ} (cf : Continuous f) (bf : BddAbove (range f))
    (hz : ∃ g, P g ∧ f 0 < g 0)
    (iH : Integrable H (Λ E))
    (pay : ∀ᵐ x ∂Λ E, 0 ≤ H x ∧ ∀ r < f x - H x, ∃ g, P g ∧ r < g x)
    {c : ℝ} (budget : ∫ x, H x ∂Λ E < c) :
    ∃ g, P g ∧ f 0 < g 0 ∧ ∀ t : ℝ,
      Integrable (fun x => max (f x - g x) 0) (ν E t) ∧
      ∫ x, max (f x - g x) 0 ∂ν E t ≤ c := by
  obtain ⟨g,p,z,i,h⟩ := exists_profile_lambda P hc hs hb cf bf hz iH pay budget
  exact ⟨g,p,z,fun _ => ⟨i.mono_measure (ν_le_Λ _ _),
    (integral_mono_measure (ν_le_Λ _ _) (Eventually.of_forall fun _ => le_max_right ..) i).trans h⟩⟩

/-- Finite-temperature allowance for excess. -/
def Budget (t : ℝ) (f : E → ℝ) (a : ℝ) : Prop :=
  Integrable (fun x => max (f x) 0) (ν E t) ∧ ∫ x, max (f x) 0 ∂ν E t ≤ a

lemma Budget.mono {t a b} {f g : E → ℝ} (h : Budget t f a) (c : Continuous g)
    (lt : ∀ x, g x ≤ max (f x) 0) (u : a ≤ b) : Budget t g b := by
  have i := h.1.mono' (c.max (@continuous_const _ _ _ _ 0)).aestronglyMeasurable
    (Eventually.of_forall fun x => by cash [lt x])
  exact ⟨i, (integral_mono i h.1 (fun x => max_le (lt x) (le_max_right ..))).trans (h.2.trans u)⟩

/-- Spikes away from zero are affordable by choosing sufficiently steep slopes. -/
lemma budget_spike {u : E} (hu : u ≠ 0) {b} (hb : b ≠ (0 : ℝ)) (t a) {c}
    (hc : 0 < c) : ∃ m ≥ t, Budget t (fun q => a - m * |⟪u,q⟫ - b|) c := by
  let f m q := m * |⟪u,q⟫ - b|
  have high (q) (h : ⟪u,q⟫ ≠ b) (r) : ∃ g ∈ range f, r < g q := by
    have p := abs_pos.mpr (sub_ne_zero.mpr h)
    refine ⟨f ((r+1)/|⟪u,q⟫ - b|), mem_range_self _, ?_⟩
    unfold f
    rw [div_mul_cancel₀ _ p.ne']
    cash
  have H := exists_profile (· ∈ range f)
    (by rintro _ ⟨m, rfl⟩; unfold f; fun_prop)
    (by
      rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
      refine ⟨max m n, ?_⟩
      ext; unfold f; cash)
    ⟨0, 0, by ext; simp [f]⟩ (f := fun _ => a) continuous_const
    (by simp) (high 0 (by simpa using Ne.symm hb) a)
    (integrable_zero _ _ _)
    ((ae_wall hu b).mono fun q h => ⟨le_rfl, fun r _ => high q h r⟩) (c := c) (by simpa)
  obtain ⟨_, ⟨m, rfl⟩, _, h⟩ := H
  have budget : Budget t (fun q => a - m * |⟪u,q⟫ - b|) c := h t
  refine ⟨max m t, le_max_right .., budget.mono (by fun_prop) (fun q => ?_) le_rfl⟩
  cash

/-- Pushing the height superlinearly makes tails of old taps affordable. -/
lemma budget_tail (u : E) (a) {c} (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, Budget t (fun q => ⟪u,q⟫ + a - 2*t^2) c := by
  open Real in
  have lim : Tendsto (fun t : ℝ => ‖u‖ * -log (1 - exp (-(t / ‖u‖)))) atTop (𝓝 0) := by
    by_cases hu : u = 0
    · simp [hu]
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (norm_pos_iff.mpr hu))
    simpa using ((h.const_sub 1).log (by norm_num)).neg.const_mul ‖u‖
  filter_upwards [eventually_ge_atTop (1+|a|), lim.eventually (ge_mem_nhds hc)]
    with t ht he
  have pos : 0 < t := by cash
  have budget : Budget t (fun q => ⟪u,q⟫ - t^2) c := by
    unfold Budget
    simp_rw [max_comm _ (0:ℝ)]
    refine ⟨integrable_hinge_ν _ (by positivity) pos, ?_⟩
    rw [integral_hinge_ν _ (by positivity) pos, show t^2 / (t * ‖u‖) = t / ‖u‖ by cash]
    exact he
  exact budget.mono (by fun_prop) (fun q => by cash) le_rfl


section Separation

open scoped Pointwise

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One-step Farkas with Slater condition. -/
lemma relax_half {U : Set E} (hU : Convex ℝ U) {u : E} {b}
    (ok : (U ∩ half u b).Nonempty)
    {v : E} {d a} (h : ∀ q ∈ U ∩ half u b, ⟪v,q⟫ + d ≤ a) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ q ∈ U, ⟪v,q⟫ + d - t*(⟪u,q⟫ - b) ≤ a := by
  have closed (q) (hq : q ∈ U) (le : ⟪u,q⟫ ≤ b) : ⟪v,q⟫ + d ≤ a := by
    obtain ⟨r,hr,hr'⟩ := ok
    have hr' := mem_half.mp hr'
    let f (s : ℝ) := ⟪v,(1-s) • q + s • r⟫ + d
    suffices f 0 ≤ a by simpa [f]
    refine le_of_tendsto ((show Continuous f by unfold f; fun_prop).continuousWithinAt
      (s := Ioi 0)) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    obtain ⟨hs,hs'⟩ := hs
    refine h _ ⟨hU hq hr (by cash) hs.le (by cash), ?_⟩
    rw [mem_half, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    cash
  let k (q : E) := (⟪v,q⟫ + d - a) / (⟪u,q⟫ - b)
  let s := k '' (U ∩ half u b)
  have ne : s.Nonempty := ok.image _
  have low : 0 ∈ lowerBounds s := by
    rintro _ ⟨q,hq,rfl⟩
    unfold k; cash [h q hq, mem_half.mp hq.2]
  refine ⟨sInf s, le_csInf ne (fun _ hx => low hx), fun q hq => ?_⟩
  rcases lt_trichotomy ⟪u,q⟫ b with hq' | hq' | hq'
  · have le : sInf s ≤ k q := csInf_le ⟨_, low⟩ ⟨_, ⟨hq,hq'⟩, rfl⟩
    unfold k at le; cash
  · cash [closed q hq hq'.le]
  · suffices le : k q ≤ sInf s by unfold k at le; cash
    refine le_csInf ne ?_
    rintro _ ⟨r,⟨hr,hr'⟩,rfl⟩
    have hr' := mem_half.mp hr'
    let c := (b - ⟪u,r⟫) / (⟪u,q⟫ - ⟪u,r⟫)
    have c0 : 0 ≤ c := by unfold c; cash
    have c1 : 0 ≤ 1-c := by unfold c; cash
    have le := closed _ (hU hq hr c0 c1 (by cash))
    simp only [inner_add_right, real_inner_smul_right, c] at le
    have := le (by cash)
    have key : (b - ⟪u,r⟫)*(⟪v,q⟫ + d - a) + (⟪u,q⟫-b)*(⟪v,r⟫ + d - a) ≤ 0 := by cash
    unfold k
    rw [← neg_div_neg_eq (⟪v,r⟫ + _ - _), div_le_div_iff₀ (by cash) (by cash)]
    cash

lemma split_intercept {U V : Set E} (hu : U.Nonempty) (hv : V.Nonempty)
    {w : E} {a b d} (h : ∀ q ∈ U + V, ⟪w,q⟫ + d ≤ a + b) :
    ∃ c : ℝ, (∀ q ∈ U, ⟪w,q⟫ + c ≤ a) ∧ (∀ q ∈ V, ⟪w,q⟫ + (d-c) ≤ b) := by
  let s := (fun q => a - ⟪w,q⟫) '' U
  have lb {y} (hy : y ∈ V) : ⟪w,y⟫ + d - b ∈ lowerBounds s := by
    rintro _ ⟨x,hx,rfl⟩
    have hx := h _ (add_mem_add hx hy)
    rw [inner_add_right] at hx
    cash
  refine ⟨sInf s, fun q hq => ?_, fun q hq => ?_⟩
  · have le : sInf s ≤ a - ⟪w,q⟫ := csInf_le ⟨_, lb hv.some_mem⟩ ⟨_, hq, rfl⟩
    cash
  · have le : ⟪w,q⟫ + d - b ≤ sInf s := le_csInf (hu.image _) fun _ hx => lb hq hx
    cash

end Separation

/-- Frequencies tested for a center reading: zero, plus almost all. -/
def ears (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Filter E :=
  pure 0 ⊔ ae (Λ E)

lemma ears_iff {P : E → Prop} :
    (∀ᶠ q in ears E, P q) ↔ P 0 ∧ ∀ᵐ q ∂Λ E, P q :=
  eventually_sup

lemma ears_cut {U : Set E} {u b} (h : IsCut U u b) :
    ∀ᶠ q in ears E, q ∈ U → ⟪u,q⟫ ≠ b :=
  ears_iff.mpr ⟨fun h0 => by simpa using (h.allowed h0).symm,
    (ae_wall h.dir b).mono fun _ hx _ => hx⟩

lemma ears_gap {U : Set E} (h : IsCell U) :
    ∀ᶠ q in ears E, q ∉ U → ∃ u b, (∀ r ∈ U, ⟪u,r⟫ ≤ b) ∧ b < ⟪u,q⟫ := by
  induction h with
  | univ => simp
  | empty => exact Eventually.of_forall fun _ _ => ⟨0,-1, by simp⟩
  | @cut U h u b hu h0 ih =>
    filter_upwards [ih, ears_cut ⟨h,hu,h0⟩] with q ih hq h
    by_cases hx : q ∈ U
    · exact ⟨u, b, fun _ hr => le_of_lt (mem_half.mp hr.2),
        lt_of_le_of_ne (not_lt.mp fun hr => h ⟨hx,hr⟩) (Ne.symm (hq hx))⟩
    · obtain ⟨v,c,hv,hc⟩ := ih hx
      exact ⟨v, c, fun r hr => hv r hr.1, hc⟩

lemma ears_cross {S : Scene} {F G : Frame S} {U V} (h : Tandem false F G U V) :
    ∀ᶠ q in ears G.M, q ∉ V →
      ∃ u v b, F.site u = G.site v ∧ (∀ r ∈ U, ⟪u,r⟫ ≤ b) ∧ b < ⟪v,q⟫ := by
  induction h with
  | univ => simp
  | @cut U V h x y b hx hy he _ ih =>
    filter_upwards [ih, ears_cut hy] with q ih hq h
    by_cases hq' : q ∈ V
    · exact ⟨x, y, b, he, fun _ hr => le_of_lt (mem_half.mp hr.2),
        lt_of_le_of_ne (not_lt.mp fun hr => h ⟨hq',hr⟩) (Ne.symm (hq hq'))⟩
    · obtain ⟨u,v,c,e,hv,hc⟩ := ih hq'
      exact ⟨u, v, c, e, fun r hr => hv r hr.1, hc⟩

end OAI.NumberTheory.BSD.C02.Timbre
