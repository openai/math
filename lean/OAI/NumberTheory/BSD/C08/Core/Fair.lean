module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set

namespace OAI.NumberTheory.BSD.C08

/-- Integrations on the slices of a space of samples. -/
structure SliceCost (S : Type*) where
  param : S → ℝ
  up : Ultrafilter ℝ
  Tame : (S → ℝ) → ℝ → Prop
  total : (S → ℝ) → ℝ → ℝ
  tame_zero (n) : Tame 0 n
  total_zero (n) : total 0 n = 0
  add {f g : S → ℝ} {n} : Tame f n → Tame g n →
    Tame (f + g) n ∧ total (f + g) n = total f n + total g n
  smul {f : S → ℝ} {n} : Tame f n → ∀ c : ℝ,
    Tame (c • f) n ∧ total (c • f) n = c * total f n
  mono {f g : S → ℝ} {n} : Tame f n → Tame g n →
    (∀ s, param s = n → f s ≤ g s) → total f n ≤ total g n

namespace SliceCost

variable {S : Type*} (C : SliceCost S)

/-- A nonnegative observable with vanishing cost. -/
def Null (f : S → ℝ) : Prop :=
  (∀ s, 0 ≤ f s) ∧
  (∀ᶠ n in C.up, C.Tame f n) ∧
  Tendsto (C.total f) C.up (𝓝 0)

/-- Pushforward law on label space. -/
def HasLaw {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (θ : S → X) (μ : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    (∀ᶠ n in C.up, C.Tame (f ∘ θ) n) ∧
    Tendsto (C.total (f ∘ θ)) C.up (𝓝 (∫ x, f x ∂μ))

theorem null_zero : C.Null 0 :=
  ⟨fun _ => le_rfl, .of_forall C.tame_zero, by simp [funext C.total_zero]⟩

variable {C}

theorem Null.add {f g : S → ℝ} (hf : C.Null f) (hg : C.Null g) : C.Null (f + g) := by
  refine ⟨fun s => add_nonneg (hf.1 s) (hg.1 s), ?_, ?_⟩
  · filter_upwards [hf.2.1, hg.2.1] with n h k using (C.add h k).1
  · have h := hf.2.2.add hg.2.2
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hf.2.1, hg.2.1] with n hn kn using (C.add hn kn).2.symm

theorem Null.smul {f : S → ℝ} (hf : C.Null f) {c : ℝ} (hc : 0 ≤ c) :
    C.Null (c • f) := by
  refine ⟨fun s => mul_nonneg hc (hf.1 s), ?_, ?_⟩
  · filter_upwards [hf.2.1] with n h using (C.smul h c).1
  · have h := hf.2.2.const_mul c
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hf.2.1] with n hn using (C.smul hn c).2.symm

variable (C)

/-- The filter of asymptotically fair samples. Its members hold eventually
in the parameter except possibly when a vanishing-cost observable is large. -/
def fair : Filter S where
  sets := {A | ∃ f : S → ℝ, C.Null f ∧
    ∀ᶠ n in C.up, ∀ s, C.param s = n → f s < 1 → s ∈ A}
  univ_sets := ⟨0, C.null_zero, .of_forall fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨f, hf, he⟩ h
    exact ⟨f, hf, he.mono fun n hn s hsn hs => h (hn s hsn hs)⟩
  inter_sets := by
    rintro _ _ ⟨f, hf, he⟩ ⟨g, hg, hd⟩
    refine ⟨f + g, hf.add hg, ?_⟩
    filter_upwards [he, hd] with n hn kn s hsn hs
    change f s + g s < 1 at hs
    exact ⟨hn s hsn ((le_add_of_nonneg_right (hg.1 s)).trans_lt hs),
      kn s hsn ((le_add_of_nonneg_left (hf.1 s)).trans_lt hs)⟩

theorem tendsto_param : Tendsto C.param C.fair C.up := by
  intro A hA
  refine ⟨0, C.null_zero, ?_⟩
  filter_upwards [hA] with n hn s hsn _
  subst n
  exact hn

variable {C}

theorem Null.tendsto_fair {f : S → ℝ} (hf : C.Null f) : Tendsto f C.fair (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun s => h.trans_le (hf.1 s), ?_⟩
  intro ε hε
  refine ⟨_, hf.smul (inv_nonneg_of_nonneg hε.le), .of_forall fun _ s _ h => ?_⟩
  change ε⁻¹ * f s < 1 at h
  show f s < ε
  rwa [inv_mul_lt_iff₀ hε, mul_one] at h

theorem map_param {u : Ultrafilter S} (hu : u.toFilter ≤ C.fair) :
    u.map C.param = C.up :=
  Ultrafilter.eq_of_le <| C.tendsto_param.mono_left hu

variable {X : Type*} [TopologicalSpace X] {θ : S → X}

/-- Lift germ assertions to the fair filter, provided violations are confined
over a compact set. -/
theorem eventually_of_all_germs {P : S → Prop} {K : Set X} (hK : IsCompact K)
    (hPK : ∀ s, ¬P s → θ s ∈ K)
    (h : ∀ u : Ultrafilter S, u.toFilter ≤ C.fair → ∀ x ∈ K, Tendsto θ u (𝓝 x) →
      ∀ᶠ s in u, P s) :
    ∀ᶠ s in C.fair, P s := by
  by_contra hn
  have hne := frequently_iff_neBot.mp (not_eventually.mp hn)
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (C.fair ⊓ 𝓟 {s | ¬P s})
  have hu' := le_inf_iff.mp hu
  have hnu : ∀ᶠ s in u, ¬P s := le_principal_iff.mp hu'.2
  have hk : ∀ᶠ s in u, θ s ∈ K := hnu.mono hPK
  obtain ⟨x, hx, ht⟩ := hK.ultrafilter_le_nhds' (u.map θ) hk
  obtain ⟨s, hs, hs'⟩ := (hnu.and (h u hu'.1 x hx ht)).exists
  exact hs hs'

variable [MeasurableSpace X] {μ : Measure X}

/-- Integrate a comparison valid on the fair filter. -/
theorem HasLaw.le_of_fair (hl : C.HasLaw θ μ)
    {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {F : S → ℝ} (hF : ∀ s, 0 ≤ F s) (ht : ∀ᶠ n in C.up, C.Tame F n)
    (h : ∀ᶠ s in C.fair, f (θ s) ≤ F s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in C.up, (∫ x, f x ∂μ) ≤ C.total F n + ε := by
  obtain ⟨hft, hf_lim⟩ := hl f hf hc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  obtain ⟨W, hW, he⟩ := h
  have hlim := hf_lim.sub (hW.2.2.const_mul (max M 0))
  rw [mul_zero, sub_zero] at hlim
  filter_upwards [hft, ht, hW.2.1, he,
    hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hf' hF' hW' h' hn
  obtain ⟨hs, hs'⟩ := C.smul hW' (max M 0)
  obtain ⟨ha, ha'⟩ := C.add hF' hs
  have hm : C.total (f ∘ θ) n ≤ C.total (F + max M 0 • W) n := by
    refine C.mono hf' ha fun s hsn => ?_
    change f (θ s) ≤ F s + max M 0 * W s
    rcases lt_or_ge (W s) 1 with hs | hs
    · exact (show f (θ s) ≤ F s from h' s hsn hs).trans
        (le_add_of_nonneg_right (mul_nonneg (le_max_right ..) (hW.1 s)))
    · cash only [hs, hF s, hM (θ s)]
  rw [ha', hs'] at hm
  change (∫ x, f x ∂μ) - ε < C.total (f ∘ θ) n - max M 0 * C.total W n at hn
  cash only [hm, hn]

variable [RegularSpace X] [LocallyCompactSpace X]

/-- Integrate an inequality valid over every germ. The pointwise proof can
make choices after fixing the germ. -/
theorem HasLaw.lower_bound (hl : C.HasLaw θ μ)
    {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {F : S → ℝ} (hF : ∀ s, 0 ≤ F s) (ht : ∀ᶠ n in C.up, C.Tame F n)
    (h : ∀ u : Ultrafilter S, u.toFilter ≤ C.fair → ∀ x, Tendsto θ u (𝓝 x) →
      ∀ ε > 0, ∀ᶠ s in u, f x ≤ F s + ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in C.up, (∫ x, f x ∂μ) ≤ C.total F n + ε := by
  -- Budget a small cutoff function on label space for the germ slack.
  obtain ⟨χ, hχ_one, -, hχc, hχ⟩ :=
    exists_continuous_one_zero_of_isCompact hc isClosed_empty (by simp)
  obtain ⟨hχt, hχ_lim⟩ := hl χ χ.continuous hχc
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, δ * (∫ x, χ x ∂μ) < ε/2 := by
    use (ε/2) / (|(∫ x, χ x ∂μ)|+1)
    constructor <;> cash only [hε]
  -- Fair comparison up to δ.
  have hfair : ∀ᶠ s in C.fair, f (θ s) ≤ F s + δ := by
    refine eventually_of_all_germs (θ := θ) hc ?_ ?_
    · intro s hs
      exact subset_tsupport f <| (lt_of_le_of_lt (add_nonneg (hF s) hδ.le) (not_le.mp hs)).ne'
    · intro u hu x _ hx
      have ht' : ∀ᶠ s in u, f (θ s) < f x + δ/2 :=
        ((hf.tendsto x).comp hx).eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ)))
      filter_upwards [ht', h u hu x hx (δ/2) (half_pos hδ)] with s hs hs'
      cash only [hs, hs']
  let G : S → ℝ := F + δ • (χ ∘ θ)
  have hG (s) : 0 ≤ G s := add_nonneg (hF s) (mul_nonneg hδ.le (hχ _).1)
  have hfair' : ∀ᶠ s in C.fair, f (θ s) ≤ G s := by
    filter_upwards [hfair] with s hs
    by_cases h0 : f (θ s) = 0
    · exact h0 ▸ hG s
    change f (θ s) ≤ F s + δ * χ (θ s)
    rwa [show χ (θ s) = 1 from hχ_one (subset_tsupport f h0), mul_one]
  have hGt : ∀ᶠ n in C.up, C.Tame G n := by
    filter_upwards [ht, hχt] with n hn hn' using (C.add hn (C.smul hn' δ).1).1
  have hb := hl.le_of_fair hf hc hG hGt hfair' (half_pos hε)
  have hs : ∀ᶠ n in C.up, δ * C.total (χ ∘ θ) n < ε/2 :=
    (hχ_lim.const_mul δ).eventually (gt_mem_nhds hδ')
  filter_upwards [hb, hs, ht, hχt] with n hn hs ht hχt
  obtain ⟨ha, ha'⟩ := C.smul hχt δ
  dsimp only [G] at hn
  rw [(C.add ht ha).2, ha'] at hn
  cash only [hn, hs]

/-- Every point occurs at some fair germ. -/
theorem HasLaw.exists_ultrafilter (hl : C.HasLaw θ μ)
    [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] (x : X) :
    ∃ u : Ultrafilter S, u.toFilter ≤ C.fair ∧ Tendsto θ u (𝓝 x) := by
  have hne : (C.fair ⊓ comap θ (𝓝 x)).NeBot := by
    rw [neBot_inf_comap_iff_map, inf_comm]
    change MapClusterPt x C.fair θ
    apply mapClusterPt_iff_frequently.mpr
    intro U hU
    by_contra! h
    obtain ⟨A, hAU, hAo, hx⟩ := mem_nhds_iff.mp hU
    obtain ⟨f, hf1, hf0, hfc, hf⟩ :=
      exists_continuous_one_zero_of_isCompact (s := {x}) isCompact_singleton
        hAo.isClosed_compl (by simpa using hx)
    have hip : 0 < ∫ y, f y ∂μ :=
      f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x)
        hfc (fun y => (hf y).1) ((show f x = 1 from hf1 rfl).trans_ne one_ne_zero)
    have hfair : ∀ᶠ s in C.fair, f (θ s) ≤ 0 := by
      filter_upwards [h] with s hs
      exact le_of_eq (hf0 (show θ s ∈ Aᶜ from fun ha => hs (hAU ha)))
    obtain ⟨n, hn⟩ := (hl.le_of_fair f.continuous hfc C.null_zero.1
      (.of_forall C.tame_zero) hfair (half_pos hip)).exists
    rw [C.total_zero] at hn
    cash only [hip, hn]
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (C.fair ⊓ comap θ (𝓝 x))
  exact ⟨u, (le_inf_iff.mp hu).1, map_le_iff_le_comap.mpr (le_inf_iff.mp hu).2⟩

end SliceCost

end OAI.NumberTheory.BSD.C08
