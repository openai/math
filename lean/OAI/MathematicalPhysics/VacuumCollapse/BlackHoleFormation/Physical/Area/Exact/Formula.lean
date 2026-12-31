module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact.Stretch
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The two-dimensional C¹ area comparison on bounded-size domains
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Set Filter MeasureTheory
open scoped Topology ENNReal Matrix

variable {M : Mfd 4}

/-- Let a small finite density error go to zero. -/
lemma le_of_eps {a b v : ℝ≥0∞} (hv : v < ⊤)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ENNReal.ofReal ε * v) :
    a ≤ b := by
  have ho : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousWithinAt
  have hm : Tendsto (fun ε => ENNReal.ofReal ε * v) (𝓝[>] 0) (𝓝 (0*v)) :=
    (ENNReal.tendsto_mul (.inr hv.ne) (.inr ENNReal.zero_ne_top)).comp
      (ho.prodMk_nhds tendsto_const_nhds)
  have hh := ge_of_tendsto (tendsto_const_nhds.add hm)
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall h))
  rwa [zero_mul, add_zero] at hh

lemma integral_error {D : Set (V 2)} (hD : MeasurableSet D)
    {a b : V 2 → ℝ≥0∞} {ε : ℝ} (h : ∀ x ∈ D, a x ≤ b x + ENNReal.ofReal ε) :
    (∫⁻ x in D, a x) ≤ (∫⁻ x in D, b x) + ENNReal.ofReal ε * volume D := by
  rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
  exact setLIntegral_mono' hD h

/-- Sum local comparisons with arbitrarily small density error. -/
private lemma compare {D : Set (V 2)} (hne : D.Nonempty) (hD : MeasurableSet D)
    (fin : volume D < ⊤) (μ ν : Set (V 2) → ℝ≥0∞)
    (add : ∀ t : ℕ → Set (V 2), Pairwise (Function.onFun Disjoint t) →
      (∀ i, MeasurableSet (t i)) → (∀ i, t i ⊆ D) →
      μ (⋃ i, t i) ≤ ∑' i, μ (t i) ∧ (∑' i, ν (t i)) ≤ ν (⋃ i, t i))
    (h : ∀ ε : ℝ, 0 < ε → ∀ x ∈ D, ∃ u ∈ 𝓝 x, ∀ s ⊆ D, s ⊆ u → MeasurableSet s →
      μ s ≤ ν s + ENNReal.ofReal ε * volume s) :
    μ D ≤ ν D := by
  refine le_of_eps fin fun ε he => ?_
  let P b := ∀ s ⊆ D, s ⊆ b → MeasurableSet s → μ s ≤ ν s + ENNReal.ofReal ε * volume s
  obtain ⟨b, d, hb, cov, hp⟩ := refine_cover hne P (fun x hx => by
    obtain ⟨u, hu, h⟩ := h ε he x hx
    exact ⟨u, hu, fun v hv s hs hv' => h s hs (hv'.trans hv)⟩)
  let t i := D ∩ b i
  have ht (i) : MeasurableSet (t i) := hD.inter (hb i)
  have disj : Pairwise (Function.onFun Disjoint t) := fun i j hij =>
    (d hij).mono inter_subset_right inter_subset_right
  have eq : D = ⋃ i, t i :=
    (by simp only [t, ← inter_iUnion, inter_eq_self_of_subset_left cov])
  obtain ⟨hμ, hν⟩ := add t disj ht (fun _ => inter_subset_left)
  rw [eq, measure_iUnion disj ht, ← ENNReal.tsum_mul_left]
  refine hμ.trans (le_trans ?_ (add_le_add hν le_rfl))
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun i => hp i _ inter_subset_left inter_subset_right (ht i)

/-- Induced area density, including zero at points of deficient rank. -/
def jacArea (g : Lor M) (f : V 2 → M) (x : V 2) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (gram g f x).det)

variable {g : Lor M} {U S : Set M} {f : V 2 → M} {D : Set (V 2)}

/-- Area bound for a C¹ map into a slice. -/
lemma area_image_le (hg : g.Regular 0 U) (hs : Slice g U S)
    (hd : MeasurableSet D) (fin : volume D < ⊤)
    (hf : ∀ x ∈ D, CdAt (flat 2) M 1 f x ∧ ∀ᶠ y in 𝓝 x, f y ∈ S) :
    area g (f '' D) ≤ ∫⁻ x in D, jacArea g f x := by
  rcases D.eq_empty_or_nonempty with rfl|hne
  · simp
  refine compare hne hd fin (fun d => area g (f '' d)) (fun d => ∫⁻ x in d, jacArea g f x)
    ?_ ?_
  · intro t disj ht _
    rw [image_iUnion, lintegral_iUnion ht disj]
    exact ⟨measure_iUnion_le _, le_rfl⟩
  intro ε he x hx
  obtain ⟨hc, hm⟩ := hf x hx
  obtain ⟨A, ha, h⟩ := above (gram_pos hg hs hc hm) he
  refine ⟨_, (gram_continuousAt hg hc
    (hs.cauchy.subset hm.self_of_nhds)).tendsto.eventually h, fun s sd sub hs' => ?_⟩
  refine (stretch_upper (fun y hy => (hf y (sd hy)).1) ha (fun _ hy => (sub hy).1)).trans ?_
  rw [← setLIntegral_const]
  exact integral_error hs' fun _ hy =>
    (ENNReal.ofReal_le_ofReal (sub hy).2.le).trans ENNReal.ofReal_add_le

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

lemma borel_preimage {s : Set X} {f : X → Y} {t : Set Y}
    (hs : MeasurableSet s) (hf : ContinuousOn f s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  have eq : s ∩ f ⁻¹' t = Subtype.val '' (s.domRestrict f ⁻¹' t) := by
    ext x
    exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩⟩
  rw [eq]
  exact hs.subtype_image ((continuousOn_iff_continuous_domRestrict.mp hf).measurable ht)

lemma borel_image {s t : Set X} {f : X → Y} {r : Y → X}
    (hr : LeftInvOn r f s) (hc : ContinuousOn r (f '' s)) (hs : MeasurableSet (f '' s))
    (ht : MeasurableSet t) (sub : t ⊆ s) : MeasurableSet (f '' t) := by
  have eq : f '' t = (f '' s) ∩ r ⁻¹' t := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, sub hx, rfl⟩, show r (f x) ∈ t from (hr (sub hx)).symm ▸ hx⟩
    · rintro ⟨hy, h⟩
      exact ⟨_, h, hr.rightInvOn_image hy⟩
  rw [eq]
  exact borel_preimage hs hc ht
end

/-- Lower bound (hence equality) for a patch with continuous inverse and Borel image. -/
lemma le_area_image (hg : g.Regular 0 U) (hs : Slice g U S)
    (hd : MeasurableSet D) (fin : volume D < ⊤)
    (hf : ∀ x ∈ D, CdAt (flat 2) M 1 f x ∧ ∀ᶠ y in 𝓝 x, f y ∈ S)
    {r : M → V 2} (hr : LeftInvOn r f D) (hc : ContinuousOn r (f '' D))
    (hB : MeasurableSet[borel M] (f '' D)) :
    (∫⁻ x in D, jacArea g f x) ≤ area g (f '' D) := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  rcases D.eq_empty_or_nonempty with rfl|hne
  · simp
  refine compare hne hd fin (fun d => ∫⁻ x in d, jacArea g f x) (fun d => area g (f '' d))
    ?_ ?_
  · intro t disj ht sub
    rw [image_iUnion, lintegral_iUnion ht disj]
    refine ⟨le_rfl, le_of_eq ((area g).iUnion_eq_of_caratheodory ?_ ?_).symm⟩
    · exact fun i => borel_le_area g _ (borel_image hr hc hB (ht i) (sub i))
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      have hxy := hr.injOn (sub j hy) (sub i hx) e
      exact Set.disjoint_left.mp (disj hij) hx (hxy ▸ hy)
  intro ε he x hx
  obtain ⟨hfx, hm⟩ := hf x hx
  have c := (gram_continuousAt hg hfx (hs.cauchy.subset hm.self_of_nhds)).tendsto
  rcases alternative (gram_pos hg hs hfx hm) he with h | ⟨A, ha, h⟩
  · refine ⟨_, c.eventually h, fun s _ sub hs' => le_trans ?_ le_add_self⟩
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hs' fun y hy => ENNReal.ofReal_le_ofReal (sub hy).le
  · refine ⟨_, c.eventually h, fun s sd sub hs' => ?_⟩
    have b := stretch_lower (g := g) (D := s) (fun y hy => (hf y (sd hy)).1)
      (fun _ hy => hr (sd hy)) (hc.mono (image_mono sd)) ha (fun _ hy => (sub hy).1)
    rw [← setLIntegral_const] at b
    refine le_trans ?_ (add_le_add b le_rfl)
    exact integral_error hs' fun _ hy =>
      (ENNReal.ofReal_le_ofReal (sub hy).2.le).trans ENNReal.ofReal_add_le

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact
