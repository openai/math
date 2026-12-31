module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import Mathlib.Analysis.Calculus.ParametricIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOfLineJet

-- internal

/-!
# Differentiation under integrals and sums

Regularity hypotheses are phrased in terms of `CAt`, and the bounds
involve the iterated coordinate derivatives.

* `intJet_dominated`: uniform integrable majorants (per word).
* Consequently `intJet_compact`: integrate a jointly regular function over
  a compact set.
* Also a compact-support variant, interval integrals, and a series version
  `sumJet_dominated` (via counting measure).

See `Sob.MassSym` for estimates on the result in terms of a gauge.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞} {x : E}

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : E → α → F}

-- begin internal

private theorem tendsto_line (x v : E) : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
  simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0

private theorem measurable_pd (i : ι)
    (hm : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (f z) μ)
    (hd : ∀ᵐ y ∂μ, DifferentiableAt ℝ (fun x => f x y) x) :
    AEStronglyMeasurable (fun y => pd i (fun x => f x y) x) μ := by
  have ht : Tendsto (fun t : ℝ => x + t • axis E i) (𝓝[≠] 0) (𝓝 x) :=
    (tendsto_line ..).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, hm'⟩ := frequently_iff_seq_forall.mp (ht.eventually hm).frequently
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => ((hm' n).sub hm.self_of_nhds).const_smul (t n)⁻¹)
    (hd.mono fun _ h => (h.hasFDerivAt.hasLineDerivAt _).tendsto_slope_zero.comp ht)

/-- Apply the one-variable theorem along an axis. -/
private theorem line_integral {s : Set E} (hs : s ∈ 𝓝 x)
    (hm : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (f z) μ) (hf : Integrable (f x) μ)
    {g : E → α → F} (hg : AEStronglyMeasurable (g x) μ)
    {v : E} (hd : ∀ᵐ y ∂μ, ∀ z ∈ s, HasLineDerivAt ℝ (fun z => f z y) (g z y) z v)
    (hb : ∃ b, Integrable b μ ∧ ∀ᵐ y ∂μ, ∀ z ∈ s, ‖g z y‖ ≤ b y) :
    HasLineDerivAt ℝ (fun z => ∫ y, f z y ∂μ) (∫ y, g x y ∂μ) x v := by
  obtain ⟨_, hi, hb⟩ := hb
  let p (t : ℝ) := x + t • v
  have e : p 0 = x := by simp [p]
  have hp : Tendsto p (𝓝 0) (𝓝 x) := tendsto_line ..
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hp hs)
    (hp.eventually hm) (by rw [e]; exact hf)
    (F' := fun t => g (p t)) (by rw [e]; exact hg)
    (hb.mono fun _ h t ht => h _ ht) hi
    (hd.mono fun _ h t ht => line_shift (h _ ht))).2
  rw [e] at H
  exact H

-- end internal

theorem IntJet.lower {l : ℕ∞} (h : IntJet k μ f x) (hl : l ≤ k) :
    IntJet l μ f x := /-impl-/
  ⟨CAt.lower h.reg hl, fun w hw => h.int w (hw.trans hl),
    fun w hw => h.pds w (hw.trans hl)⟩

theorem IntJet.of_nat (h : ∀ n : ℕ, n ≤ k → IntJet n μ f x) : IntJet k μ f x := /-impl-/
  ⟨CAt.of_nat (fun n hn => (h n hn).reg),
    fun w hw => (h _ hw).int w le_rfl, fun w hw => (h _ hw).pds w le_rfl⟩

variable [Finite ι]

/-- Differentiate through the integral under domination. Need measurability only
for the original integrand (not its derivatives); the bound is uniform over
a neighborhood on a set of full measure.

Proof: Measurability iterates since a partial derivative is a limit of difference
quotients. Integrate the jets. Continuity and compatibility with line derivatives
hold by the mathlib theorems. Hence apply jet recognition `of_line_jet`.

We include completeness throughout this API, for the intended meaning of the
integrals (this conclusion would also hold trivially in an incomplete space by
the zero convention and integrability arguments). -/
theorem intJet_dominated [CompleteSpace F] {s : Set E} (hs : s ∈ 𝓝 x)
    (hm : ∀ x ∈ s, AEStronglyMeasurable (f x) μ)
    (hr : ∀ᵐ y ∂μ, ∀ x ∈ s, CAt k (fun x => f x y) x)
    (hb : ∀ w : List ι, w.length ≤ k → ∃ b, Integrable b μ ∧
      ∀ᵐ y ∂μ, ∀ x ∈ s, ‖pds w (fun x => f x y) x‖ ≤ b y) :
    IntJet k μ f x := /-impl-/ by
  let D (w : List ι) z y := pds w (fun z => f z y) z
  have diff (w : List ι) (hw : w.length + (1 : ℕ∞) ≤ k) :
      ∀ᵐ y ∂μ, ∀ z ∈ s, DifferentiableAt ℝ (fun z => D w z y) z :=
    hr.mono fun _ h z hz => ((h z hz).pds w (l := 1) (by rwa [add_comm])).diff le_rfl
  have meas (w : List ι) (hw : w.length ≤ k) (z) (hz : s ∈ 𝓝 z) :
      AEStronglyMeasurable (D w z) μ := by
    induction w generalizing z with
    | nil => exact hm z (mem_of_mem_nhds hz)
    | cons i w ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hw
      exact measurable_pd (f := D w) i
        ((eventually_eventually_nhds.mpr hz).mono (ih (le_self_add.trans hw)))
        ((diff w hw).mono fun _ h => h z (mem_of_mem_nhds hz))
  have int (w : List ι) (hw : w.length ≤ k) (z) (hz : s ∈ 𝓝 z) :
      Integrable (D w z) μ := by
    obtain ⟨_, hi, hb'⟩ := hb w hw
    exact hi.mono' (meas w hw z hz) (hb'.mono fun _ h => h z (mem_of_mem_nhds hz))
  let := Fintype.ofFinite ι
  have hx := mem_interior_iff_mem_nhds.mpr hs
  refine (of_line_jet (k := k) (s := interior s) isOpen_interior
    (fun w z => ∫ y, D w z y ∂μ) ?_ ?_).elim fun hc hd =>
    ⟨hc x hx, fun w hw => int w hw x hs, fun w hw => hd w hw hx⟩
  · intro w hw z hz
    obtain ⟨_, hi, hb'⟩ := hb w hw
    have h := mem_interior_iff_mem_nhds.mp hz
    refine ContinuousAt.continuousWithinAt (continuousAt_of_dominated
      ((eventually_eventually_nhds.mpr h).mono (meas w hw))
      (eventually_of_mem h fun z hz => hb'.mono fun _ hy => hy z hz)
      hi (hr.mono fun _ hy => ?_))
    exact ((hy z (interior_subset hz)).pds w (l := 0) (by rwa [zero_add])).continuousAt
  · intro i w hw z hz
    have h := mem_interior_iff_mem_nhds.mp hz
    have hw' : (i :: w).length ≤ k := by simpa using hw
    refine line_integral h
      ((eventually_eventually_nhds.mpr h).mono (meas w (le_self_add.trans hw)))
      (int w (le_self_add.trans hw) z h) (meas _ hw' z h)
      ((diff w hw).mono fun _ hy z hz => (hy z hz).hasFDerivAt.hasLineDerivAt _)
      (hb _ hw')

end

section
variable [Finite ι] [CompleteSpace F]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {f : E → Y → F} {μ : Measure Y} {s : Set Y}

-- begin internal

omit [Finite ι] [CompleteSpace F] [MeasurableSpace Y] [BorelSpace Y] in
private theorem reg_pds_left {y : Y} (hf : CAt k (Function.uncurry f) (x, y))
    (w : List ι) {l : ℕ∞} (hl : l + w.length ≤ k) :
    CAt l (fun z => pds w (fun x => f x z.2) z.1) (x, y) := by
  induction w generalizing l with
  | nil => exact hf.lower (by simpa using hl)
  | cons i w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl
    rw [add_comm _ 1, ← add_assoc] at hl
    exact (ih hl).pd_fst i le_rfl

-- end internal

/-- Compact support of the measure. -/
theorem intJet_compact_measure [IsFiniteMeasure μ] (hs : IsCompact s)
    (hμ : ∀ᵐ y ∂μ, y ∈ s)
    (hf : ∀ y ∈ s, CAt k (Function.uncurry f) (x, y)) :
    IntJet k μ f x := /-impl-/ by
  refine IntJet.of_nat fun n hn => ?_
  let := Fintype.ofFinite ι
  have : FiniteDimensional ℝ E :=
    .of_injective (Axes.repr E).toLinearMap (Axes.repr E).injective
  -- Find regularity on a compact tube, uniform over y ∈ s.
  have h : {z | CAt n (Function.uncurry f) z} ∈ 𝓝 x ×ˢ 𝓝ˢ s :=
    hs.mem_prod_nhdsSet_of_forall fun y hy => by
      rw [← nhds_prod_eq]
      exact ((hf y hy).lower hn).ev_nat
  obtain ⟨_, hu, _, hv, hsub⟩ := mem_prod_iff.mp h
  obtain ⟨t, ⟨htx, ht⟩, htu⟩ := (compact_basis_nhds x).mem_iff.mp hu
  have hr : ∀ z ∈ t, ∀ y ∈ s, CAt n (Function.uncurry f) (z, y) :=
    fun _ hz _ hy => hsub ⟨htu hz, subset_of_mem_nhdsSet hv hy⟩
  refine intJet_dominated htx ?_
    (hμ.mono fun y hy z hz => (hr z hz y hy).left) ?_
  · intro z hz
    have hc : ContinuousOn (f z) s := fun y hy =>
      (hr z hz y hy).right.continuousAt.continuousWithinAt
    rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact hc.aestronglyMeasurable_of_isCompact hs hs.measurableSet
  · intro w hw
    have hc : ContinuousOn (fun z => pds w (fun x => f x z.2) z.1) (t ×ˢ s) :=
      fun z hz => (reg_pds_left (l := 0) (hr _ hz.1 _ hz.2) w
        (by rwa [zero_add])).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := (ht.prod hs).exists_bound_of_continuousOn hc
    exact ⟨_, integrable_const C, hμ.mono fun y hy z hz => hC (z, y) ⟨hz, hy⟩⟩

variable [IsFiniteMeasureOnCompacts μ]

theorem intJet_compact (hs : IsCompact s)
    (hf : ∀ y ∈ s, CAt k (Function.uncurry f) (x, y)) :
    IntJet k (μ.restrict s) f x := /-impl-/ by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  exact intJet_compact_measure hs (ae_restrict_mem hs.measurableSet) hf

theorem intJet_compact_support (hs : IsCompact s)
    (hf : ∀ y ∈ s, CAt k (Function.uncurry f) (x, y))
    (hc : ∀ᶠ x in 𝓝 x, Function.support (f x) ⊆ s) :
    IntJet k μ f x := /-impl-/ by
  have h := intJet_compact (μ := μ) hs hf
  have h0 : ∀ᶠ z in 𝓝 x, ∀ y ∉ s, f z y = 0 :=
    hc.mono fun _ hz _ hy => by_contra fun hn => hy (hz hn)
  have he : (fun z => ∫ y in s, f z y ∂μ) =ᶠ[𝓝 x] fun z => ∫ y, f z y ∂μ :=
    h0.mono fun _ => setIntegral_eq_integral_of_forall_compl_eq_zero
  have hz (w : List ι) (y : Y) (hy : y ∉ s) : pds w (fun z => f z y) x = 0 :=
    (pds_congr w (h0.mono fun _ H => H y hy)).trans (pds_zero w)
  refine ⟨CAt.congr h.reg he.symm, fun w hw => ?_, fun w hw => ?_⟩
  · exact (integrableOn_iff_integrable_of_support_subset
      (fun y hny => by_contra fun hy => hny (hz w y hy))).mp (h.int w hw)
  · rw [pds_congr w he.symm, h.pds w hw]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hz w)

include ι in
theorem cAt_integral_compact (hs : IsCompact s)
    (hf : ∀ y ∈ s, CAt k (Function.uncurry f) (x, y)) :
    CAt k (fun x => ∫ y in s, f x y ∂μ) x := /-impl-/
  (intJet_compact hs hf).reg

end

section
variable [Finite ι] [CompleteSpace F]
  {f : E → ℝ → F} {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
  {a b : ℝ}

-- begin internal

private theorem intJet_Ioc
    (hf : ∀ y ∈ Set.uIcc a b, CAt k (Function.uncurry f) (x, y)) :
    IntJet k (μ.restrict (Set.Ioc a b)) f x := by
  have : IsFiniteMeasure (μ.restrict (Set.Ioc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact intJet_compact_measure isCompact_uIcc
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hy =>
      Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hy)) hf

-- end internal

include ι in
theorem cAt_intervalIntegral
    (hf : ∀ y ∈ Set.uIcc a b, CAt k (Function.uncurry f) (x, y)) :
    CAt k (fun x => ∫ y in a..b, f x y ∂μ) x := /-impl-/
  (intJet_Ioc hf).reg.sub ((intJet_Ioc (by rwa [Set.uIcc_comm])).reg)

theorem pds_intervalIntegral
    (hf : ∀ y ∈ Set.uIcc a b, CAt k (Function.uncurry f) (x, y))
    (w : List ι) (hw : w.length ≤ k) :
    pds w (fun x => ∫ y in a..b, f x y ∂μ) x =
      ∫ y in a..b, pds w (fun x => f x y) x ∂μ := /-impl-/ by
  have h₁ := intJet_Ioc (μ := μ) hf
  have h₂ : IntJet k (μ.restrict (Set.Ioc b a)) f x := intJet_Ioc (by rwa [Set.uIcc_comm])
  unfold intervalIntegral
  rw [pds_sub w (CAt.lower h₁.reg hw) (CAt.lower h₂.reg hw), h₁.pds w hw, h₂.pds w hw]

end

section
variable {α : Type*} {f : E → α → F}

theorem SumJet.lower {l : ℕ∞} (h : SumJet k f x) (hl : l ≤ k) : SumJet l f x := /-impl-/
  ⟨CAt.lower h.reg hl, fun w hw => h.abs w (hw.trans hl),
    fun w hw => h.pds w (hw.trans hl)⟩

theorem SumJet.of_nat (h : ∀ n : ℕ, n ≤ k → SumJet n f x) : SumJet k f x := /-impl-/
  ⟨CAt.of_nat (fun n hn => (h n hn).reg),
    fun w hw => (h _ hw).abs w le_rfl, fun w hw => (h _ hw).pds w le_rfl⟩

/-- Differentiate through a series under uniform summable domination. -/
theorem sumJet_dominated [Finite ι] [CompleteSpace F] [Countable α]
    {s : Set E} (hs : s ∈ 𝓝 x)
    (hr : ∀ y, ∀ x ∈ s, CAt k (fun x => f x y) x)
    (hb : ∀ w : List ι, w.length ≤ k → ∃ b, Summable b ∧
      ∀ y, ∀ x ∈ s, ‖pds w (fun x => f x y) x‖ ≤ b y) :
    SumJet k f x := /-impl-/ by
  let : MeasurableSpace α := ⊤
  have hjet z (hz : s ∈ 𝓝 z) : IntJet k Measure.count f z := by
    refine intJet_dominated hz (fun z _ => StronglyMeasurable.of_discrete.aestronglyMeasurable)
      (.of_forall hr) (fun w hw => ?_)
    obtain ⟨b, hi, h⟩ := hb w hw
    exact ⟨b, integrable_count_iff.mpr hi.norm, .of_forall h⟩
  have he : (fun z => ∫ y, f z y ∂Measure.count) =ᶠ[𝓝 x] fun z => ∑' y, f z y :=
    (eventually_eventually_nhds.mpr hs).mono fun z hz =>
      integral_count_eq ((hjet z hz).int [] (by simp))
  have hj := hjet x hs
  refine ⟨CAt.congr hj.reg he.symm, fun w hw => integrable_count_iff.mp (hj.int w hw),
    fun w hw => ?_⟩
  rw [pds_congr w he.symm, hj.pds w hw]
  exact integral_count_eq (hj.int w hw)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
