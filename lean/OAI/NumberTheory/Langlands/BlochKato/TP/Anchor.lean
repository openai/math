module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Staff
public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient

/-!
# Anchor poles

Signed signals, Jordan and factoring through some Lie quotient. We use actual
functions, not a.e.-classes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Analysis.Langlands

open Function _root_.MeasureTheory
open TimeGroup (kappa)

section Cylindrical

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Depends only on time and level `q`. -/
def OnLevel {X : Sort*} (q : LieQuotient K) (f : TimeGroup K → X) : Prop :=
  FactorsThrough f (TimeGroup.map q.proj)

/-- Factors (literally) through some Lie level. -/
def Cylindrical {X : Sort*} (f : TimeGroup K → X) : Prop :=
  ∃ q, OnLevel q f

variable {X Y W : Sort*} {f : TimeGroup K → X} {g : TimeGroup K → Y}
  {q r : LieQuotient K}

lemma OnLevel.mono (hf : OnLevel q f) (h : q ≤ r) : OnLevel r f := by
  intro x y e
  refine hf (Prod.ext (congrArg (fun z : TimeGroup r.G ↦ z.1) e) ?_)
  simpa using congrArg (fun z : TimeGroup r.G ↦ LieQuotient.projOfLE h z.2) e

lemma OnLevel.cylindrical (hf : OnLevel q f) : Cylindrical f := ⟨_, hf⟩

lemma OnLevel.map (hf : OnLevel q f) (a : X → Y) : OnLevel q (fun x ↦ a (f x)) :=
  fun _ _ h ↦ congrArg a (hf h)

lemma OnLevel.map₂ (hf : OnLevel q f) (hg : OnLevel q g) (a : X → Y → W) :
    OnLevel q (fun x ↦ a (f x) (g x)) :=
  fun _ _ h ↦ by simp only [hf h, hg h]

lemma Cylindrical.map (hf : Cylindrical f) (a : X → Y) :
    Cylindrical (fun x ↦ a (f x)) := by
  obtain ⟨_, h⟩ := hf
  exact ⟨_, h.map a⟩

lemma Cylindrical.time (a : ℝ → X) : Cylindrical (fun x : TimeGroup K ↦ a x.1.toAdd) :=
  ⟨⊥, fun _ _ h ↦ congrArg (fun z ↦ a z.1.toAdd) h⟩

lemma Cylindrical.const (c : X) : Cylindrical (fun _ : TimeGroup K ↦ c) :=
  .time (fun _ ↦ c)

lemma Cylindrical.eventually (hf : Cylindrical f) :
    ∀ᶠ q in Filter.atTop, OnLevel q f := by
  obtain ⟨q, h⟩ := hf
  exact (Filter.eventually_ge_atTop q).mono fun _ hr ↦ h.mono hr

variable [IsTopologicalGroup K] [CompactSpace K]

lemma Cylindrical.map₂ (hf : Cylindrical f) (hg : Cylindrical g) (a : X → Y → W) :
    Cylindrical (fun x ↦ a (f x) (g x)) := by
  obtain ⟨_, h₁, h₂⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨_, h₁.map₂ h₂ a⟩

lemma Cylindrical.ofHom {H : Type} [Group H] [TopologicalSpace H] [IsLie H]
    (p : K →ₜ* H) (a : TimeGroup H → X) :
    Cylindrical (fun x ↦ a (TimeGroup.map p x)) := by
  refine ⟨LieQuotient.ofHom p, fun _ _ h ↦ congrArg a ?_⟩
  exact Prod.ext (congrArg (fun z : TimeGroup (LieQuotient.ofHom p).G ↦ z.1) h)
    (by simpa using congrArg (fun z ↦ LieQuotient.ofHomIncl p z.2) h)

end Cylindrical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

namespace Anchor

/-- Regularity condition for anchors. -/
structure Good (f : TimeGroup K → ℝ) : Prop where
  isSignal : IsSignal f
  jordan : ∀ᵐ x ∂kappa K, ContinuousAt f x
  cylindrical : Cylindrical f

variable (K) in
def staff : Staff (TimeGroup K) where
  test := Good
  zero := ⟨.zero, .of_forall (fun _ ↦ continuous_const.continuousAt), .const 0⟩
  add h k := {
    isSignal := h.isSignal.add k.isSignal
    jordan := by
      filter_upwards [h.jordan, k.jordan] with _ a b
      exact a.add b
    cylindrical := h.cylindrical.map₂ k.cylindrical (· + ·)
  }
  sup h k := {
    isSignal := h.isSignal.sup k.isSignal
    jordan := by
      filter_upwards [h.jordan, k.jordan] with _ a b
      exact a.max b
    cylindrical := h.cylindrical.map₂ k.cylindrical (· ⊔ ·)
  }
  smul r _ h := {
    isSignal := h.isSignal.const_smul r
    jordan := by
      filter_upwards [h.jordan] with _ a
      exact a.const_smul r
    cylindrical := h.cylindrical.map (r • ·)
  }

end Anchor

variable (K) in
/-- Signed compact anchor. -/
abbrev Anchor := Voice (Anchor.staff K)

namespace Anchor

variable (f : Anchor K)

lemma good : Good f := f.valid
lemma isSignal : IsSignal f := f.good.isSignal
lemma jordan : ∀ᵐ x ∂kappa K, ContinuousAt f x := f.good.jordan
lemma cylindrical : Cylindrical f := f.good.cylindrical
lemma measurable : Measurable f := f.isSignal.measurable
lemma hasCompactSupport : HasCompactSupport f := f.isSignal.hasCompactSupport
lemma bdd : ∃ C, ∀ x, |f x| ≤ C := f.isSignal.bdd
lemma integrable : Integrable f (kappa K) := f.isSignal.integrable

/-- Width computed by integration. -/
def width : Anchor K →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p x ∂kappa K
  map_add' p q := integral_add p.integrable q.integrable
  map_smul' r p := integral_smul r p

lemma width_eq : width f = ∫ x, f x ∂kappa K := rfl

lemma width_mono : Monotone (width (K := K)) :=
  fun a b ↦ integral_mono a.integrable b.integrable

lemma width_nonneg {f : Anchor K} (h : 0 ≤ f) : 0 ≤ width f := integral_nonneg h

variable {f}

/-- A nonnegative anchor viewed as a profile. -/
def profile (h : 0 ≤ f) : Profile K := ⟨f, f.isSignal, h⟩

@[simp] lemma profile_apply (h : 0 ≤ f) (x : TimeGroup K) : profile h x = f x := rfl

@[simp] lemma mass_profile (h : 0 ≤ f) : (profile h).mass = width f := rfl

lemma jordan_profile (h : 0 ≤ f) : (profile h).Jordan := f.jordan

/-- Anchor from a profile. -/
def ofProfile (a : Profile K) (ha : a.Jordan) (hc : Cylindrical a) : Anchor K :=
  ⟨a, show Good a from ⟨a.isSignal, ha, hc⟩⟩

@[simp] lemma ofProfile_apply (a : Profile K) (ha : a.Jordan) (hc : Cylindrical a)
    (x : TimeGroup K) : ofProfile a ha hc x = a x := rfl

variable (f)

/-- Apply a continuous scalar function fixing zero. -/
def map (g : ℝ → ℝ) (hg : Continuous g) (h0 : g 0 = 0) : Anchor K :=
  ⟨g ∘ f, show Good _ from {
    isSignal := f.isSignal.map hg h0
    jordan := f.jordan.mono fun _ h ↦ hg.continuousAt.comp h
    cylindrical := f.cylindrical.map g
  }⟩

@[simp] lemma map_apply (g : ℝ → ℝ) (hg h0) (x : TimeGroup K) : f.map g hg h0 x = g (f x) := rfl

end Anchor

open Topology

/-- Cylindrical Jordan set: admissible for cutting an anchor. -/
structure Pane (s : Set (TimeGroup K)) : Prop where
  measurable : MeasurableSet s
  stable : ∀ᵐ x ∂kappa K, ∀ᶠ y in 𝓝 x, y ∈ s ↔ x ∈ s
  cylindrical : Cylindrical (fun x ↦ x ∈ s)

namespace Pane

variable {s t : Set (TimeGroup K)}

lemma univ : Pane (Set.univ : Set (TimeGroup K)) :=
  ⟨.univ, by simp, .const True⟩

lemma compl (hs : Pane s) : Pane sᶜ where
  measurable := hs.measurable.compl
  stable := hs.stable.mono fun _ h ↦ h.mono fun _ ↦ not_congr
  cylindrical := hs.cylindrical.map Not

lemma inter (hs : Pane s) (ht : Pane t) : Pane (s ∩ t) where
  measurable := hs.measurable.inter ht.measurable
  stable := by
    filter_upwards [hs.stable, ht.stable] with _ a b
    filter_upwards [a, b] with _ i j
    exact and_congr i j
  cylindrical := hs.cylindrical.map₂ ht.cylindrical And

lemma union (hs : Pane s) (ht : Pane t) : Pane (s ∪ t) := by
  simpa [Set.compl_inter] using (hs.compl.inter ht.compl).compl

lemma of_boundary {Y : Type*} [TopologicalSpace Y]
    (g : TimeGroup K → Y) (a : Set Y)
    (hm : MeasurableSet (g ⁻¹' a)) (hc : ∀ᵐ x ∂kappa K, ContinuousAt g x)
    (hf : Cylindrical (fun x ↦ g x ∈ a)) (hb : ∀ᵐ x ∂kappa K, g x ∉ frontier a) :
    Pane (g ⁻¹' a) where
  measurable := hm
  cylindrical := hf
  stable := by
    filter_upwards [hc, hb] with x hx hy
    change ∀ᶠ y in 𝓝 x, g y ∈ a ↔ g x ∈ a
    by_cases h : g x ∈ closure a
    · have hi : g x ∈ interior a := of_not_not fun hn ↦ hy ⟨h, hn⟩
      exact (hx.eventually (mem_interior_iff_mem_nhds.mp hi)).mono fun _ hy ↦
        iff_of_true hy (interior_subset hi)
    · exact (hx.eventually (isClosed_closure.isOpen_compl.mem_nhds h)).mono fun _ hy ↦
        iff_of_false (fun hn ↦ hy (subset_closure hn)) (fun hn ↦ h (subset_closure hn))

lemma of_frontier_null (hm : MeasurableSet s) (hc : Cylindrical (fun x ↦ x ∈ s))
    (hb : kappa K (frontier s) = 0) : Pane s :=
  of_boundary id s hm (.of_forall fun _ ↦ continuousAt_id) hc (by simpa [ae_iff])

lemma jordan (hs : Pane s) {f : TimeGroup K → ℝ} (hf : ∀ᵐ x ∂kappa K, ContinuousAt f x) :
    ∀ᵐ x ∂kappa K, ContinuousAt (s.indicator f) x := by
  filter_upwards [hf, hs.stable] with x hx he
  by_cases h : x ∈ s
  · exact hx.congr (he.mono fun y hy ↦ by simp [hy.mpr h])
  · exact (continuousAt_const (y := (0 : ℝ))).congr (he.mono fun y hy ↦ by simp [hy.not.mpr h])

lemma cylindrical_indicator (hs : Pane s) {f : TimeGroup K → ℝ} (hf : Cylindrical f) :
    Cylindrical (s.indicator f) := by
  classical
  exact hs.cylindrical.map₂ hf (fun p r ↦ if p then r else 0)

/-- Restriction to a pane. -/
def cut (hs : Pane s) : Anchor K →ₗ[ℝ] Anchor K where
  toFun f := ⟨s.indicator f, show Anchor.Good _ from
    ⟨f.isSignal.indicator hs.measurable, hs.jordan f.jordan, hs.cylindrical_indicator f.cylindrical⟩⟩
  map_add' _ _ := Voice.ext fun x ↦ by by_cases h : x ∈ s <;> simp [h]
  map_smul' _ _ := Voice.ext fun x ↦ by by_cases h : x ∈ s <;> simp [h]

@[simp] lemma cut_apply (hs : Pane s) (f : Anchor K) (x : TimeGroup K) :
    hs.cut f x = s.indicator f x := rfl

/-- Constant duration on a relatively compact pane. -/
def strip (hs : Pane s) (hc : IsCompact (closure s)) (d : ℝ) : Anchor K :=
  ⟨s.indicator (fun _ ↦ d), show Anchor.Good _ from
    ⟨.indicator_const d hs.measurable hc, hs.jordan (.of_forall fun _ ↦ continuousAt_const),
      hs.cylindrical_indicator (.const d)⟩⟩

@[simp] lemma strip_apply (hs : Pane s) (hc d) (x : TimeGroup K) :
    hs.strip hc d x = s.indicator (fun _ ↦ d) x := rfl

@[simp] lemma width_strip (hs : Pane s) (hc d) :
    Anchor.width (hs.strip hc d) = (kappa K).real s * d := by
  simp only [Anchor.width_eq, strip_apply, integral_indicator hs.measurable, setIntegral_const,
    smul_eq_mul]

end Pane

namespace Anchor

open Langlands

variable (K) in
/-- Time slab, closed endpoints. -/
def slab (a b : ℝ) : Set (TimeGroup K) :=
  (fun x ↦ x.1.toAdd) ⁻¹' Set.Icc a b

private lemma preserving_time :
    MeasurePreserving (fun x : TimeGroup K ↦ x.1.toAdd) (kappa K) volume :=
  TimeGroup.preserving_toAdd.comp measurePreserving_fst

lemma pane_slab (a b : ℝ) : Pane (slab K a b) := by
  refine .of_boundary (fun x ↦ x.1.toAdd) (Set.Icc a b)
    ((preserving_time (K := K)).measurable measurableSet_Icc)
    (.of_forall fun _ ↦ continuous_fst.toAdd.continuousAt)
    (.time (· ∈ Set.Icc a b)) ?_
  rw [ae_iff]
  simp only [not_not]
  change kappa K ((fun x ↦ x.1.toAdd) ⁻¹' frontier (Set.Icc a b)) = 0
  rw [preserving_time.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet]
  by_cases h : a ≤ b
  · rw [frontier_Icc h]
    exact (Set.toFinite _).measure_zero _
  · simp [Set.Icc_eq_empty h]

lemma measure_slab (a b : ℝ) : (kappa K).real (slab K a b) = max (b - a) 0 := by
  rw [slab, preserving_time.measureReal_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_real_Icc]

omit [Group K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] in
lemma compact_slab (a b : ℝ) : IsCompact (closure (slab K a b)) := by
  rw [slab, (isClosed_Icc.preimage continuous_fst.toAdd).closure_eq]
  exact isProperMap_fst_of_compactSpace.isCompact_preimage
    (show IsCompact (Multiplicative.toAdd ⁻¹' Set.Icc a b) from
      (isCompact_Icc (a := a) (b := b)))

open scoped Classical

variable (K) in
/-- Constant duration on a closed slab. -/
def bar (a b d : ℝ) : Anchor K := (pane_slab a b).strip (compact_slab a b) d

@[simp] lemma bar_apply (a b d : ℝ) (x : TimeGroup K) :
    bar K a b d x = if x.1.toAdd ∈ Set.Icc a b then d else 0 := by
  simp [bar, Set.indicator, slab]

@[simp] lemma width_bar (a b d : ℝ) : width (bar K a b d) = max (b - a) 0 * d := by
  rw [bar, Pane.width_strip, measure_slab]

lemma support_time (f : Anchor K) :
    ∃ C : ℝ, ∀ x, f x ≠ 0 → |x.1.toAdd| ≤ C := by
  obtain ⟨C, h⟩ := f.hasCompactSupport.exists_bound_of_continuousOn
    continuous_fst.toAdd.continuousOn
  exact ⟨C, fun _ hx ↦ h _ (subset_tsupport _ hx)⟩

/-- Compose with a measure-preserving homeomorphism respecting levels. -/
def move (e : TimeGroup K ≃ₜ TimeGroup K)
    (h : MeasurePreserving e (kappa K) (kappa K))
    (hmap : ∀ (q : LieQuotient K) (x y : TimeGroup K),
      TimeGroup.map q.proj x = TimeGroup.map q.proj y →
      TimeGroup.map q.proj (e x) = TimeGroup.map q.proj (e y)) (f : Anchor K) :
    Anchor K := ⟨f ∘ e, show Good _ from {
  isSignal := f.isSignal.comp_homeomorph _
  jordan := by
    filter_upwards [h.quasiMeasurePreserving.ae f.jordan] with _ hx
    exact hx.comp e.continuous.continuousAt
  cylindrical := by
    obtain ⟨q, hq⟩ := f.cylindrical
    exact ⟨q, fun x y he ↦ hq (hmap q x y he)⟩
}⟩

def left (f : Anchor K) (z : TimeGroup K) : Anchor K :=
  move (Homeomorph.mulLeft z⁻¹) (measurePreserving_mul_left _ _) (by
    intro q x y h; simp [h]) f

def right (f : Anchor K) (z : TimeGroup K) : Anchor K :=
  move (Homeomorph.mulRight z⁻¹) (measurePreserving_mul_right _ _) (by
    intro q x y h; simp [h]) f

def check (f : Anchor K) : Anchor K :=
  move (Homeomorph.inv _) (Measure.measurePreserving_inv _) (by intro q x y h; simp [h]) f

variable (f : Anchor K) (z x : TimeGroup K)

@[simp] lemma left_apply : f.left z x = f (z⁻¹ * x) := rfl
@[simp] lemma right_apply : f.right z x = f (x * z⁻¹) := rfl
@[simp] lemma check_apply : f.check x = f x⁻¹ := rfl

@[simp] lemma width_left : width (f.left z) = width f := integral_mul_left_eq_self f z⁻¹
@[simp] lemma width_right : width (f.right z) = width f := integral_mul_right_eq_self f z⁻¹
@[simp] lemma width_check : width f.check = width f := integral_inv_eq_self f _

end Anchor

end OAI.NumberTheory.Langlands.BlochKato.TP
