module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.RSCore
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-! # Subharmonic germs on surfaces

We only use real-valued continuous functions. Here are the definitions and
most basic API; more testing criteria elsewhere. `SubAt` requires the local
mean inequality, in all holomorphic plots. It suffices of course to test
one coordinate chart locally. See `ÉtAt.subAt_comp_iff`.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric

variable {X Y : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [Surface X] [Surface Y]

/-- Continuous at x, local mean inequality *at x* against all holomorphic plots. -/
structure TestAt (f : X → ℝ) (x : X) : Prop where
  continuousAt : ContinuousAt f x
  test {p : ℂ → X} {z : ℂ} (hp : HolAt p z) (hz : p z = x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), f x ≤ Real.circleAverage (f ∘ p) z r

def SubAt (f : X → ℝ) (x : X) := ∀ᶠ y in 𝓝 x, TestAt f y
def HarmAt (f : X → ℝ) (x : X) := SubAt f x ∧ SubAt (-f) x
def SubOn (f : X → ℝ) (s : Set X) := ∀ x ∈ s, SubAt f x
def HarmOn (f : X → ℝ) (s : Set X) := ∀ x ∈ s, HarmAt f x

variable {f g : X → ℝ} {x : X} {s t : Set X} {p : Y → X} {y : Y}

lemma SubAt.testAt (h : SubAt f x) : TestAt f x :=
  Filter.Eventually.self_of_nhds h
lemma SubAt.continuousAt (h : SubAt f x) : ContinuousAt f x := h.testAt.continuousAt
lemma SubAt.eventually (h : SubAt f x) : ∀ᶠ y in 𝓝 x, SubAt f y :=
  Filter.Eventually.eventually_nhds h
lemma SubOn.continuousOn (h : SubOn f s) : ContinuousOn f s :=
  fun x hx ↦ (h x hx).continuousAt.continuousWithinAt
lemma SubOn.mono (h : SubOn f s) (hs : t ⊆ s) : SubOn f t := fun x hx ↦ h x (hs hx)

lemma HarmAt.subAt (h : HarmAt f x) : SubAt f x := h.1
lemma HarmAt.continuousAt (h : HarmAt f x) : ContinuousAt f x := h.1.continuousAt
lemma HarmAt.eventually (h : HarmAt f x) : ∀ᶠ y in 𝓝 x, HarmAt f y :=
  h.1.eventually.and h.2.eventually
lemma HarmOn.subOn (h : HarmOn f s) : SubOn f s := fun x hx ↦ (h x hx).1
lemma HarmOn.continuousOn (h : HarmOn f s) : ContinuousOn f s := h.subOn.continuousOn
lemma HarmOn.mono (h : HarmOn f s) (hs : t ⊆ s) : HarmOn f t := fun x hx ↦ h x (hs hx)

lemma TestAt.congr (hf : TestAt f x) (h : f =ᶠ[𝓝 x] g) : TestAt g x := by
  refine ⟨hf.continuousAt.congr h, ?_⟩
  rintro p z hp rfl
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (hp.continuousAt.eventually h)
  filter_upwards [hf.test hp rfl, Ioo_mem_nhdsGT hε] with r hr hε'
  rw [← h.eq_of_nhds, ← Real.circleAverage_congr_sphere (f₁:=f ∘ p)]
  · exact hr
  · rw [abs_of_pos hε'.1]
    exact fun _ hz ↦ hh (by rw [mem_sphere.mp hz]; exact hε'.2)

lemma SubAt.congr (hf : SubAt f x) (h : f =ᶠ[𝓝 x] g) : SubAt g x :=
  hf.eventually.mp (h.eventually_nhds.mono fun _ h hf ↦ hf.testAt.congr h)

lemma HarmAt.congr (hf : HarmAt f x) (h : f =ᶠ[𝓝 x] g) : HarmAt g x :=
  ⟨hf.1.congr h,hf.2.congr h.neg⟩

lemma SubAt.comp (hf : SubAt f (p y)) (hp : HolAt p y) : SubAt (f ∘ p) y := by
  filter_upwards [hp.eventually, hp.continuousAt.eventually hf] with z hz hf
  exact ⟨hf.continuousAt.comp hz.continuousAt, fun hq he ↦
    hf.test (hz.comp_of_eq hq he) (congrArg p he)⟩

lemma HarmAt.comp (hf : HarmAt f (p y)) (hp : HolAt p y) : HarmAt (f ∘ p) y :=
  ⟨hf.1.comp hp, hf.2.comp hp⟩

lemma SubOn.comp {t : Set Y} (hf : SubOn f s) (hp : HolOn p t) (h : MapsTo p t s) :
    SubOn (f ∘ p) t := fun y hy ↦ (hf _ (h hy)).comp (hp y hy)

lemma HarmOn.comp {t : Set Y} (hf : HarmOn f s) (hp : HolOn p t) (h : MapsTo p t s) :
    HarmOn (f ∘ p) t := fun y hy ↦ (hf _ (h hy)).comp (hp y hy)

@[simp] lemma subAt_const {r : ℝ} : SubAt (fun _ ↦ r) x :=
  .of_forall fun _ ↦ ⟨continuousAt_const, fun _ _ ↦
    .of_forall fun _ ↦ (Real.circleAverage_const ..).ge⟩
@[simp] lemma harmAt_const {r : ℝ} : HarmAt (fun _ ↦ r) x :=
  ⟨subAt_const, subAt_const (r := -r)⟩
@[simp] lemma subOn_const {r : ℝ} : SubOn (fun _ ↦ r) s := fun _ _ ↦ subAt_const
@[simp] lemma harmOn_const {r : ℝ} : HarmOn (fun _ ↦ r) s := fun _ _ ↦ harmAt_const

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
