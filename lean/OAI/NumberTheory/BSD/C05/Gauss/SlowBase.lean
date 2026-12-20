module
public import OAI.NumberTheory.BSD.C05.Gauss.Defs

/-!
# Basic Slow API

Polynomial growth plus measurability. Closed under composition, pairing, etc.
-/

public section
noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory
namespace OAI.NumberTheory.BSD
variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

section majorant

@[expose]
def Slow.Bd (x₀ : X) (f : X → ℝ) : Prop :=
  ∃ n : ℕ, ∀ x, f x ≤ (2 + dist x x₀) ^ n

namespace Slow.Bd
variable {x₀ : X} {f g : X → ℝ}

theorem mono (hg : Bd x₀ g) (h : ∀ x, f x ≤ g x) : Bd x₀ f := by
  obtain ⟨n, hg⟩ := hg
  exact ⟨n, fun x => (h x).trans (hg x)⟩

theorem base : Bd x₀ (fun x => dist x x₀) := by
  exact ⟨1, fun x => by simp⟩

theorem const (C : ℝ) : Bd x₀ (fun _ => C) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C one_lt_two
  exact ⟨n, fun x => hn.le.trans (by gcongr; simp)⟩

private theorem mono_pow (x : X) {m n : ℕ} (hmn : m ≤ n) :
    (2 + dist x x₀) ^ m ≤ (2 + dist x x₀) ^ n :=
  pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans (by simp)) hmn

theorem max (hf : Bd x₀ f) (hg : Bd x₀ g) : Bd x₀ (fun x => max (f x) (g x)) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  exact ⟨Max.max n m, fun x => max_le ((hn x).trans (mono_pow _ (le_max_left ..)))
    ((hm x).trans (mono_pow _ (le_max_right ..)))⟩

theorem add (hf : Bd x₀ f) (hg : Bd x₀ g) : Bd x₀ (fun x => f x + g x) := by
  obtain ⟨n, hn⟩ := hf.max hg
  refine ⟨n+1, fun x => ?_⟩
  rw [pow_succ', add_mul, two_mul]
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (hn x)
  exact (add_le_add h₁ h₂).trans (le_add_of_nonneg_right (by positivity))

theorem mul (hf : Bd x₀ f) (hg : Bd x₀ g) (h : ∀ x, 0 ≤ g x) :
    Bd x₀ (fun x => f x * g x) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  exact ⟨n+m, fun x => by
    rw [pow_add]; exact mul_le_mul (hn x) (hm x) (h x) (by positivity)⟩

theorem pow (hf : Bd x₀ f) (n : ℕ) (h : ∀ x, 0 ≤ f x) :
    Bd x₀ (fun x => f x ^ n) := by
  obtain ⟨m, hm⟩ := hf
  exact ⟨m*n, fun x => by rw [pow_mul]; exact pow_le_pow_left₀ (h x) (hm x) _⟩

end Slow.Bd

theorem Slow.bd_dist {f : X → Y} (hf : Slow f) (y : Y) (x₀ : X) :
    Bd x₀ (fun x => dist (f x) y) :=
  Bd.mono (Bd.add (hf.growth x₀) (Bd.const (dist (f x₀) y))) (fun _ => dist_triangle ..)

theorem Slow.bd {f : X → ℝ} (hf : Slow f) (x₀ : X) : Bd x₀ f :=
  (hf.bd_dist 0 x₀).mono (fun x => by rw [Real.dist_eq, sub_zero]; exact le_abs_self _)

variable {E : Type*} [SeminormedAddCommGroup E]

theorem Slow.bd_norm {f : X → E} (hf : Slow f) (x₀ : X) : Bd x₀ (fun x => ‖f x‖) := by
  simpa only [dist_zero_right] using hf.bd_dist 0 x₀

end majorant

namespace Slow

theorem of_sep_dist {f : X → Y} (y : Y)
    (h : ∀ x₀, Bd x₀ (fun x => dist (f x) y))
    (hm : ∀ (s : Set X), [SecondCountableTopology s] →
      StronglyMeasurable[borel s] (fun x : s => f x)) : Slow f :=
  ⟨fun x₀ => ((h x₀).add (Bd.const (dist y (f x₀)))).mono (fun _ => dist_triangle ..), hm⟩

theorem of_continuous_dist {f : X → Y} {g : X → ℝ}
    (hc : Continuous f) (hg : Slow g) (y : Y) (h : ∀ x, dist (f x) y ≤ g x) :
    Slow f := by
  refine of_sep_dist y (fun x₀ => (hg.bd x₀).mono h) (fun s _ => ?_)
  borelize (s : Type _)
  exact (hc.comp continuous_subtype_val).stronglyMeasurable

theorem of_bounded {f : X → Y} (hc : Continuous f) (y : Y)
    (C : ℝ) (h : ∀ x, dist (f x) y ≤ C) : Slow f := by
  refine of_sep_dist y (fun _ => (Bd.const C).mono h) (fun s _ => ?_)
  borelize (s : Type _)
  exact (hc.comp continuous_subtype_val).stronglyMeasurable

theorem of_stronglyMeasurable_dist [MeasurableSpace X] [BorelSpace X]
    {f : X → Y} {g : X → ℝ}
    (hm : StronglyMeasurable f) (hg : Slow g) (y : Y) (h : ∀ x, dist (f x) y ≤ g x) :
    Slow f :=
  of_sep_dist y (fun x₀ => (hg.bd x₀).mono h) fun s _ => by
    rw [← BorelSpace.measurable_eq]
    exact hm.comp_measurable measurable_subtype_coe

variable {E : Type*} [SeminormedAddCommGroup E]

theorem of_continuous {f : X → E} {g : X → ℝ}
    (hc : Continuous f) (hg : Slow g) (h : ∀ x, ‖f x‖ ≤ g x) : Slow f :=
  of_continuous_dist hc hg 0 (by simpa)

theorem of_stronglyMeasurable [MeasurableSpace X] [BorelSpace X]
    {f : X → E} {g : X → ℝ}
    (hm : StronglyMeasurable f) (hg : Slow g) (h : ∀ x, ‖f x‖ ≤ g x) : Slow f :=
  of_stronglyMeasurable_dist hm hg 0 (by simpa)

theorem of_lipschitz {f : X → Y} {K : NNReal} (h : LipschitzWith K f) : Slow f := by
  refine ⟨fun x₀ => ((Bd.const (K:ℝ)).mul Bd.base (fun _ => dist_nonneg)).mono
    (fun _ => h.dist_le_mul ..), fun s _ => ?_⟩
  borelize (s : Type _)
  exact (h.continuous.comp continuous_subtype_val).stronglyMeasurable

theorem comp_meas {f : Y → Z} {Ω : Type*} [MeasurableSpace Ω] {g : Ω → Y}
    (hf : Slow f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun x => f (g x)) := by
  borelize Y
  let s := Set.range g
  let : SecondCountableTopology s := hg.isSeparable_range.secondCountableTopology
  have h := hf.onSep s
  rw [← BorelSpace.measurable_eq] at h
  exact h.comp_measurable (show Measurable (fun x => (⟨g x, x, rfl⟩ : s)) from
    hg.measurable.subtype_mk)

theorem stronglyMeasurable [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {f : X → Y} (hf : Slow f) : StronglyMeasurable f :=
  hf.comp_meas continuous_id.stronglyMeasurable

theorem measurable [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Slow f) : Measurable f :=
  hf.stronglyMeasurable.measurable

@[fun_prop] theorem const (y : Y) : Slow (fun _ : X => y) :=
  of_bounded continuous_const y 0 (by simp)

@[fun_prop] theorem id : Slow (fun x : X => x) :=
  of_lipschitz LipschitzWith.id

@[fun_prop] theorem comp {f : Y → Z} {g : X → Y} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => f (g x)) := by
  refine ⟨fun x₀ => ?_, fun s _ => by
    borelize (s : Type _); exact hf.comp_meas (hg.onSep s)⟩
  obtain ⟨n, hn⟩ := hf.growth (g x₀)
  exact (((Bd.const 2).add (hg.growth x₀)).pow n (fun x => by positivity)).mono (fun _ => hn _)

@[fun_prop] theorem prodMk {f : X → Y} {g : X → Z} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => (f x, g x)) := by
  refine ⟨fun x₀ => ?_, fun s _ => (hf.onSep s).prodMk (hg.onSep s)⟩
  simp only [Prod.dist_eq]
  exact Bd.max (hf.growth x₀) (hg.growth x₀)

@[fun_prop] theorem fst {f : X → Y × Z} (hf : Slow f) : Slow (fun x => (f x).1) :=
  (of_lipschitz LipschitzWith.prod_fst).comp hf

@[fun_prop] theorem snd {f : X → Y × Z} (hf : Slow f) : Slow (fun x => (f x).2) :=
  (of_lipschitz LipschitzWith.prod_snd).comp hf

section pi

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, PseudoMetricSpace (V i)]

private theorem pi_meas {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ∀ i, V i}
    (hf : ∀ i, StronglyMeasurable (fun x => f x i)) : StronglyMeasurable f := by
  let s i := Set.range (fun x => f x i)
  let (i : ι) : SecondCountableTopology (s i) :=
    (hf i).isSeparable_range.secondCountableTopology
  let (i : ι) : MeasurableSpace (V i) := borel _
  let (i : ι) : BorelSpace (V i) := ⟨rfl⟩
  let g : Ω → ∀ i, s i := fun x i => ⟨f x i, x, rfl⟩
  have hg : Measurable g := Measurable.of_eval (f := g) (fun i => (hf i).measurable.subtype_mk)
  have hc : Continuous (fun x : ∀ i, s i => fun i => (x i).val) := by fun_prop
  exact hc.comp_stronglyMeasurable hg.stronglyMeasurable

@[fun_prop] theorem pi {f : X → ∀ i, V i}
    (hf : ∀ i, Slow (fun x => f x i)) : Slow (fun x i => f x i) := by
  refine ⟨fun x₀ => ?_, fun s _ => by
    borelize (s : Type _)
    exact pi_meas fun i => (hf i).onSep s⟩
  choose n hn using (fun i => (hf i).growth x₀)
  refine ⟨Finset.univ.sup n, fun x => (dist_pi_le_iff (by positivity)).mpr ?_⟩
  exact fun i => (hn i x).trans <| Bd.mono_pow _ <| Finset.le_sup (Finset.mem_univ i)

@[fun_prop] theorem apply (i : ι) : Slow (fun f : ∀ i, V i => f i) :=
  of_lipschitz (K := 1) <| lipschitzWith_iff_dist_le_mul.mpr (fun f g => by
    simpa using dist_le_pi_dist f g i)

theorem eval {f : X → ∀ i, V i} (hf : Slow f) (i : ι) : Slow (fun x => f x i) :=
  (Slow.apply i).comp hf

end pi

section piecewise

variable [MeasurableSpace X] [BorelSpace X]

@[fun_prop] theorem ite {p : X → Prop} [DecidablePred p] {f g : X → Y} (hf : Slow f) (hg : Slow g)
    (hp : MeasurableSet {x | p x}) : Slow (fun x => if p x then f x else g x) := by
  constructor
  · intro x₀
    let y := if p x₀ then f x₀ else g x₀
    refine Bd.mono (f := fun x => dist (if p x then f x else g x) y)
      ((hf.bd_dist y x₀).max (hg.bd_dist y x₀)) ?_
    intro x
    split <;> simp
  · intro s _
    have hp' : MeasurableSet[borel s] {x : s | p x} := by
      rw [← BorelSpace.measurable_eq]
      exact measurable_subtype_coe hp
    exact (hf.onSep s).ite hp' (hg.onSep s)

@[fun_prop] theorem indicator [Zero Y] {f : X → Y} (hf : Slow f)
    {s : Set X} (hs : MeasurableSet s) : Slow (s.indicator f) := by
  classical
  exact hf.ite (const 0) hs

end piecewise

end Slow
end OAI.NumberTheory.BSD
