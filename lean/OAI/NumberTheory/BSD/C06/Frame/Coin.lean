module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Frame

structure Coin (Ω : Type) [MeasurableSpace Ω] where
  run : Ω → ℝ
  measurable : Measurable run
  nonneg (x) : 0 ≤ run x
  le_one (x) : run x ≤ 1

namespace Coin

variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]

instance : CoeFun (Coin Ω) (fun _ => Ω → ℝ) := ⟨run⟩

@[ext] lemma ext {f g : Coin Ω} (h : ∀ x, f x = g x) : f = g := by
  obtain ⟨_, _, _, _⟩ := f
  obtain ⟨_, _, _, _⟩ := g
  obtain rfl := funext h
  rfl

instance : Zero (Coin Ω) := ⟨⟨fun _ => 0, measurable_const, fun _ => le_rfl, fun _ => zero_le_one⟩⟩

instance : One (Coin Ω) := ⟨⟨fun _ => 1, measurable_const, fun _ => zero_le_one, fun _ => le_rfl⟩⟩

@[simp] lemma zero_apply (x : Ω) : (0 : Coin Ω) x = 0 := rfl
@[simp] lemma one_apply (x : Ω) : (1 : Coin Ω) x = 1 := rfl

variable (μ : Measure Ω) (f g h : Coin Ω)

/-- Independent and. -/
instance : Mul (Coin Ω) where
  mul f g := ⟨fun x => f x * g x, f.measurable.mul g.measurable,
    fun x => mul_nonneg (f.nonneg x) (g.nonneg x),
    fun x => (mul_le_of_le_one_left (g.nonneg x) (f.le_one x)).trans (g.le_one x)⟩

@[simp] lemma mul_apply (x : Ω) : (f * g) x = f x * g x := rfl

lemma times_assoc : f * g * h = f * (g * h) := ext fun _ => mul_assoc _ _ _

/-- Independent or. -/
def either : Coin Ω where
  run x := f x + g x - f x * g x
  measurable := (f.measurable.add g.measurable).sub (f.measurable.mul g.measurable)
  nonneg x := by cash [f.nonneg x, g.nonneg x, g.le_one x]
  le_one x := by cash [f.le_one x, g.le_one x]

@[simp] lemma either_apply (x : Ω) :
    f.either g x = f x + g x - f x * g x := rfl

lemma either_assoc : (f.either g).either h = f.either (g.either h) :=
  ext fun _ => by simp only [either_apply]; ring

def pre {φ : Ψ → Ω} (hm : Measurable φ) : Coin Ψ where
  run x := f (φ x)
  measurable := f.measurable.comp hm
  nonneg _ := f.nonneg _
  le_one _ := f.le_one _

@[simp] lemma pre_apply {φ : Ψ → Ω} (hm : Measurable φ) (x : Ψ) :
    f.pre hm x = f (φ x) := rfl

variable {s t : Set Ω}

def event (hs : MeasurableSet s) : Coin Ω where
  run := s.indicator (fun _ => 1)
  measurable := measurable_const.indicator hs
  nonneg x := by by_cases x ∈ s <;> simp [*]
  le_one x := by by_cases x ∈ s <;> simp [*]

lemma event_in (hs : MeasurableSet s) {x} (hx : x ∈ s) : event hs x = 1 :=
  indicator_of_mem hx (fun _ => (1 : ℝ))

lemma event_out (hs : MeasurableSet s) {x} (hx : x ∉ s) : event hs x = 0 :=
  indicator_of_notMem hx (fun _ => (1 : ℝ))

lemma event_inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    event (hs.inter ht) = event hs * event ht := by
  ext x
  simp only [event, mul_apply]
  by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [Set.indicator, *]

lemma event_pre {φ : Ψ → Ω} (hm : Measurable φ) (hs : MeasurableSet s) :
    (event hs).pre hm = event (hm hs) := by
  ext x
  by_cases hx : x ∈ φ ⁻¹' s
  · rw [event_in _ hx, pre_apply]; exact event_in _ hx
  · rw [event_out _ hx, pre_apply]; exact event_out _ hx

lemma integrable {μ : Measure Ω} [IsFiniteMeasure μ] : Integrable f.run μ :=
  (integrable_const (1 : ℝ)).mono' f.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (f.nonneg x)]; exact f.le_one x)

def diff : Coin Ω where
  run x := f x + g x - 2 * (f x * g x)
  measurable := (f.measurable.add g.measurable).sub
    (measurable_const.mul (f.measurable.mul g.measurable))
  nonneg x := by cash [f.nonneg x, g.nonneg x, f.le_one x, g.le_one x]
  le_one x := by cash [f.nonneg x, g.nonneg x, f.le_one x, g.le_one x]

lemma diff_apply (x : Ω) : f.diff g x = f x + g x - 2 * (f x * g x) := rfl

def mass (μ : Measure Ω) (f : Coin Ω) := ∫ x, f x ∂μ

def discord (μ : Measure Ω) (f g : Coin Ω) : ℝ := mass μ (f.diff g)

lemma mass_nonneg : 0 ≤ mass μ f := integral_nonneg f.nonneg

lemma discord_nonneg : 0 ≤ discord μ f g := mass_nonneg _ _

lemma discord_comm : discord μ f g = discord μ g f :=
  congrArg (mass μ) (ext fun _ => by rw [diff_apply, diff_apply, add_comm, mul_comm (f _) (g _)])

lemma discord_zero : discord μ f 0 = mass μ f :=
  congrArg (mass μ) (ext fun _ => by simp [diff_apply])

@[simp] lemma mass_zero : mass μ 0 = 0 := by simp [mass]

@[simp] lemma mass_one : mass μ 1 = μ.real univ := by simp [mass]

lemma mass_event (hs : MeasurableSet s) : mass μ (event hs) = μ.real s := by
  simp [mass, event, integral_indicator hs]

@[simp] lemma discord_event_self (hs : MeasurableSet s) :
    discord μ (event hs) (event hs) = 0 := by
  rw [discord, show (event hs).diff (event hs) = 0 from ?_, mass_zero]
  ext x
  rw [diff_apply, zero_apply]
  by_cases hx : x ∈ s
  · rw [event_in _ hx]; ring
  · rw [event_out _ hx]; ring

lemma discord_pre {φ : Ψ → Ω} (hm : Measurable φ) (ν : Measure Ψ) :
    discord ν (f.pre hm) (g.pre hm) = discord (ν.map φ) f g :=
  (integral_map hm.aemeasurable (f.diff g).measurable.aestronglyMeasurable).symm

variable [IsFiniteMeasure μ]

lemma discord_add_measure (ν : Measure Ω) [IsFiniteMeasure ν] :
    discord (μ + ν) f g = discord μ f g + discord ν f g :=
  integral_add_measure (f.diff g).integrable (f.diff g).integrable

lemma discord_eq :
    discord μ f g = mass μ f + mass μ g - 2 * mass μ (f * g) := by
  unfold discord mass
  rw [← integral_add f.integrable g.integrable, ← integral_const_mul]
  exact integral_sub (f.integrable.add g.integrable) ((f*g).integrable.const_mul 2)

lemma discord_triangle :
    discord μ f h ≤ discord μ f g + discord μ g h := by
  unfold discord mass
  rw [← integral_add (f.diff g).integrable (g.diff h).integrable]
  apply integral_mono (f.diff h).integrable ((f.diff g).integrable.add (g.diff h).integrable)
  intro x
  change f.diff h x ≤ f.diff g x + g.diff h x
  simp only [diff_apply]
  cash [f.nonneg x, g.nonneg x, h.nonneg x, f.le_one x, g.le_one x, h.le_one x,
    f x * (1 - g x) * h x, (1 - f x) * g x * (1 - h x)]

lemma mass_le_mass_add_discord :
    mass μ f ≤ mass μ g + discord μ f g := by
  rw [← discord_zero, ← discord_zero μ g, add_comm]
  exact discord_triangle ..

lemma mass_either :
    mass μ (f.either g) = mass μ f + mass μ g - mass μ (f * g) := by
  unfold mass
  rw [← integral_add f.integrable g.integrable]
  exact integral_sub (f.integrable.add g.integrable) (f*g).integrable

end Coin

/-- Density hypotheses: closed under the binary operations,
and able to distinguish points in either direction. -/
structure Rich {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] (R : Set (Coin Ω)) : Prop where
  continuous : ∀ f ∈ R, Continuous f.run
  zero : 0 ∈ R
  one : 1 ∈ R
  mul : ∀ ⦃f⦄, f ∈ R → ∀ ⦃g⦄, g ∈ R → f * g ∈ R
  either : ∀ ⦃f⦄, f ∈ R → ∀ ⦃g⦄, g ∈ R → f.either g ∈ R
  sep : ∀ ⦃x y : Ω⦄, x ≠ y → ∃ f ∈ R, f x < f y

namespace Rich

/-! A closed nonempty set of pairs (x, y) in the unit interval,
closed under squaring and dual squaring, realizes (0, 1) whenever
it realizes a positive gap y−x. -/

private lemma boost (K : Set (ℝ × ℝ)) (cl : IsClosed K)
    (interval : K ⊆ Icc (0, 0) (1, 1))
    (sq : Set.MapsTo (fun z => (z.1 * z.1, z.2 * z.2)) K K)
    (or : Set.MapsTo (fun z => (z.1 + z.1 - z.1 * z.1, z.2 + z.2 - z.2 * z.2)) K K)
    (good : ∃ z ∈ K, z.1 < z.2) :
    (0, 1) ∈ K := by
  obtain ⟨z, hz, hz'⟩ := good
  obtain ⟨⟨x, y⟩, h, hm⟩ := (isCompact_Icc.of_isClosed_subset cl interval).exists_isMaxOn
    ⟨z, hz⟩ (continuous_snd.sub continuous_fst).continuousOn
  have maxg {u v} (h : (u, v) ∈ K) : v - u ≤ y - x := hm h
  have xy : x < y := sub_pos.mp ((sub_pos.mpr hz').trans_le (hm hz))
  have tight {u v} (h : (u, v) ∈ K) (e : v-u = y-x) : v*v - u*u = y-x ∧ u+v = 1 := by
    have h₁ : v*v-u*u ≤ y-x := maxg (sq h)
    have h₂ : (v+v-v*v)-(u+u-u*u) ≤ y-x := maxg (or h)
    have h₃ : v*v-u*u = y-x := by cash
    refine ⟨h₃, mul_left_cancel₀ (sub_pos.mpr xy).ne' ?_⟩
    rw [mul_one, ← h₃]
    calc
      (v*v-u*u)*(u+v) = (v-u)*(u+v) := congrArg (· * (u+v)) (h₃.trans e.symm)
      _ = _ := by ring
  obtain ⟨e, s⟩ := tight h rfl
  have t : x*x+y*y = 1 := (tight (sq h) e).2
  obtain rfl : x = 0 := by cash [show 0 ≤ x from (interval h).1.1,
    show y ≤ 1 from (interval h).2.2]
  obtain rfl : y = 1 := by simpa using s
  exact h

variable {Ω : Type} [MeasurableSpace Ω]

/-- Threshold pairs: there is f ≤ x on s and ≥ y on t. -/
private def levels (R : Set (Coin Ω)) (s t : Set Ω) : Set (ℝ × ℝ) :=
  {z | z ∈ Icc (0, 0) (1, 1) ∧ ∃ f ∈ R, (∀ x ∈ s, f x ≤ z.1) ∧ ∀ y ∈ t, z.2 ≤ f y}

/-- Strict uniform separation. -/
private def Sep (R : Set (Coin Ω)) (s t : Set Ω) : Prop :=
  ∃ z ∈ levels R s t, z.1 < z.2

variable {R : Set (Coin Ω)} {s t u v : Set Ω}

private lemma shrink (hs : s ⊆ u) (ht : t ⊆ v) (h : Sep R u v) :
    Sep R s t := by
  obtain ⟨z, ⟨hz, f, hf, a, b⟩, g⟩ := h
  exact ⟨z, ⟨hz, f, hf, fun x hx => a x (hs hx), fun y hy => b y (ht hy)⟩, g⟩

variable [TopologicalSpace Ω] (rich : Rich R)
include rich

private lemma empty_left : Sep R ∅ t :=
  ⟨(0, 1), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩, 1, rich.one,
    fun _ hx => hx.elim, fun _ _ => le_rfl⟩, zero_lt_one⟩

private lemma empty_right : Sep R s ∅ :=
  ⟨(0, 1), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩, 0, rich.zero,
    fun _ _ => le_rfl, fun _ hx => hx.elim⟩, zero_lt_one⟩

private lemma approx (H : Sep R s t) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ R, (∀ x ∈ s, f x ≤ ε) ∧ ∀ y ∈ t, 1 - ε ≤ f y := by
  have ok : (0, 1) ∈ closure (levels R s t) := by
    refine boost _ isClosed_closure (closure_minimal (fun _ hz => hz.1) isClosed_Icc)
      (Set.MapsTo.closure ?_ (by fun_prop)) (Set.MapsTo.closure ?_ (by fun_prop)) ?_
    · rintro ⟨a, b⟩ ⟨⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩, f, hf, h1, h2⟩
      dsimp only at *
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, f*f, rich.mul hf hf, ?_, ?_⟩
      · dsimp only; cash
      · dsimp only; cash
      · dsimp only; cash
      · dsimp only; cash
      · intro x hx
        simp only [Coin.mul_apply]
        cash [h1 x hx, f.nonneg x]
      · intro x hx
        simp only [Coin.mul_apply]
        cash [h2 x hx]
    · rintro ⟨a, b⟩ ⟨⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩, f, hf, h1, h2⟩
      dsimp only at *
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, f.either f, rich.either hf hf, ?_, ?_⟩
      · dsimp only; cash
      · dsimp only; cash
      · dsimp only; cash
      · dsimp only; cash
      · intro x hx
        simp only [Coin.either_apply]
        cash [h1 x hx, (1-f x)^2, (1-a)^2]
      · intro x hx
        simp only [Coin.either_apply]
        cash [h2 x hx, f.le_one x, (1-f x)^2, (1-b)^2]
    · obtain ⟨z, hz, k⟩ := H
      exact ⟨z, subset_closure hz, k⟩
  obtain ⟨z, ⟨h1, h2⟩, _, f, hf, a, b⟩ := mem_closure_iff.mp ok (Iio ε ×ˢ Ioi (1-ε))
    (isOpen_Iio.prod isOpen_Ioi) ⟨hε, sub_lt_self _ hε⟩
  exact ⟨f, hf, fun x hx => (a x hx).trans (le_of_lt h1),
    fun x hx => le_trans (le_of_lt h2) (b x hx)⟩

private lemma union_left (hs : Sep R s u) (ht : Sep R t u) : Sep R (s ∪ t) u := by
  obtain ⟨f, hf, f1, f2⟩ := approx rich hs (ε := 1/4) (by cash)
  obtain ⟨g, hg, g1, g2⟩ := approx rich ht (ε := 1/4) (by cash)
  refine ⟨(1/4, 1/2), ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    f * g, rich.mul hf hg, ?_, ?_⟩, by norm_num⟩
  · rintro x (hx|hx) <;> simp only [Coin.mul_apply]
    · cash [f1 x hx, f.nonneg x, g.le_one x]
    · cash [g1 x hx, g.nonneg x, f.le_one x]
  · intro x hx
    simp only [Coin.mul_apply]
    cash [f2 x hx, g2 x hx]

private lemma union_right (hs : Sep R u s) (ht : Sep R u t) : Sep R u (s ∪ t) := by
  obtain ⟨f, hf, f1, f2⟩ := approx rich hs (ε := 1/4) (by cash)
  obtain ⟨g, hg, g1, g2⟩ := approx rich ht (ε := 1/4) (by cash)
  refine ⟨(1/2, 3/4), ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    f.either g, rich.either hf hg, ?_, ?_⟩, by norm_num⟩
  · intro x hx
    simp only [Coin.either_apply]
    cash [f1 x hx, g1 x hx, f.nonneg x, g.nonneg x]
  · rintro x (hx|hx) <;> simp only [Coin.either_apply]
    · cash [f2 x hx, g.nonneg x, f.le_one x]
    · cash [g2 x hx, f.nonneg x, g.le_one x]

/-- Coins can distinguish disjoint compact sets uniformly. -/
theorem compact (hs : IsCompact s) (ht : IsCompact t) (d : Disjoint s t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ R, (∀ x ∈ s, f x ≤ ε) ∧ ∀ y ∈ t, 1 - ε ≤ f y := by
  refine approx rich ?_ hε
  refine hs.induction_on (p := fun u => Sep R u t) (empty_left rich)
    (fun _ _ h => shrink h Subset.rfl) (fun _ _ => union_left rich) ?_
  intro x hx
  refine ht.induction_on (p := fun v => ∃ u ∈ 𝓝[s] x, Sep R u v)
    ⟨_, Filter.univ_mem, empty_right rich⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨u, hu, hs⟩
    exact ⟨u, hu, shrink Subset.rfl h hs⟩
  · rintro _ _ ⟨u, hu, hs⟩ ⟨u', hu', hs'⟩
    exact ⟨_, inter_mem hu hu', union_right rich (shrink inter_subset_left Subset.rfl hs)
      (shrink inter_subset_right Subset.rfl hs')⟩
  · intro y hy
    obtain ⟨f, hf, h⟩ := rich.sep (show x ≠ y by
      rintro rfl
      exact Set.disjoint_left.mp d hx hy)
    obtain ⟨a, ha, ha'⟩ := exists_between h
    obtain ⟨b, hab, hb⟩ := exists_between ha'
    have c := rich.continuous f hf
    refine ⟨f.run ⁻¹' Ici b, mem_nhdsWithin_of_mem_nhds (c.continuousAt (Ici_mem_nhds hb)),
      f.run ⁻¹' Iic a, mem_nhdsWithin_of_mem_nhds (c.continuousAt (Iic_mem_nhds ha)),
      (a, b), ⟨?_, f, hf, fun _ hx => hx, fun _ hx => hx⟩, hab⟩
    have a0 := (f.nonneg x).trans ha.le
    have b1 := hb.le.trans (f.le_one y)
    exact ⟨⟨a0, a0.trans hab.le⟩, ⟨hab.le.trans b1, b1⟩⟩

/-- Approximate any event in discord (equivalently in L¹). -/
theorem exists_event [OpensMeasurableSpace Ω] [T2Space Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ R, Coin.discord μ f (Coin.event hs) < ε := by
  have hδ : 0 < ε/3 := by cash
  have small (u : Set Ω) (hu : MeasurableSet u) :
      ∃ K ⊆ u, IsCompact K ∧ μ.real (u \ K) < ε/3 := by
    obtain ⟨K, sub, k, h⟩ := hu.exists_isCompact_sdiff_lt (measure_ne_top μ u)
      (ENNReal.ofReal_pos.mpr hδ).ne'
    exact ⟨K, sub, k, (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp h⟩
  obtain ⟨K, sk, k, hk⟩ := small s hs
  obtain ⟨L, sl, l, hl⟩ := small sᶜ hs.compl
  let bad := (s \ K) ∪ (sᶜ \ L)
  have hb : MeasurableSet bad :=
    (hs.diff k.measurableSet).union (hs.compl.diff l.measurableSet)
  obtain ⟨δ, hδ, hm⟩ := exists_pos_mul_lt hδ (μ.real univ)
  obtain ⟨f, hf, f1, f2⟩ := rich.compact l k
    (Set.disjoint_left.mpr fun _ hx hy => sl hx (sk hy)) hδ
  refine ⟨f, hf, ?_⟩
  have bound (x) : f.diff (Coin.event hs) x ≤ δ + Coin.event hb x := by
    by_cases hx : x ∈ bad
    · rw [Coin.event_in hb hx]
      exact le_trans (Coin.le_one _ _) (le_add_of_nonneg_left hδ.le)
    rw [Coin.event_out hb hx, add_zero, Coin.diff_apply]
    by_cases hxs : x ∈ s
    · have hxk : x ∈ K := Classical.byContradiction fun h => hx (Or.inl ⟨hxs, h⟩)
      rw [Coin.event_in hs hxs]
      cash [f2 x hxk]
    · have hxl : x ∈ L := Classical.byContradiction fun h => hx (Or.inr ⟨hxs, h⟩)
      rw [Coin.event_out hs hxs]
      cash [f1 x hxl]
  calc
    _ ≤ ∫ x, (δ + Coin.event hb x) ∂μ :=
      integral_mono (Coin.integrable _) ((integrable_const δ).add (Coin.integrable _)) bound
    _ = μ.real univ * δ + μ.real bad := by
      rw [integral_add (integrable_const δ) (Coin.integrable _), integral_const,
        smul_eq_mul, ← Coin.mass_event μ hb]
      rfl
    _ < ε := by
      have h : μ.real bad ≤ μ.real (s \ K) + μ.real (sᶜ \ L) := measureReal_union_le ..
      cash

end Rich

end OAI.NumberTheory.BSD.C06.Frame
