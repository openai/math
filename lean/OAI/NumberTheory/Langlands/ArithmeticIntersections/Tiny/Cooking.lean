module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.TinyDish
import OAI.NumberTheory.Langlands.LMS.Determine

/-!
# Closure of measurable sections on subsystems
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny

set_option autoImplicit false
open MeasureTheory Filter Topology LMS
open scoped Classical

section

variable {Ω : Type} [MeasurableSpace Ω] {X Y Z : Ω → Type}
variable [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
  [∀ i, TopologicalSpace (Z i)]

/-- Closure generated freely fibrewise. Limits need only be sequential. -/
inductive Extend (P : (∀ i, X i) → Prop) : (∀ i, X i) → Prop where
| base {x} (hx : P x) : Extend P x
| lim {x : ℕ → ∀ i, X i} {y} (hx : ∀ n, Extend P (x n))
  (h : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i))) : Extend P y
| branch {x y} {s : Set Ω} (hx : Extend P x) (hy : Extend P y) (hs : MeasurableSet s) :
    Extend P (fun i => if i ∈ s then x i else y i)
| spice {x y} (hx : Extend P x) (h : ∀ t ⊆ {i | x i ≠ y i}, MeasurableSet t) : Extend P y

variable {P : (∀ i, X i) → Prop} {Q : (∀ i, Y i) → Prop} {R : (∀ i, Z i) → Prop}

theorem Extend.lift {x} (hx : Extend P x)
    {f : ∀ i, X i → Y i} (hc : ∀ i, Continuous (f i))
    (hf : ∀ a, P a → Extend Q (fun i => f i (a i))) :
    Extend Q (fun i => f i (x i)) := by
  induction hx with
  | base ha => exact hf _ ha
  | lim _ h ih => exact Extend.lim ih fun i => ((hc i).tendsto _).comp (h i)
  | branch _ _ hs ih ih' => simp only [apply_ite]; exact Extend.branch ih ih' hs
  | spice _ h ih =>
    exact Extend.spice ih fun _ ht => h _ fun i hi => mt (congrArg (f i)) (ht hi)

theorem Extend.map {x} (hx : Extend P x)
    {f : ∀ i, X i → Y i} (hc : ∀ i, Continuous (f i))
    (hf : ∀ a, P a → Q (fun i => f i (a i))) :
    Extend Q (fun i => f i (x i)) :=
  hx.lift hc (fun a ha => .base (hf a ha))

theorem Extend.map₂ {x y} (hx : Extend P x) (hy : Extend Q y)
    {f : ∀ i, X i × Y i → Z i} (hc : ∀ i, Continuous (f i))
    (hf : ∀ a b, P a → Q b → R (fun i => f i (a i, b i))) :
    Extend R (fun i => f i (x i, y i)) :=
  hx.lift (fun i => (hc i).comp (continuous_id.prodMk continuous_const)) (fun a ha =>
    hy.map (fun i => (hc i).comp (continuous_const.prodMk continuous_id))
      (fun b hb => hf a b ha hb))

theorem Extend.meas {x : Ω → ℝ} (hx : Extend Measurable x) : Measurable x := by
  induction hx with
  | base h => exact h
  | lim _ h ih => exact measurable_of_tendsto_metrizable ih (tendsto_pi_nhds.mpr h)
  | branch _ _ hs ih ih' => exact Measurable.ite hs ih ih'
  | @spice x y _ h ih =>
    intro s hs
    let d := {i | x i ≠ y i}
    have hd := h d (fun _ hi => hi)
    have : y ⁻¹' s = (y ⁻¹' s ∩ d) ∪ ((x ⁻¹' s) \ d) := by
      ext i
      by_cases h : x i = y i <;> simp [d, h]
    rw [this]
    exact (h _ Set.inter_subset_right).union ((ih hs).diff hd)

theorem meas_readable : Readable (Measurable (α := Ω)) where
  const _ := measurable_const
  op _ hf _ _ hx hy := hf.measurable.comp (hx.prodMk hy)
  lim hx h := measurable_of_tendsto_metrizable hx (tendsto_pi_nhds.mpr h)

end

variable {C : Ac.{0}} [Tensor C] [Rows C] {Ω : Type} {S : Ω → LMS C}

section
variable [MeasurableSpace Ω]
variable (T : ∀ i, (S i).Subsys) (G : Family S)

def extended : Family S where
  has x := Extend G.has x ∧ ∀ i, (T i).has (x i)
  zero _ := ⟨.base (G.zero _), fun i => (T i).zero _⟩
  act hx e := ⟨hx.1.map (fun i => (S i).continuous_act e) (fun _ h => G.act h _),
    fun i => (T i).act (hx.2 i) e⟩
  shift hx t := ⟨hx.1.map (fun _ => (BTMetric.isometry_shift t).continuous)
    (fun _ h => G.shift h _), fun i => (T i).shift (hx.2 i) t⟩
  sum hx hy h := ⟨hx.1.map₂ hy.1 (fun i => (S i).continuous_sum h)
    (fun _ _ ha hb => G.sum ha hb _), fun i => (T i).sum (hx.2 i) (hy.2 i) h⟩
  mul hx hy := ⟨hx.1.map₂ hy.1 (fun i => (S i).continuous_mul ..)
    (fun _ _ ha hb => G.mul ha hb), fun i => (T i).mul (hx.2 i) (hy.2 i)⟩

theorem extended_full (h : G.Full) : (extended T G).Full where
  sup hx hy := ⟨hx.1.map₂ hy.1 (fun _ => BTMetric.lipschitz_sup.continuous)
    (fun _ _ ha hb => h.sup ha hb), fun i => (T i).sup (hx.2 i) (hy.2 i)⟩
  inf hx hy := ⟨hx.1.map₂ hy.1 (fun _ => BTMetric.lipschitz_inf.continuous)
    (fun _ _ ha hb => h.inf ha hb), fun i => (T i).inf (hx.2 i) (hy.2 i)⟩
  proj k _ hx := ⟨hx.1.map (fun i => (S i).continuous_proj k)
    (fun _ ha => h.proj _ ha), fun i => (T i).proj _ (hx.2 i)⟩
  rest k _ hx := ⟨hx.1.map (fun i => (S i).continuous_rest k)
    (fun _ ha => h.rest _ ha), fun i => (T i).rest _ (hx.2 i)⟩

theorem extended_meas (h : ReadDist Measurable G) :
    ReadDist Measurable (extended T G) := by
  intro _ _ _ hx hy
  exact Extend.meas (hx.1.map₂ hy.1 (fun _ => continuous_fst.dist continuous_snd)
    (fun _ _ ha hb => h ha hb))

end

public theorem cooking : Cooking := by
  constructor
  intro C _ _ Ω S d
  let := d.σ
  have := familyTheory.{0,0}
  obtain ⟨G, leG, full, meas, -⟩ := FamilyTheory.extend d.cooks Measurable meas_readable
    (fun _ _ _ hx hy => d.meas hx hy)
  let d' : Dish S :=
    { σ := d.σ
      small := d.small
      cooks := extended d.small G
      in_small h := h.2
      meas hx hy := extended_meas _ _ meas hx hy }
  refine ⟨d', { full := extended_full _ _ full, closed := ?_, ite := ?_, spice := ?_ },
    rfl, rfl, fun _ _ hx => ⟨.base (leG hx), d.in_small hx⟩⟩
  · intro _ _ _ hx h
    exact ⟨.lim (fun n => (hx n).1) h, fun i =>
      ((d.small i).closed _).mem_of_tendsto (h i) (Eventually.of_forall fun n => (hx n).2 i)⟩
  · intro _ _ _ _ hx hy hs
    refine ⟨.branch hx.1 hy.1 hs, fun i => ?_⟩
    dsimp only
    split
    · exact hx.2 i
    · exact hy.2 i
  · intro _ _ _ hx hy h
    exact ⟨.spice hx.1 h, hy⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
