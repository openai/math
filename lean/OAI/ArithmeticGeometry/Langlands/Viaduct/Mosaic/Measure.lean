module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Split
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
Realizing the moment functionals as measures.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI.NumberTheory.Langlands.Grid

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic

lemma word_meas (u : Word) : MeasurableSet (u.eval light) := (word_clopen u).1.measurableSet

private def force (z : Edge) (b : Bool) (x : Pattern) : Pattern :=
  fun i j => if (i, j) = z then b else x i j

private lemma force_meas (z : Edge) (b : Bool) : Measurable (force z b) := by
  unfold force
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  split_ifs <;> fun_prop

private lemma force_preimage (z : Edge) (b : Bool) (u : Word) :
    force z b ⁻¹' u.eval light = (flipWord z b u).eval light := by
  rw [Expr.preimage, flipWord, Expr.eval_inlay]
  congr 1
  ext e x
  by_cases h : e = z <;> cases b <;> simp [light, force, h]

private lemma map_real {f : Pattern → Pattern} (hf : Measurable f)
    (μ : Measure Pattern) (u : Word) :
    (μ.map f).real (u.eval light) = μ.real (f ⁻¹' u.eval light) := by
  simp only [measureReal_def, Measure.map_apply hf (word_meas u)]

namespace Decoration
namespace Fits
variable {d : Decoration} {r : Word → ℝ} {density η : ℝ}
 (h : d.Fits r density η)

set_option backward.isDefEq.respectTransparency.types false in
private lemma base (p q : Term) :
    ∃ μ : Measure Pattern, IsFiniteMeasure μ ∧ ∀ u : Word, u.inks ⊆ ∅ →
    μ.real (u.eval light) = d.splitMass p q u := by
  let c : NNReal := ⟨_, d.splitMass_nonneg p q .top⟩
  refine ⟨c • Measure.dirac default, inferInstance, ?_⟩
  intro u hu
  have hb : (u.eval light = ⊤ ∧ u.eval d.edge = ⊤) ∨ (u.eval light = ⊥ ∧ u.eval d.edge = ⊥) := by
    refine u.eval_rel_inks (fun a b => (a = ⊤ ∧ b = ⊤) ∨ (a = ⊥ ∧ b = ⊥))
      (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) ?_ ?_ (fun i hi => by simpa using hu hi)
    all_goals rintro _ _ _ _ (⟨rfl, rfl⟩|⟨rfl, rfl⟩) (⟨rfl, rfl⟩|⟨rfl, rfl⟩) <;> simp
  rcases hb with ⟨hl, he⟩ | ⟨hl, he⟩ <;> simp [splitMass, hl, he, c]
  rfl

include h

private lemma finite_measure (p q : Term) (s : Finset Edge) :
    ∃ μ : Measure Pattern, IsFiniteMeasure μ ∧ ∀ u : Word, u.inks ⊆ s →
    μ.real (u.eval light) = d.splitMass p q u := by
  induction s using Finset.induction_on generalizing p q with
  | empty => exact base p q
  | @insert z s hz ih =>
    obtain ⟨μ, _, hm⟩ := ih p (.sup q (torch z))
    obtain ⟨ν, _, hn⟩ := ih (.inf p (torch z)) q
    refine ⟨μ.map (force z false) + ν.map (force z true), inferInstance, ?_⟩
    intro u hu
    have flip (b) : (flipWord z b u).inks ⊆ s := by
      refine (inks_flipWord z b u).trans ?_
      intro e he
      obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
      exact (Finset.mem_insert.mp (hu he)).resolve_left hne
    rw [measureReal_add_apply, map_real (force_meas ..), map_real (force_meas ..),
      force_preimage, force_preimage, hm _ (flip _), hn _ (flip _)]
    exact (h.split_at p q z u).symm

theorem measure (p q : Term) :
    ∃ μ : Measure Pattern, IsFiniteMeasure μ ∧ ∀ u : Word,
    μ.real (u.eval light) = d.splitMass p q u := by
  let c : NNReal := ⟨_, d.splitMass_nonneg p q .top⟩
  let t (u : Word) := {μ : FiniteMeasure Pattern | μ.toMeasure.real (u.eval light) = d.splitMass p q u}
  have hc (u) : IsClosed (t u) := by
    apply isClosed_eq _ continuous_const
    let f : C(Pattern, ℝ) :=
      ⟨(u.eval light).indicator (fun _ => 1), (word_clopen u).continuous_indicator continuous_const⟩
    refine (FiniteMeasure.continuous_integral_continuousMap f).congr ?_
    intro μ
    simp [f, integral_indicator (word_meas u)]
  have hw (w : Finset Word) :
     ({μ : FiniteMeasure Pattern | μ.mass ≤ c} ∩ ⋂ u ∈ w, t u).Nonempty := by
    obtain ⟨μ, hf, hm⟩ := h.finite_measure p q (w.biUnion Expr.inks)
    refine ⟨⟨μ, hf⟩, NNReal.coe_le_coe.mp ?_, Set.mem_iInter₂.mpr ?_⟩
    · exact (hm .top (by simp)).le
    · intro u hu
      exact hm u (fun _ he => Finset.mem_biUnion.mpr ⟨u, hu, he⟩)
  obtain ⟨μ, _, hm⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Pattern c).inter_iInter_nonempty t hc hw
  exact ⟨μ, inferInstance, Set.mem_iInter.mp hm⟩

end Fits
end Decoration

def wordEvents : Set (Set Pattern) := Set.range fun u : Word => u.eval light

lemma generate_words :
    (inferInstance : MeasurableSpace Pattern) = MeasurableSpace.generateFrom wordEvents := by
  apply le_antisymm
  · suffices @Measurable Pattern Pattern (MeasurableSpace.generateFrom wordEvents) inferInstance id from
      fun _ h => this h
    let : MeasurableSpace Pattern := MeasurableSpace.generateFrom wordEvents
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    apply measurable_to_countable'
    have h : MeasurableSet[MeasurableSpace.generateFrom wordEvents] (light (i, j)) :=
      MeasurableSpace.measurableSet_generateFrom ⟨.var (i, j), rfl⟩
    intro b
    change MeasurableSet[_] (blink (i, j) b)
    cases b
    · rw [blink_false]; exact h.compl
    · exact h
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨u, rfl⟩
    exact word_meas u

lemma pi_words : IsPiSystem wordEvents := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _
  exact ⟨.inf u v, rfl⟩

lemma word_ext {μ ν : Measure Pattern} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u : Word, μ.real (u.eval light) = ν.real (u.eval light)) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => Set.univ)
    generate_words pi_words (Set.iUnion_const _) (fun _ => ⟨.top, rfl⟩) (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨u, rfl⟩
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h u)

structure Canvas where
  μ : Measure Pattern
  [prob : IsProbabilityMeasure μ]
  r : Word → ℝ
  density : ℝ
  fabric : Fabric r density
  word (u : Word) : μ.real (u.eval light) = r u

attribute [instance] Canvas.prob

theorem exists_canvas {r : Word → ℝ} {density} (hf : Fabric r density)
    (hd : Decorated r density) : ∃ c : Canvas, c.r = r ∧ c.density = density := by
  obtain ⟨d, h⟩ := hd 1 one_pos le_rfl
  obtain ⟨μ, _, hm⟩ := h.measure .top .bot
  simp [Decoration.splitMass, h.edge] at hm
  have : IsProbabilityMeasure μ := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp
    simpa [measureReal_def] using (hm .top).trans ((h.edge _).symm.trans h.top)
  exact ⟨{μ, r, density, fabric := hf, word := hm}, rfl, rfl⟩

namespace Canvas

open NumberTheory.Langlands

variable (c : Canvas)

theorem dominated {d : Decoration} {η} (h : d.Fits c.r c.density η) (p : Term) :
    ∃ ν : Measure Pattern, ν ≤ c.μ ∧
      ∀ u : Word, ν.real (u.eval light) = rk (d.form p ⊓ u.eval d.edge) := by
  obtain ⟨ν, _, hν⟩ := h.measure p .bot
  simp [Decoration.splitMass] at hν
  refine ⟨ν, ?_, hν⟩
  obtain ⟨ξ, _, hξ⟩ := h.measure .top p
  have : c.μ = ν + ξ := by
    apply word_ext
    intro u
    rw [c.word, measureReal_add_apply, hν, hξ]
    simp [Decoration.splitMass, inf_comm, h.edge]
  rw [this]
  exact le_add_of_nonneg_right bot_le

theorem mp (i j : ℕ → ℕ) (hi : Function.Injective i) (hj : Function.Injective j) :
    MeasurePreserving (read i j) c.μ c.μ := by
  have m := (continuous_read i j).measurable
  refine ⟨m, word_ext ?_⟩
  intro u
  rw [map_real m, preimage_word, c.word, c.word, c.fabric.exchange i j hi hj]

private lemma half (i j u v : ℕ → ℕ) (t : Set Pattern)
    (h : ∀ p : Word,
      c.μ.real (read i j ⁻¹' p.eval light ∩ read u v ⁻¹' t) =
      c.μ.real (p.eval light) * c.μ.real t)
    (s : Set Pattern) (hs : MeasurableSet s) :
    c.μ.real (read i j ⁻¹' s ∩ read u v ⁻¹' t) = c.μ.real s * c.μ.real t := by
  let ν := (c.μ.restrict (read u v ⁻¹' t)).map (read i j)
  have m := (continuous_read i j).measurable
  have app (a) (ha : MeasurableSet a) :
     ν.real a = c.μ.real (read i j ⁻¹' a ∩ read u v ⁻¹' t) := by
    simp only [ν, measureReal_def, Measure.map_apply m ha, Measure.restrict_apply (m ha)]
  let x : NNReal := ⟨c.μ.real t, measureReal_nonneg⟩
  have eq : ν = x • c.μ := by
    apply word_ext
    intro p
    rw [app _ (word_meas p), h, measureReal_nnreal_smul_apply, mul_comm]
    rfl
  rw [← app s hs, eq, measureReal_nnreal_smul_apply, mul_comm]
  rfl

theorem dissociation (i j u v : ℕ → ℕ) (hi : Function.Injective i) (hj : Function.Injective j)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (di : Disjoint (Set.range i) (Set.range u)) (dj : Disjoint (Set.range j) (Set.range v))
    (s t : Set Pattern) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    c.μ (read i j ⁻¹' s ∩ read u v ⁻¹' t) = c.μ s * c.μ t := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul]
  refine c.half i j u v t ?_ s hs
  intro p
  rw [Set.inter_comm, mul_comm]
  refine c.half u v i j _ ?_ t ht
  intro q
  rw [Set.inter_comm, mul_comm, preimage_word, preimage_word, c.word p, c.word q]
  exact (c.word (.inf _ _)).trans (c.fabric.disjoint i j u v hi hj hu hv di dj p q)

end Canvas

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic
