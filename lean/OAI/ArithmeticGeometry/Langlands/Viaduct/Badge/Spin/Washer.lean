module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Spin.Shift

/-!
# Two-sided positive approximations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped symmDiff
open Mosaic NumberTheory.Langlands.Grid MeasureTheory Function

namespace Spin

variable {r : Word → ℝ} {μ : Measure Pattern}

variable {E D : Set Pattern}

def Lite (μ : Measure Pattern) (E : Set Pattern) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : Word, μ.real (p.eval light ∆ E) < ε

structure Washable (μ : Measure Pattern) (E : Set Pattern) : Prop where
  meas : MeasurableSet E
  yes : Lite μ E
  no : Lite μ Eᶜ

lemma Washable.compl (h : Washable μ E) : Washable μ Eᶜ :=
  ⟨h.meas.compl, h.no, by rw [compl_compl]; exact h.yes⟩

lemma Washable.full : Washable μ Set.univ := by
  refine ⟨MeasurableSet.univ, fun ε he => ⟨.top, ?_⟩, fun ε he => ⟨.bot, ?_⟩⟩ <;> simp [he]

section
variable [IsProbabilityMeasure μ]

lemma err_inter (A B E D : Set Pattern) :
    μ.real ((A ∩ B) ∆ (E ∩ D)) ≤ μ.real (A ∆ E) + μ.real (B ∆ D) := by
  refine le_trans (measureReal_mono ?_) (measureReal_union_le ..)
  intro x
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union]
  tauto

lemma Lite.inter (h : Lite μ E) (k : Lite μ D) : Lite μ (E ∩ D) := by
  intro ε he
  obtain ⟨p, hp⟩ := h _ (half_pos he)
  obtain ⟨q, hq⟩ := k _ (half_pos he)
  refine ⟨.inf p q, (err_inter ..).trans_lt ?_⟩
  linarith

lemma err_union (A B E D : Set Pattern) :
    μ.real ((A ∪ B) ∆ (E ∪ D)) ≤ μ.real (A ∆ E) + μ.real (B ∆ D) := by
  refine le_trans (measureReal_mono ?_) (measureReal_union_le ..)
  intro x
  simp only [Set.mem_symmDiff, Set.mem_union]
  tauto

lemma Lite.union (h : Lite μ E) (k : Lite μ D) : Lite μ (E ∪ D) := by
  intro ε he
  obtain ⟨p, hp⟩ := h _ (half_pos he)
  obtain ⟨q, hq⟩ := k _ (half_pos he)
  refine ⟨.sup p q, (err_union ..).trans_lt ?_⟩
  linarith

lemma Washable.inter (h : Washable μ E) (k : Washable μ D) : Washable μ (E ∩ D) :=
  ⟨h.meas.inter k.meas, h.yes.inter k.yes, by rw [Set.compl_inter]; exact h.no.union k.no⟩

lemma Washable.iInter {ι : Type} [Fintype ι] {E : ι → Set Pattern} (h : ∀ i, Washable μ (E i)) :
    Washable μ (⋂ i, E i) := by
  classical
  suffices ∀ s : Finset ι, Washable μ (⋂ i ∈ s, E i) from by simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using (full (μ := μ))
  | insert i s _ ih => simpa using (h i).inter ih

end

lemma Washable.bit (M : ArrayLaw r μ) (e : Edge) (b : Bool) : Washable μ (blink e b) := by
  have approx (c : Bool) : Lite μ (blink e c) := fun ε he =>
    (M.recover e c ε he).imp fun _ h => h.2
  refine ⟨(blink_clopen e b).isOpen.measurableSet, approx b, ?_⟩
  cases b
  · simpa using approx true
  · simpa using approx false

def twirl (F g : Finset ℕ) (p : Word) : Word := p.paint (Prod.map (shift F g) id)

lemma word_twirl (F g : Finset ℕ) (p : Word) :
    turn F g ⁻¹' p.eval light = (twirl F g p).eval light :=
  preimage_word ..

lemma err_twirl (M : ArrayLaw r μ) (F g : Finset ℕ) (me : MeasurableSet E) (p : Word) :
    μ.real ((twirl F g p).eval light ∆ (turn F g ⁻¹' E)) = μ.real (p.eval light ∆ E) := by
  rw [← word_twirl, ← Set.preimage_symmDiff]
  exact (turn_preserving F M g).measureReal_preimage
    (((word_clopen p).isOpen.measurableSet.symmDiff me).nullMeasurableSet)

lemma Lite.pre (M : ArrayLaw r μ) (F g : Finset ℕ) (me : MeasurableSet E)
    (h : Lite μ E) : Lite μ (turn F g ⁻¹' E) := by
  intro ε he
  obtain ⟨p, hp⟩ := h ε he
  refine ⟨twirl F g p, ?_⟩
  rwa [err_twirl M F g me]

lemma Washable.pre (M : ArrayLaw r μ) (F g : Finset ℕ)
    (h : Washable μ E) : Washable μ (turn F g ⁻¹' E) :=
  ⟨(turn_preserving F M g).measurable h.meas,
    h.yes.pre M F g h.meas, h.no.pre M F g h.meas.compl⟩

lemma Washable.mirror (M : ArrayLaw r μ) (F g : Finset ℕ)
    (h : Washable μ E) (inv : turn F g ⁻¹' E = E)
    (ε : ℝ) (he : 0 < ε) :
    ∃ p : Word, μ.real ((Expr.inf p (twirl F g p)).eval light ∆ E) < ε := by
  have := M.prob
  obtain ⟨p, hp⟩ := h.yes _ (half_pos he)
  have hh := err_inter (μ := μ) (p.eval light) ((twirl F g p).eval light) E (turn F g ⁻¹' E)
  rw [err_twirl M F g h.meas, inv, Set.inter_self] at hh
  exact ⟨p, hh.trans_lt (by linarith)⟩

end Spin

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
