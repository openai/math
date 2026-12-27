module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Desk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error

/-!
# Attempt calculus

Each task has a short input, a long input with shortening τ, and a goal g
on the long input. Long input and output each have a subobject (at sensors).
An attempt is an arrow f on the short input to use instead of g.
Errors are

* containment: defect landing in the output subobject
* reproduction: error on the input subobject, compared with g.

We track existence of attempts with given work and a bound on both errors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

open Preadditive

namespace Desk
variable {C : Type*} [Category* C] [Preadditive C] [Price C] {K : Kit C}
variable (D : Desk K) {X X' Z Z' Y Y' : C}

/-- Can attain a goal within work and error bounds. -/
def Can (τ : X ⟶ Z) (S : K.Subobjects X) (g : X ⟶ Y) (T : K.Subobjects Y) (w ε : ℝ) : Prop :=
  ∃ f : Z ⟶ Y, D.Ticket f w ∧
    K.Error D.N f ⊤ T ε ∧ K.Error D.N (τ ≫ f - g) S ⊥ ε

namespace Can
variable {D}
  {τ : X ⟶ Z} {τ' : X' ⟶ Z'} {S : K.Subobjects X} {S' : K.Subobjects X'}
  {T : K.Subobjects Y} {T' : K.Subobjects Y'}
  {g g' : X ⟶ Y} {w w' ε ε' : ℝ}

theorem mono (h : D.Can τ S g T w ε) (hw : w ≤ w') (he : ε ≤ ε') :
    D.Can τ S g T w' ε' :=
  let ⟨f, hf, hc, hr⟩ := h
  ⟨f, hf.mono hw, hc.mono he, hr.mono he⟩

theorem congr_goal (h : D.Can τ S g T w ε) (e : g = g') :
    D.Can τ S g' T w ε := e ▸ h

theorem broad (h : D.Can τ S g T w ε) : D.broad.Can τ S g T w ε :=
  let ⟨f, hf, hc, hr⟩ := h
  ⟨f, hf.broad, hc, hr⟩

theorem unswap (h : D.swap.Can τ S g T w ε) : D.Can τ S g T w ε :=
  let ⟨f, hf, hc, hr⟩ := h
  ⟨f, hf.unswap, hc, hr⟩

theorem add (h : D.Can τ S g T w ε) (h' : D.Can τ S g' T w' ε') :
    D.Can τ S (g + g') T (max w w' + 1) (ε + ε') := by
  obtain ⟨f, hf, hc, hr⟩ := h
  obtain ⟨f', hf', hc', hr'⟩ := h'
  refine ⟨_, hf.add hf', hc.add hc', ?_⟩
  rw [comp_add, add_sub_add_comm]
  exact hr.add hr'

theorem nsmul (h : D.Can τ S g T w ε) {b : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (hn : (n : ℝ) ≤ exp (b * D.v)) :
    D.Can τ S (n • g) T (w + b) ε := by
  obtain ⟨f, hf, hc, hr⟩ := h
  refine ⟨_, hf.nsmul hb hn, hc.nsmul n, ?_⟩
  rw [comp_nsmul, ← smul_sub]
  exact hr.nsmul n

theorem sum {ι : Type*} [Fintype ι] {G : ι → (X ⟶ Y)} (hw : 0 ≤ w)
    (h : ∀ i, D.Can τ S (G i) T w ε)
    (hn : Fintype.card ι ≤ exp D.v) :
    D.broad.Can τ S (∑ i, G i) T (w + 1) (Fintype.card ι * ε) := by
  choose f hf hc hr using h
  refine ⟨_, Ticket.sum hw hf hn, ?_, ?_⟩
  · simpa only [Finset.card_univ] using! Obs.Error.sum hc Finset.univ
  · rw [comp_sum, ← Finset.sum_sub_distrib]
    simpa only [Finset.card_univ] using! Obs.Error.sum hr Finset.univ

theorem post (h : D.Can τ S g T w ε) {b : Y ⟶ Y'} (wb : D.Ticket b w')
    (hb : K.Sends b T T') :
    D.Can τ S (g ≫ b) T' (w + w') ε := by
  obtain ⟨f, hf, hc, hr⟩ := h
  refine ⟨_, hf.comp wb, hc.post hb, ?_⟩
  rw [← Category.assoc, ← sub_comp]
  exact hr.post_bot b

theorem pre_error (h : D.Can τ S g T w ε)
    {a : Z' ⟶ Z} {b : X' ⟶ X}
    (wa : D.Ticket a w') (square : τ' ≫ a = b ≫ τ)
    (hb : K.Error D.N b S' S ε') :
    D.Can τ' S' (b ≫ g) T (w' + w) (ε' + ε) := by
  obtain ⟨f, hf, hc, hr⟩ := h
  refine ⟨_, wa.comp hf, (hc.pre_top a).mono (le_add_of_nonneg_left hb.nonneg), ?_⟩
  rw [← Category.assoc, square, Category.assoc, ← comp_sub]
  exact hb.comp hr

theorem pre (h : D.Can τ S g T w ε)
    {a : Z' ⟶ Z} {b : X' ⟶ X}
    (wa : D.Ticket a w') (square : τ' ≫ a = b ≫ τ)
    (hb : K.Sends b S' S) :
    D.Can τ' S' (b ≫ g) T (w' + w) ε := by
  simpa only [zero_add] using h.pre_error wa square hb.error

/-- It suffices to solve a task with a still longer input when the
section-image map is onto. -/
theorem of_longer {b : X' ⟶ X}
    (h : D.Can (b ≫ τ) S' (b ≫ g) T w ε)
    (hb : ∀ s, (S' s).push ((K.see s).map b) = S s) :
    D.Can τ S g T w ε := by
  obtain ⟨f, hf, hc, hr⟩ := h
  rw [Category.assoc, ← comp_sub] at hr
  exact ⟨f, hf, hc, hr.of_pre hb⟩

theorem omission (he : 0 ≤ ε) (h : ∀ s, esize (S s) ≤ ENNReal.ofReal (K.unit s * ε)) :
    D.Can τ S g T 1 ε :=
  ⟨0, Ticket.zero, .zero he, .by_size he h⟩

theorem direct {f : Z ⟶ Y} (hf : D.Ticket f w) (hc : K.Error D.N f ⊤ T ε) :
    D.Can τ S (τ ≫ f) T w ε :=
  ⟨f, hf, hc, by rw [sub_self]; exact .zero hc.nonneg⟩

end Can

/-- Approximate section landing, exact reading on the prefix. -/
def Extends (σ : X ⟶ Z) (S : K.Subobjects X) (w ε : ℝ) : Prop :=
  ∃ E : Z ⟶ X, D.Ticket E w ∧ E ≫ σ = 𝟙 _ ∧ K.Error D.N E ⊤ S ε

variable {D} {τ : X ⟶ Z} {S : K.Subobjects X} {w w' ε ε' : ℝ}

theorem Extends.mono (h : D.Extends τ S w ε) (hw : w ≤ w') (he : ε ≤ ε') :
    D.Extends τ S w' ε' :=
  let ⟨E, hE, heq, herr⟩ := h
  ⟨E, hE.mono hw, heq, herr.mono he⟩

/-- Use a prefix impulse (extending through the whole desired prefix)
to correct the flag. -/
theorem Can.correct {m : ℕ} {σ : Z ⟶ Y}
    (h : D.Can τ S (m • 𝟙 X) S w ε)
    (ext : D.Extends (τ ≫ σ) S w' ε')
    (hτ : D.Ticket τ 1) (hσ : D.Ticket σ 1)
    (hm : (m : ℝ) ≤ exp (w * D.v)) :
    ∃ G : Z ⟶ X, D.Ticket (τ ≫ G) (w + w' + 6) ∧
      (τ ≫ G) ≫ τ ≫ σ = m • (τ ≫ σ) ∧
      K.Error D.N (τ ≫ G) ⊤ S (ε + ε') ∧ K.Error D.N (τ ≫ G - m • 𝟙 X) S ⊥ ε := by
  obtain ⟨f, hf, hc, hr⟩ := h
  obtain ⟨E, hE, heq, he⟩ := ext
  have hw := hf.one_le
  have hw' := hE.one_le
  refine ⟨f + (m • σ - f ≫ τ ≫ σ) ≫ E, ?_, ?_, ?_, ?_⟩
  · refine (hτ.comp (hf.add (((hσ.nsmul (zero_le_one.trans hw) hm).sub
      (hf.comp (hτ.comp hσ))).comp hE))).mono ?_
    rw [max_eq_right (show 1 + w ≤ w + (1 + 1) by linarith), max_eq_right]
    · linarith
    · linarith
  · rw [Category.assoc, add_comp, Category.assoc, heq, Category.comp_id,
      add_sub_cancel, comp_nsmul]
  · exact (hc.add (he.pre_top _)).pre_top _
  · convert hr.post_bot (𝟙 X - τ ≫ σ ≫ E) using 1
    simp only [comp_add, sub_comp, comp_sub, nsmul_comp, comp_nsmul,
      Category.assoc, Category.id_comp, Category.comp_id]
    abel

end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
