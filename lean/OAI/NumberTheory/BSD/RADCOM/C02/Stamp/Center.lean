module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Card
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic

/-!
# Matrix estimates at the center
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.HeckeWeil.T.Gen

variable {K R : Type} {g : Gen K R}

lemma Centered.view_eq (p : g.Centered) : g.view = View.atom 0 g.X := by
  have h (x y : g.X) {t : Plane} (ht : t ≠ 0) : g.view.rel t x y := by
    by_contra hn
    have := p (show t ∈ g.supp from ⟨x,y,hn⟩)
    simp [ht] at this
  apply View.ext
  intro t x y
  change _ ↔ (t = 0 → x = y)
  by_cases ht : t = 0
  · subst t
    refine ⟨fun h0 _ => g.sep fun u => ?_, fun he => ?_⟩
    · by_cases hu : u = 0
      · subst u; exact h0
      · exact h _ _ hu
    · rw [he rfl]
  · exact iff_of_true (h _ _ ht) (fun he => (ht he).elim)

variable [Field K] [Finite R] {C : Tariff K} {b : ℝ}

lemma wire_apply [DecidableEq R] (p : Plane) (r s : R) :
    (wire K R p).T r s = if r = s then 1 else 0 := by
  by_cases h : r = s <;> simp [wire, h]

/-- From the wire to g. Matrix entries of g are bounded. -/
lemma Pushes.cost_of_wire (p : Pushes C (wire K R 0) g b) (r : R) (x : g.X) :
    C.scalar (g.T r x) ≤ ↑(b - g.s x : ℝ) := by
  obtain ⟨M,hM⟩ := p.exists_matrix
  have act := hM.acts r x
  change (∑ᶠ s : R, M x s * (wire K R 0).T r s) = _ at act
  let := Fintype.ofFinite R
  simp [wire_apply, finsum_eq_sum_of_fintype] at act
  rw [← act]
  simpa only [wire, add_zero] using hM.cost x r

/-- From g to the wire. Extraction with bounded entries. -/
lemma Pushes.extract [DecidableEq R] (p : Pushes C g (wire K R 0) b) :
    ∃ M : Matrix R g.X K,
      (∀ r x, C.scalar (M r x) ≤ ↑(b + g.s x : ℝ)) ∧
      (∀ r s, ∑ᶠ x, M r x * g.T s x = if s = r then 1 else 0) := by
  obtain ⟨M,hM⟩ := p.exists_matrix
  refine ⟨M, fun r x => ?_, fun r s => (hM.acts s r).trans (wire_apply ..)⟩
  simpa only [wire, sub_zero] using hM.cost r x

end OAI.NumberTheory.HeckeWeil.T.Gen
