module
public import OAI.NumberTheory.HeckeWeil.T.Generator

/-!
# Tagged sum of generators; local operations

Underlying view of a tagged sum; direct sum and concatenation.
Also define `Gen.Step` (a certificate by local operations), used later
as a sufficient condition for `Gen.Gets` (price comparison; see Compare).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K R I : Type} [Finite I]

namespace Gen

variable {D : I → Type}

/-- We always tag a direct sum at zero and all occupied sites, and additionally at s. -/
def tags (s : Finset Plane) (g : ∀ i, Gen K (D i)) : Set Plane :=
  insert 0 (s ∪ ⋃ i, (g i).supp)

/-- View on tagged sum of columns (dependent sum), with tag sites `tags s g`. -/
def sumView (s : Finset Plane) (g : ∀ i, Gen K (D i)) :
    View Plane (Σ i, (g i).X) where
  rel a x y := a ∈ tags s g → ∃ e : y.1 = x.1, (g x.1).view.rel a x.2 (e ▸ y.2)
  equivalence a := {
    refl := fun x _ => ⟨rfl, (g _).view.refl ..⟩
    symm := by
      rintro ⟨i, x⟩ ⟨j, y⟩ h ha
      obtain ⟨e, h⟩ := h ha
      change j = i at e
      subst j
      exact ⟨rfl, (g i).view.symm h⟩
    trans := by
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ h f ha
      obtain ⟨e, h⟩ := h ha; obtain ⟨d, f⟩ := f ha
      change j = i at e; change k = j at d
      subst k j
      exact ⟨rfl, (g i).view.trans h f⟩ }
  fin := by
    refine ((s.finite_toSet.union (Set.finite_iUnion fun i => (g i).view.fin)).insert 0).subset ?_
    rintro a ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1

lemma rel_sumView (s : Finset Plane) (g : ∀ i, Gen K (D i)) (a : Plane)
    (i : I) (x y : (g i).X) :
    (sumView s g).rel a ⟨i, x⟩ ⟨i, y⟩ ↔ (g i).view.rel a x y := by
  refine ⟨fun h => ?_, fun h _ => ⟨rfl, h⟩⟩
  by_contra h'
  exact h' (h (.inr (.inr (Set.mem_iUnion.mpr ⟨i, x, y, h'⟩)))).choose_spec

theorem sumView_sep (s : Finset Plane) (g : ∀ i, Gen K (D i)) :
    (sumView s g).Separates := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have e : j = i := (h 0 (.inl rfl)).choose
  subst j
  have := (g i).sep fun a => (rel_sumView ..).mp (h a)
  rw [this]

/-- Extend by zero outside one summand. -/
private def lift (g : ∀ i, Gen K (D i)) (i) (f : (g i).X → ℝ) (x : Σ j, (g j).X) : ℝ :=
  if h : x.1 = i then f (h ▸ x.2) else 0

private lemma lift_site (s : Finset Plane) (g : ∀ i, Gen K (D i)) (i)
    (a) (ha : a ∈ tags s g) {f : (g i).X → ℝ} (hf : (g i).view.Has a f) :
    (sumView s g).Score (lift g i f) := by
  apply View.Score.site a
  rintro ⟨j, x⟩ ⟨k, y⟩ h
  have e : k = j := (h ha).choose
  subst k
  simp only [lift]
  split
  · subst j
    exact hf (h ha).choose_spec
  · rfl

private lemma lift_score (s : Finset Plane) (g : ∀ i, Gen K (D i)) (i)
    {f} (hf : (g i).view.Score f) : (sumView s g).Score (lift g i f) := by
  induction hf with
  | const => exact lift_site s g i 0 (.inl rfl) (fun _ _ _ => rfl)
  | site a hf =>
      by_cases ha : a ∈ tags s g
      · exact lift_site s g i a ha hf
      refine lift_site s g i 0 (.inl rfl) (fun x y _ => hf ?_)
      by_contra h
      exact ha (.inr (.inr (Set.mem_iUnion.mpr ⟨i, x, y, h⟩)))
  | @add u v _ _ iu iv =>
      have e : lift g i (fun x => u x + v x) =
          fun x => lift g i u x + lift g i v x := by
        funext x
        simp only [lift]
        split <;> simp
      rw [e]
      exact .add iu iv

theorem sumView_score (s : Finset Plane) (g : ∀ i, Gen K (D i)) :
    (sumView s g).Score (fun x => (g x.1).s x.2) := by
  have h (u : Finset I) :
      (sumView s g).Score (fun x => ∑ i ∈ u, lift g i (g i).s x) := by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .const _
    | insert i u hi ih =>
        simp only [Finset.sum_insert hi]
        exact .add (lift_score s g i (g i).hs) ih
  let := Fintype.ofFinite I
  simpa [lift] using h Finset.univ

variable [Field K]

/-- Tagged sum (with disjoint row blocks). -/
def sum (s : Finset Plane) (g : ∀ i, Gen K (D i)) : Gen K (Σ i, D i) where
  X := Σ i, (g i).X
  view := sumView s g
  sep := sumView_sep s g
  s x := (g x.1).s x.2
  hs := sumView_score s g
  T := Matrix.blockDiagonal' (fun i => (g i).T)

/-- Concatenate, all on the same rows. -/
def concat (s : Finset Plane) (g : I → Gen K R) : Gen K R where
  X := Σ i, (g i).X
  view := sumView s g
  sep := sumView_sep s g
  s x := (g x.1).s x.2
  hs := sumView_score s g
  T := Matrix.of (fun r x => (g x.1).T r x.2)

/-- A step of the cheap comparison: output g obtained from h by sum of local maps.
Scores on expanded columns can depend on the step. k bounds number of summands,
c bounds the cost of each. -/
def Step (C : Tariff K) (k : ℕ) (c : ℝ) (g h : Gen K R) : Prop :=
  ∃ (s : g.view.Space → ℝ) (t : h.view.Space → ℝ),
    g.Extends s ∧ h.Extends t ∧
    ∃ A : Fin k → Matrix g.view.Space h.view.Space K,
      (∀ i, IsLocal h.view.layout g.view.layout (A i) ∧ C.toll t s (A i) ≤ ↑c) ∧
      ∀ r, g.dense r = mv (∑ i, A i) (h.dense r)

end Gen
end OAI.NumberTheory.HeckeWeil.T
