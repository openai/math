import OAI.CategoryTheory.BigradedDG.Morita.BiproductTriangles
import OAI.Geometry.Skein.WritheShift

/-!
The center of a crossing cube is built by extensions from its resolutions. Isolating an extreme
vertex gives a triangle whose remaining term comes from the other vertices.
-/

namespace OAI.Geometry.Skein.ResolutionCube

noncomputable section

open ExoticSphere.AnnularWords Function

variable {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {ι : Type*}

def Cube [DecidableEq ι] (D : (ι → Fin 3) → GradedFamily S) :=
  ∀ p i, CrossingTriangle (D (update p i 0)) (D (update p i 1)) (D (update p i 2))

variable {E : Set S}

def ExtensionClosed (E : Set S) :=
  ∀ {x y z}, S.FormsTriangle x y z → E x → E z → E y

/-- A relation sweeping both ways. -/
structure RelatesSets {α : Type*} (R : α → α → Prop) (A B : Set α) : Prop where
  forward {a} : A a → ∃ b, B b ∧ R a b
  backward {b} : B b → ∃ a, A a ∧ R a b

def IsTransitive {α : Sort*} (R : α → α → Prop) := ∀ ⦃a b c⦄, R a b → R b c → R a c

lemma RelatesSets.transitive {α : Type*} {R : α → α → Prop} (t : IsTransitive R) :
    IsTransitive (RelatesSets R) := by
  intro a b c s u
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨_, y, p⟩ := s.forward hx
    obtain ⟨_, z, q⟩ := u.forward y
    exact ⟨_, z, t p q⟩
  · intro z hz
    obtain ⟨_, y, q⟩ := u.backward hz
    obtain ⟨_, x, p⟩ := s.backward y
    exact ⟨_, x, t p q⟩

def ConeIn (E : Set S) (x y : S) := ∃ z, E z ∧ S.FormsTriangle x y z

def FiberIn (E : Set S) (y z : S) := ∃ x, E x ∧ S.FormsTriangle x y z

lemma ConeIn.transitive (d : S.IsComplete) (e : ExtensionClosed E) :
    IsTransitive (RelatesSets (ConeIn E)) := by
  apply RelatesSets.transitive
  rintro x y z ⟨_, a, p⟩ ⟨_, b, q⟩
  obtain ⟨_, t, u⟩ := p.octahedron d q
  exact ⟨_, e u a b, t⟩

lemma FiberIn.transitive (d : S.IsComplete) (e : ExtensionClosed E) :
    IsTransitive (RelatesSets (FiberIn E)) := by
  apply RelatesSets.transitive
  rintro x y z ⟨_, a, p⟩ ⟨_, b, q⟩
  obtain ⟨_, t, u⟩ := p.fuse' d q
  exact ⟨_, e u a b, t⟩

variable [Fintype ι] [DecidableEq ι]

def shiftedFiber (D : (ι → Fin 3) → GradedFamily S) (k : ℤ) (p : ι → Fin 3) :=
  D p (k + ∑ i, crossingSign (p i))

variable {D : (ι → Fin 3) → GradedFamily S} {k : ℤ}

namespace Cube

lemma triangle_shiftedFiber (c : Cube D) (k : ℤ) (p : ι → Fin 3) (i) :
    FormsTriangles (shiftedFiber D k (update p i 0)) (shiftedFiber D k (update p i 1))
      (shiftedFiber D k (update p i 2)) := by
  let h := k + ∑ j ∈ Finset.univ.erase i, crossingSign (p j)
  have eq (a) : shiftedFiber D k (update p i a) = D (update p i a) (h + crossingSign a) := by
    have e : (∑ j ∈ Finset.univ.erase i, crossingSign (update p i a j)) =
        ∑ j ∈ Finset.univ.erase i, crossingSign (p j) :=
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
    rw [shiftedFiber, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), e,
      update_self, ← add_assoc]
  rw [eq, eq, eq, show h + crossingSign 1 = h from add_zero _]
  exact c p i h

lemma of_resolved (c : Cube D) (e : ExtensionClosed E) (p : ι → Fin 3)
    (h : ∀ q : ι → Fin 3, (∀ i, q i ≠ 1) → (∀ i, p i ≠ 1 → q i = p i) → shiftedFiber D k q ⊆ E) :
    shiftedFiber D k p ⊆ E := by
  let F (p : ι → Fin 3) := Finset.univ.filter fun i => p i = 1
  induction hn : (F p).card using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases t : ∀ i, p i ≠ 1
    · exact h _ t (fun _ _ => rfl)

    push Not at t
    obtain ⟨i, t⟩ := t
    have step (a) (ha : a ≠ 1) : shiftedFiber D k (update p i a) ⊆ E := by
      have sub : F (update p i a) ⊂ F p := by
        constructor
        · intro j hj
          by_cases r : j = i
          · subst j; simp [F, ha] at hj
          · simpa [F, r] using hj
        · intro s
          have := s (show i ∈ F p by simp [F, t])
          simp [F, ha] at this
      refine ih _ ((Finset.card_lt_card sub).trans_eq hn) _ ?_ rfl
      intro q w P
      apply h _ w
      intro j hj
      have : update p i a j = p j := update_of_ne (fun (h : j = i) => hj (h ▸ t)) _ _
      rw [← this]
      apply P
      rwa [this]
    have T := c.triangle_shiftedFiber k p i
    rw [show update p i 1 = p by rw [← t, update_eq_self]] at T
    intro x hx
    obtain ⟨_, _, l, r, t⟩ := T.middle hx
    exact e t (step 0 (by decide) l) (step 2 (by decide) r)

lemma center_subset (c : Cube D) (e : ExtensionClosed E)
    (h : ∀ p : ι → Fin 3, (∀ i, p i ≠ 1) → shiftedFiber D k p ⊆ E) : D 1 k ⊆ E := by
  simpa [shiftedFiber, crossingSign] using c.of_resolved e (k := k) 1 (fun q g _ => h q g)

variable [Nonempty ι]

private lemma of_coordinatewise (a b : Fin 3) (R : (ι → Fin 3) → (ι → Fin 3) → Prop)
    (t : IsTransitive R)
    (step : ∀ p i, R (update p i a) (update p i b)) :
    R (fun _ => a) (fun _ => b) := by
  let g (s : Finset ι) i := if i ∈ s then b else a
  have go (s : Finset ι) : s.Nonempty → R (g ∅) (g s) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      have e1 : update (g s) i a = g s := by
        nth_rw 1 [show a = g s i by simp [g, hi]]
        exact update_eq_self ..
      have e2 : update (g s) i b = g (insert i s) := by
        ext j
        by_cases w : j = i
        · subst j; simp [g]
        · simp [g, w]
      intro _
      have u := step (g s) i
      rw [e1, e2] at u
      rcases s.eq_empty_or_nonempty with rfl|f
      · exact u
      exact t (ih f) u
  simpa [g] using go .univ Finset.univ_nonempty

lemma coneIn (c : Cube D) (d : S.IsComplete) (e : ExtensionClosed E)
    (h : ∀ p : ι → Fin 3, (∀ i, p i ≠ 1) → (∃ i, p i = 2) → shiftedFiber D k p ⊆ E) :
    RelatesSets (ConeIn E) (D 0 (k + Fintype.card ι)) (D 1 k) := by
  suffices RelatesSets (ConeIn E) (shiftedFiber D k 0) (shiftedFiber D k 1) by
    simpa [shiftedFiber, crossingSign] using this
  refine of_coordinatewise 0 1 (fun x y => RelatesSets (ConeIn E) (shiftedFiber D k x)
      (shiftedFiber D k y))
    (fun _ _ _ a b => ConeIn.transitive d e a b) ?_
  intro p i
  have f : shiftedFiber D k (update p i 2) ⊆ E := by
    apply c.of_resolved e
    intro q g v
    refine h q g ⟨i, ?_⟩
    rw [v i (by rw [update_self]; decide), update_self]
  have t := c.triangle_shiftedFiber k p i
  constructor
  · intro _ ha
    obtain ⟨_, _, b, y, T⟩ := t.left ha
    exact ⟨_, b, _, f y, T⟩
  · intro _ hb
    obtain ⟨_, _, a, y, T⟩ := t.middle hb
    exact ⟨_, a, _, f y, T⟩

lemma fiberIn (c : Cube D) (d : S.IsComplete) (e : ExtensionClosed E)
    (h : ∀ p : ι → Fin 3, (∀ i, p i ≠ 1) → (∃ i, p i = 0) → shiftedFiber D k p ⊆ E) :
    RelatesSets (FiberIn E) (D 1 k) (D 2 (k - Fintype.card ι)) := by
  suffices RelatesSets (FiberIn E) (shiftedFiber D k 1) (shiftedFiber D k 2) by
    simpa [shiftedFiber, crossingSign, sub_eq_add_neg] using this
  refine of_coordinatewise 1 2 (fun x y => RelatesSets (FiberIn E) (shiftedFiber D k x)
      (shiftedFiber D k y))
    (fun _ _ _ a b => FiberIn.transitive d e a b) ?_
  intro p i
  have f : shiftedFiber D k (update p i 0) ⊆ E := by
    apply c.of_resolved e
    intro q g v
    refine h q g ⟨i, ?_⟩
    rw [v i (by rw [update_self]; decide), update_self]
  have t := c.triangle_shiftedFiber k p i
  constructor
  · intro _ hb
    obtain ⟨_, _, a, y, T⟩ := t.middle hb
    exact ⟨_, y, _, f a, T⟩
  · intro _ hy
    obtain ⟨_, _, a, b, T⟩ := t.right hy
    exact ⟨_, b, _, f a, T⟩

end Cube

end

end OAI.Geometry.Skein.ResolutionCube
