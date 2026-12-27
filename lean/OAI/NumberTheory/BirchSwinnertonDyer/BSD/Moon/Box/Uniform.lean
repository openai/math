module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Induction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ExtractMaps

/-!
# Uniformity on stalks
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory

variable {X : Land} {A : Box X}

/-- For a stratified object, finitely many stalks collectively
reachable (by paths inducing isomorphisms on cohomology). -/
theorem StratLisse.reach (h : A.StratLisse) :
    ∃ s : Set X.Pt, s.Finite ∧ ∀ x : X.Pt, ∃ y ∈ s, ∃ t : Jet x y, (A.fly t).QI := by
  refine Land.induct_cuts (fun {Y} f => ∃ s : Set X.Pt, s.Finite ∧
    ∀ x, ∃ y ∈ s, ∃ t : Jet (f x) y, (A.fly t).QI) ?_ ?_ ?_
  · exact fun _ _ _ => ⟨∅, Set.finite_empty, fun x => isEmptyElim x.top⟩
  · rintro _ _ _ _ _ j i _ _ eq ⟨s, fs, a⟩ ⟨r, fr, b⟩
    refine ⟨_, fs.union fr, fun x => ?_⟩
    by_cases e : x ∈ Set.range j
    · obtain ⟨x, rfl⟩ := e
      obtain ⟨y, hy, w⟩ := a x
      exact ⟨y, .inl hy, w⟩
    · obtain ⟨x, rfl⟩ : x ∈ Set.range i := by rw [eq]; exact e
      obtain ⟨y, hy, w⟩ := b x
      exact ⟨y, .inr hy, w⟩
  · intro Y f _ i _
    obtain ⟨U, j, op, _, a⟩ := h f i
    obtain ⟨s, fs, reach⟩ := finite_reach U
    refine ⟨U, j, op, inferInstance, _, fs.image (j ≫ f), fun x => ?_⟩
    obtain ⟨y, hy, ⟨t⟩⟩ := reach x
    exact ⟨_, ⟨y, hy, rfl⟩, t.map (j ≫ f), by rw [fly_map]; exact a t⟩

theorem StratLisse.bddAbove (h : A.StratLisse)
    (b : ∀ x, (A.stalk x).H.BddAbove) :
    ∃ i, ∀ x, (A.stalk x).H.LE i := by
  choose i hi using b
  obtain ⟨s, fs, reach⟩ := h.reach
  obtain ⟨k, hk⟩ := (fs.image i).bddAbove
  refine ⟨k, fun x => ?_⟩
  obtain ⟨y, hy, t, ht⟩ := reach x
  exact ((hi y).mono (hk ⟨y, hy, rfl⟩)).of_injective _ ht.1

theorem Adic.bddAbove' {p : Nat.Primes} (h : Adic p A) :
    ∃ i, ∀ x, (A.stalk x).H.LE i :=
  h.strat.bddAbove fun x => (h.cofin x).bounded.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
