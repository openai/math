module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Slots
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Chain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Theory.Amalgamation

/-!
# Absorption for saturated assignments

This is the back-and-forth argument. We want to map an arbitrary model `A`
(of size at most Λ) into a saturated assignment, given compatible pairs
whose values already lie in that assignment, with bounded addresses.

At any step we can extend the pairs to also cover a whole chunk of `A`:
amalgamate, then use saturation, introducing the new pairs on fresh slots.
The resulting addresses are still bounded. Through cf Λ steps we cover
`A` in its entirety, only needing bounded addresses before each step.
-/

@[expose] public section

noncomputable section

open Set Function Cardinal Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation

namespace Theory

open Scale

variable {T : Theory} {s : Scale} {A M : T.Model}

/-- The second coordinates lie in a bounded part of the assignment. -/
def Within (x : s.Var → T.Tok M) (P : Set (T.Tok A × T.Tok M)) :=
  ∃ b : s.I, ∀ y ∈ P, ∃ v, level v < b ∧ x v = y.2

variable {x : s.Var → T.Tok M} {P : Set (T.Tok A × T.Tok M)}

theorem Within.iUnion {ι : Type} (hι : #ι < s.val.ord.cof)
    {ps : ι → Set (T.Tok A × T.Tok M)} (hs : ∀ i, Within x (ps i)) :
    Within x (⋃ i, ps i) := by
  choose b hb using hs
  obtain ⟨u, hu⟩ := idx_bound hι b
  refine ⟨u, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  obtain ⟨v, hv, e⟩ := hb i y hi
  exact ⟨v, hv.trans (hu i), e⟩

private theorem extend (ls : LS T 𝔠) (ultra : Ultracones T) (sat : Saturated x)
    (cp : Compatible P) (wp : Within x P)
    (a : s.I → T.Tok A) (i : s.I) :
    ∃ Q, Compatible Q ∧ Within x Q ∧ P ⊆ Q ∧ ∀ j < i, ∃ y, (a j, y) ∈ Q := by
  obtain ⟨b₀, hb₀⟩ := wp
  let b := max b₀ i
  obtain ⟨D, f, g, hf, hg, he⟩ := cp.amalgamate ls ultra
  let y := g ∘ x
  let z (j : Iio b) := f (a j)
  obtain ⟨tag, sh⟩ := sat y (hg.shares x) b z
  -- Q: pairs (a', m) such that (f a', m) arises in this sharing
  refine ⟨_, sh.compatible.precomp hf, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := s.gt (max b tag)
    rw [max_lt_iff] at hu
    refine ⟨u, ?_⟩
    rintro p ⟨v, hv⟩
    refine ⟨place tag v, ?_, congrArg Prod.snd hv⟩
    cases v with
    | inl w => exact w.2.trans hu.1
    | inr j => exact max_lt hu.1 (max_lt hu.2 (j.2.trans hu.1))
  · rintro ⟨a', m⟩ hp
    obtain ⟨v, hv, e⟩ := hb₀ _ hp
    change x v = m at e
    subst m
    exact ⟨.inl ⟨v, hv.trans_le (le_max_left ..)⟩, Prod.ext (he _ _ hp).symm rfl⟩
  · intro j hj
    exact ⟨x (b, tag, j), .inr ⟨j, hj.trans_le (le_max_right ..)⟩, rfl⟩

theorem Saturated.absorb (sat : Saturated x) (ls : LS T 𝔠) (ultra : Ultracones T)
    (cp : Compatible P) (wp : Within x P) (hA : #(T.Tok A) ≤ s.val) :
    ∃ f : T.Tok A → T.Tok M, Hom f ∧ (∀ a, f a ∈ range x) ∧
      ∀ a m, (a, m) ∈ P → f a = m := by
  -- Enumerate source tokens
  obtain ⟨e⟩ : #(T.Tok A) ≤ #s.I := hA.trans_eq (mk_idx _).symm
  let a := invFun e
  obtain ⟨d, hd⟩ := idx_cofinal s.val
  let Good (j : s.J) (Q : Set (T.Tok A × T.Tok M)) :=
    Compatible Q ∧ Within x Q ∧ P ⊆ Q ∧ ∀ i < d j, ∃ y, (a i, y) ∈ Q
  -- Build chain
  have : ∃ qs, (∀ j, Good j (qs j)) ∧ Monotone qs := by
    apply chain
    intro j qs hq hmono
    rcases isEmpty_or_nonempty (Iio j) with h | h
    · obtain ⟨Q, hQ⟩ := extend ls ultra sat cp wp a (d j)
      exact ⟨Q, hQ, isEmptyElim⟩
    · have cq := Compatible.iUnion hmono.directed_le (fun i => (hq i).1)
      have wq := Within.iUnion (idx_small j) (fun i => (hq i).2.1)
      obtain ⟨Q, cq', wq', sub, cover⟩ := extend ls ultra sat cq wq a (d j)
      have upper := iUnion_subset_iff.mp sub
      exact ⟨Q, ⟨cq', wq', ((hq h.some).2.2.1).trans (upper _), cover⟩, upper⟩
  obtain ⟨qs, hq, hmono⟩ := this
  -- Read off hom from compatible pairs on the union
  have total (u : T.Tok A) : ∃ m ∈ range x, (u, m) ∈ ⋃ j, qs j := by
    obtain ⟨i, hi⟩ := s.gt (e u)
    obtain ⟨j, hj⟩ := hd i
    obtain ⟨m, hm⟩ := (hq j).2.2.2 _ (hi.trans_le hj)
    rw [show a (e u) = u from leftInverse_invFun e.injective u] at hm
    obtain ⟨_, hb⟩ := (hq j).2.1
    obtain ⟨v, -, hv⟩ := hb _ hm
    exact ⟨m, ⟨v, hv⟩, mem_iUnion_of_mem j hm⟩
  choose f hr hf using total
  obtain ⟨j, -⟩ := hd s.neI.some
  have : Nonempty s.J := ⟨j⟩
  have cf := Compatible.iUnion hmono.directed_le (fun k => (hq k).1)
  exact ⟨f, cf.hom ls hf, hr, fun u _ hp =>
    cf.right_unique ls (hf u) (mem_iUnion_of_mem j ((hq j).2.2.1 hp))⟩

end Theory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation
