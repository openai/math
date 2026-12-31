module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Trail
public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap

/-!
# Negligible gap

Preorder and equivalence for trajectories, modulo loss of
zero second coefficient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Filter
open scoped ENNReal

variable {s r d : ℝ}

lemma Trail.absorb (hs : 0 < s) {f a b e} (ta : Trail s a r d) (tb : Trail s b r d)
    (te : Trail s e 0 0) (lo : ∀ᶠ t in atTop, a t ≤ f t + e t) (hi : f ≤ᶠ[atTop] b) :
    Trail s f r d := by
  have t : Trail s (fun t => f t + e t) r d :=
    Trail.squeeze hs ta ((tb.add te).cast (add_zero _) (add_zero _)) lo
      (hi.mono fun _ h => add_le_add h le_rfl)
  exact (t.drop te (Eventually.of_forall fun _ => rfl)).cast (sub_zero _) (sub_zero _)

variable {α : Type*} [Lattice α]

/-- Directed negligible gap. -/
def Thin (s : ℝ) (g : Gap α) (A B : ℝ → α) :=
  Trail s (fun t => g (A t) (B t)) 0 0

/-- Equivalence modulo negligible gap. -/
def Haze (s : ℝ) (g : Gap α) (A B : ℝ → α) :=
  Thin s g A B ∧ Thin s g B A

variable {g : Gap α} {A B C D : ℝ → α}

namespace Thin

lemma zero (h : ∀ t, g (A t) (B t) = 0) : Thin s g A B :=
  Trail.zero.transfer (Eventually.of_forall h)

lemma le (h : A ≤ B) : Thin s g A B := zero (fun t => g.zero (h t))

lemma bound (hs : 0 < s) {f} (h : Trail s f 0 0) (b : ∀ t, g (A t) (B t) ≤ f t) :
    Thin s g A B :=
  Trail.squeeze hs Trail.zero h (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall b)

lemma plus (h : Thin s g A B) (k : Thin s g C D) :
    Trail s (fun t => g (A t) (B t) + g (C t) (D t)) 0 0 :=
  (Trail.add h k).cast (add_zero _) (add_zero _)

lemma trans (hs : 0 < s) (h : Thin s g A B) (k : Thin s g B C) : Thin s g A C :=
  bound hs (h.plus k) fun _ => g.triangle ..

lemma inf (hs : 0 < s) (h : Thin s g A B) (k : Thin s g C D) : Thin s g (A ⊓ C) (B ⊓ D) :=
  bound hs (h.plus k) fun _ => g.inf_cross ..

lemma sup (hs : 0 < s) (h : Thin s g A B) (k : Thin s g C D) : Thin s g (A ⊔ C) (B ⊔ D) :=
  bound hs (h.plus k) fun _ => g.sup_cross ..

lemma shift (h : Thin s g A B) (c) : Thin s g (fun t => A (t+c)) (fun t => B (t+c)) :=
  (Trail.shift h c).cast rfl (by simp)

end Thin

namespace Haze

lemma refl : Haze s g A A := ⟨.le le_rfl,.le le_rfl⟩

lemma inf (hs : 0 < s) (h : Haze s g A B) (k : Haze s g C D) : Haze s g (A ⊓ C) (B ⊓ D) :=
  ⟨h.1.inf hs k.1,h.2.inf hs k.2⟩

lemma sup (hs : 0 < s) (h : Haze s g A B) (k : Haze s g C D) : Haze s g (A ⊔ C) (B ⊔ D) :=
  ⟨h.1.sup hs k.1,h.2.sup hs k.2⟩

lemma shift (h : Haze s g A B) (c) : Haze s g (fun t => A (t+c)) (fun t => B (t+c)) :=
  ⟨h.1.shift c,h.2.shift c⟩

lemma trail (hs : 0 < s) (h : Haze s g A B) {x} (k : Trail s (fun t => g x (A t)) r d) :
    Trail s (fun t => g x (B t)) r d :=
  Trail.absorb hs k ((k.add h.1).cast (add_zero _) (add_zero _)) h.2
    (Eventually.of_forall fun _ => g.triangle ..)
    (Eventually.of_forall fun _ => g.triangle ..)

lemma iSup {α : Type*} [CompleteLattice α] {g : Gap α}
    {ι : Type*} [Finite ι] (hs : 0 < s) {A B : ι → ℝ → α} (h : ∀ i, Haze s g (A i) (B i)) :
    Haze s g (fun t => ⨆ i, A i t) (fun t => ⨆ i, B i t) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ S : Finset ι,
      Haze s g (fun t => ⨆ i ∈ S, A i t) (fun t => ⨆ i ∈ S, B i t) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction with
  | empty => simpa using (refl (s := s) (g := g) (A := fun _ => ⊥))
  | insert i S _ ih =>
    simp only [Finset.iSup_insert]
    exact sup hs (h i) ih

/-- Simple sufficient criterion: exact one way, both losses
have matching trails. -/
lemma of_contact {x} (a : Trail s (fun t => g x (A t)) r d)
    (b : Trail s (fun t => g x (B t)) r d)
    (le : ∀ t, B t ≤ x) (h : ∀ t, g (A t) (B t) = 0) :
    Haze s g A B := by
  refine ⟨.zero h,(a.drop b (Eventually.of_forall fun t => ?_)).cast (sub_self _) (sub_self _)⟩
  rw [g.split' (le t),add_comm]
  congr 1
  exact g.congr_right (g.sup_zero.mpr ⟨g.self _,h t⟩) (g.zero le_sup_left)

end Haze
end OAI.NumberTheory.Langlands.BlochKato.Transverse
