module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Quilt.Terms

/-!
# Strictly increasing row cardinality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open CategoryTheory Category Limits Preadditive HomologicalComplex
open SharedCat Mix

variable {I : Type} [LinearOrder I] {J : Finset I}
variable {C : Type*} [Category* C] [Preadditive C]
variable {M : Mix J J ⥤ C} {d : ℤ}

namespace Quilt

variable (Q : Quilt M d) {i j k : ℤ} {m n : ℕ}

/-- Block restriction by row cardinality. -/
def Climbs (n : ℕ) (f : Q.X i ⟶ Q.X j) : Prop :=
  ∀ a b : Faces J, b.1.card < a.1.card + n →
    (Q.p i).ι a ≫ f ≫ (Q.p j).π b = 0

lemma climbs_diag (f : ∀ a, (Q.R a).X i ⟶ (Q.R a).X j) :
    Q.Climbs 0 ((Q.p i).diag (Q.p j) f) := by
  intro a b h
  have hn : a ≠ b := by rintro rfl; omega
  rw [Parts.ι_diag_assoc, Parts.ι_π_ne _ hn, comp_zero]

variable {Q} {f : Q.X i ⟶ Q.X j} {g : Q.X j ⟶ Q.X k}

lemma Climbs.weaken (hf : Q.Climbs n f) (h : m ≤ n) : Q.Climbs m f :=
  fun a b e => hf a b (by omega)

lemma Climbs.add {f' : Q.X i ⟶ Q.X j} (hf : Q.Climbs n f) (hf' : Q.Climbs n f') :
    Q.Climbs n (f + f') := by
  intro a b h
  rw [add_comp, comp_add, hf a b h, hf' a b h, add_zero]

lemma Climbs.comp (hf : Q.Climbs m f) (hg : Q.Climbs n g) :
    Q.Climbs (m+n) (f ≫ g) := by
  intro a c h
  rw [assoc, ← assoc, ← id_comp (g ≫ _), ← (Q.p j).total_support, sum_comp, comp_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [assoc ((Q.p j).π b)]
  by_cases k : b.1.card < a.1.card + m
  · rw [← assoc, assoc _ f ((Q.p j).π b), hf a b k, zero_comp]
  · rw [hg b c (by omega), comp_zero, comp_zero]

lemma Climbs.nil {f : Q.X i ⟶ Q.X i} (hf : Q.Climbs 1 f) :
    End.of f ^ J.card = 0 := by
  have hp (n) : Q.Climbs n (End.of f ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      change Q.Climbs 0 (𝟙 (Q.X i))
      intro a b h
      rw [id_comp, Parts.ι_π_ne _ (show a ≠ b by rintro rfl; omega)]
    | succ n ih =>
      rw [pow_succ']
      exact ih.comp hf
  refine (Q.p i).ι_ext fun a => (Q.p i).π_ext fun b => ?_
  change (_ ≫ _) ≫ _ = (_ ≫ 0) ≫ (Q.p i).π b
  have ha := Finset.card_pos.mpr a.2.2
  have hb := Finset.card_le_card b.2.1
  rw [assoc, hp _ a b (by omega), comp_zero, zero_comp]

lemma climbs_entries (h : ∀ (a b : Faces J), b.1.card < a.1.card + n →
    ∀ s t, (rc a d).deg s = i → (rc b d).deg t = j →
      Q.ι i a s ≫ f ≫ Q.π j b t = 0) :
    Q.Climbs n f := by
  intro a b hab
  refine (Q.frame a).ι_ext fun s hs => (Q.frame b).π_ext fun t ht => ?_
  rw [comp_zero, zero_comp, assoc, assoc, assoc, ← assoc]
  exact h a b hab s t hs ht

variable [HasFiniteBiproducts C]

lemma climbs_d1 (Q : Quilt M d) (i) : Q.Climbs 1 (Q.d1 i (i+1)) := by
  refine climbs_entries fun a b hab s t hs ht => ?_
  rw [d1_entry _ hs ht]
  split
  · rfl
  next hn =>
    have h : ¬row J a s ≤ row J b t := by
      intro w
      have he : a.1 ⊆ b.1 := w.2
      exact hn (Subtype.ext (Finset.eq_of_subset_of_card_le he (by omega)))
    exact _root_.dite_eq_right h

end Quilt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
