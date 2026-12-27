module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Quilt.Terms

/-!
# Delay bounds for both kinds of target insertion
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

variable [FDel C]

/-- Speed hypotheses on the terms, and fast coordinates. -/
structure Breeze (Q : Quilt M d) (r B : ℝ) : Prop where
  quick a : (Q.frame a).Quick
  in_fast i a : Del 0 ((Q.p i).ι a)
  out_fast i a : Del 0 ((Q.p i).π a)
  copy a : Del 0 (Q.e.app a)
  target : ∀ (x y : Mix J J), x.tgt ≠ ∅ → ∀ f : x ⟶ y, Del (-r) (M.map f)
  leap : ∀ (x y : Mix J J), x.tgt = ∅ → y.tgt ≠ ∅ → ∀ f : x ⟶ y, Del B (M.map f)

namespace Breeze

variable {Q : Quilt M d} {r B : ℝ} (h : Q.Breeze r B)
  {i j : ℤ} {v : ℝ} {f : Q.X i ⟶ Q.X j}

/-- Fast sum on rows. -/
def pack (i) : FastSum (fun a => (Q.R a).X i) where
  obj := Q.X i
  ι := (Q.p i).ι
  π := (Q.p i).π
  ι_π_self := (Q.p i).ι_π
  ι_π_ne := (Q.p i).ι_π_ne
  total := (Q.p i).total (by simp)
  ι_del := h.in_fast i
  π_del := h.out_fast i

include h

lemma diag (g : ∀ a, (Q.R a).X i ⟶ (Q.R a).X j) (hg : ∀ a, Del v (g a)) :
    Del v ((Q.p i).diag (Q.p j) g) :=
  (h.pack i).del_from fun a => by
    change Del _ ((Q.p i).ι a ≫ _)
    rw [Parts.ι_diag]
    exact (hg a).comp_zero (h.in_fast _ _)

lemma entries (g : ∀ a b s t, (rc a d).deg s = i → (rc b d).deg t = j →
    Del v (Q.ι i a s ≫ f ≫ Q.π j b t)) : Del v f := by
  refine (h.pack i).del_from fun a => (h.pack j).del_to fun b => ?_
  change Del v (((Q.p i).ι a ≫ f) ≫ (Q.p j).π b)
  rw [(h.quick a).entry_iff (h.quick b)]
  intro s t
  by_cases hs : (rc a d).deg s = i
  · by_cases ht : (rc b d).deg t = j
    · rw [assoc, assoc, ← assoc]
      exact g a b s t hs ht
    · rw [Cell.Frame.π_zero _ ht, comp_zero, comp_zero]
      exact Del.zero
  · rw [Cell.Frame.ι_zero _ hs, zero_comp]
    exact Del.zero

omit h in
lemma edge {x y} (w : ∀ g : x ⟶ y, Del v (M.map g)) :
    Del v ((mc J d).edge M x y) := by
  unfold Cell.edge
  split
  · exact (w _).zsmul _
  · exact Del.zero

variable [HasFiniteBiproducts C]

lemma del_leap {x y} (hx : (mc J d).deg x = i) (hy : y.tgt ≠ ∅) :
    Del B (Q.leap i x y) := by
  by_cases g : x ∈ Set.range (Mix.target J J)
  · obtain ⟨a,rfl⟩ := g
    rw [leap_target _ (show (sc J d).deg a = i from hx)]
    exact (h.copy a).zero_comp (edge (h.leap _ _ rfl hy))
  · rw [leap_zero _ _ g]
    exact Del.zero

lemma del_d1 (i) : Del (-r) (Q.d1 i (i+1)) := by
  refine h.entries fun a b s t hs ht => ?_
  rw [d1_entry _ hs ht]
  split
  · exact Del.zero
  · exact edge (h.target _ _ a.2.2.ne_empty)

lemma del_d2 (i) : Del B (Q.d2 i (i+1)) :=
  h.entries fun a b s t hs ht => by
    rw [d2_entry _ hs ht]
    exact h.del_leap hs b.2.2.ne_empty

end Breeze

end Quilt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
