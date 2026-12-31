module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Split

/-!
# Alignment just for wide charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
local notation "D" => Twist P S

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
lemma Bed.OK.wider_induction {t : Bed P S B} (ht : t.OK) (M : D → Prop)
    (wide : ∀ d, t.Wide d → M d)
    (step : ∀ d i a b, 0 ≤ a → 0 ≤ b → a ⊓ b = 0 →
      M (d + mark i a) → M (d + mark i b) → M (d + mark i a + mark i b) → M d)
    (d : D) : M d := by
  obtain ⟨v,-,h⟩ := ht.hot_after d
  refine ht.liftWide M step d Set.univ (fun i => t.w d i + v i) ?_
    (fun e he _ hw => wide _ (h e he (by simpa using hw)))
  refine v.support.finite_toSet.subset ?_
  rintro i ⟨-,hi⟩
  exact Finsupp.mem_support_iff.mpr (fun hz => hi (by simp [hz]))

variable {R : Type} [Ring R]

structure Fabric.Alit (F : Fabric R D) (t : Bed P S B) : Prop where
  ok : t.OK
  pos : F.Pos
  covered : F.Covered
  wide {d} : t.Wide d → (F.w d).cx.AtMost 0

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
lemma Fabric.Aligned.alit {F : Fabric R D} {t : Bed P S B} (h : F.Aligned t) : F.Alit t where
  ok := h.ok
  pos := h.pos
  covered := h.covered
  wide hw := by simpa using h.upper ∅ (by simpa using hw)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
