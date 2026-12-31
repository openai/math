module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Support
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-!
# Choosing twins

When testing by comparison of a product with a disjoint copy,
we choose a permutation involutive locally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open scoped Pointwise
variable {s t : Set Wire} {g : Sym}

structure Twin (g : Sym) (s : Set Wire) : Prop where
  away : Disjoint s (g • s)
  twice : ∀ w ∈ s, g • g • w = w

theorem Twin.subset (h : Twin g t) (sub : s ⊆ t) : Twin g s :=
  ⟨h.away.mono sub (Set.image_mono sub), fun w hw => h.twice w (sub hw)⟩

theorem Twin.square {α : Type*} [MulAction Sym α] {x : α} (h : Twin g s) (hx : Supports s x) :
    g • g • x = x := by
  rw [← mul_smul]
  exact hx _ fun w hw => (mul_smul ..).trans (h.twice w hw)

theorem exists_twin_fix (hs : Local s) (ht : Local t) (d : Disjoint s t) :
    ∃ g : Sym, Twin g s ∧ ∀ w ∈ t, g • w = w := by
  classical
  obtain ⟨a,ha,hf⟩ := hs.relocate_fix hs ht (by simpa using d)
  let f (w : Wire) := if w ∈ s then a • w else a⁻¹ • w
  have right {w} (hw : w ∈ s) : f w = a • w := ite_eq_left hw
  have left {w} (hw : w ∈ s) : f (a • w) = w :=
    (ite_eq_right (Set.disjoint_left.mp ha ⟨w,hw,rfl⟩)).trans (inv_smul_smul ..)
  have fix {w} (hw : w ∈ t) : f w = w :=
    (ite_eq_right (Set.disjoint_left.mp d.symm hw)).trans (inv_smul_eq_iff.mpr (hf _ hw).symm)
  have invol {w} (hw : w ∈ s ∪ a • s ∪ t) : f (f w) = w := by
    rcases hw with (h|⟨v,h,rfl⟩)|h
    · rw [right h,left h]
    · rw [left h,right h]
    · rw [fix h,fix h]

  obtain ⟨g,hg⟩ := ((hs.union (hs.smul a)).union ht).extendOn f
    (fun _ hx _ hy e => (invol hx).symm.trans ((congrArg f e).trans (invol hy)))
    (by intro w _; unfold f; split <;> rfl)
  have gr {w} (hw : w ∈ s) : g • w = a • w := (hg _ (.inl (.inl hw))).trans (right hw)
  exact ⟨g,⟨ha.symm.mono_right (by rintro _ ⟨w,hw,rfl⟩; exact ⟨w,hw,(gr hw).symm⟩),
    fun w hw => by rw [gr hw,hg _ (.inl (.inr ⟨w,hw,rfl⟩)),left hw]⟩,
    fun w hw => (hg _ (.inr hw)).trans (fix hw)⟩

theorem exists_twin (hs : Local s) : ∃ g : Sym, Twin g s :=
  (exists_twin_fix hs Local.empty (by simp)).imp fun _ h => h.1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
