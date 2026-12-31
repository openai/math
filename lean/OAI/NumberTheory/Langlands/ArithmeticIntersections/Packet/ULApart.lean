module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cardinal
open scoped Pointwise

variable {I : Type} {S : I → RawSpace ℝ} {a b : Mat}

theorem RawSpace.exists_joint_support (hi : #I ≤ 𝔠) (p : ∀ i, (S i).pred a) :
    ∃ s, Local s ∧ ∀ i, Supports s (p i) := by
  choose s hs hp using fun i => (S i).exists_local (p i)
  exact ⟨_, Local.iUnion hi hs, fun i => (hp i).mono (Set.subset_iUnion _ i)⟩

/--
If two nominal elements are apart, can find permutations fixing the respective
element, after which arbitrary families of predicates are apart termwise.
Useful for ultraproducts: take the elements to be classes of the families.
-/
theorem Apart.rename_family {X Y : Type*} [MulAction Sym X] [MulAction Sym Y]
    {x : X} {y : Y} (h : Apart x y)
    (hi : #I ≤ 𝔠) (p : ∀ i, (S i).pred a) (q : ∀ i, (S i).pred b) :
    ∃ f g : Sym, f • x = x ∧ g • y = y ∧ ∀ i, Apart (f • p i) (g • q i) := by
  obtain ⟨s,hs,hp⟩ := RawSpace.exists_joint_support hi p
  obtain ⟨t,ht,hq⟩ := RawSpace.exists_joint_support hi q
  obtain ⟨f,g,hf,hg,d⟩ := h.relocate hs ht
  exact ⟨f,g,hf,hg, fun i =>
    ⟨_,_, hs.smul f, ht.smul g, (hp i).smul f, (hq i).smul g, d⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
