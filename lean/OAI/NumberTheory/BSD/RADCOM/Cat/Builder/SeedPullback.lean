module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.SeedPlus

/-!
# Weak pullbacks from rank-nullity

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B C : O}

/-- Kernel excision criterion. If the image of one wire on the
kernel of a second already exhausts the image, the converse holds. -/
def Excision : Prop :=
  ∀ ⦃A B C⦄ (f : Hom A B) (g : Hom A C) (u : Cut A),
    s.map f (u ⊓ s.comap g ⊥) = s.map f u →
      s.map g (u ⊓ s.comap f ⊥) = s.map g u

theorem Excision.weakPB {s : Seed P Cut} (h : s.Excision) : s.WeakPB := by
  intro A B C f g u v huv
  let k := P.copair f (-g)
  refine ⟨_, P.fst A B, P.snd A B, s.box u v ⊓ s.comap k ⊥, ?_, ?_, ?_⟩
  · have e : s.map k (s.box u v ⊓ s.comap (P.fst A B) ⊥) = s.map k (s.box u v) := by
      rw [comap_fst, ← box_inf]
      simp [k, huv]
    rw [h _ _ _ e, map_fst_box]
  · exact (s.monotone_map _ inf_le_left).trans_eq (s.map_snd_box u v)
  · have e : P.comp f (P.fst A B) - P.comp g (P.snd A B) = k := by
      simp [k, Preadd.copair, P.neg_comp, sub_eq_add_neg]
    rw [e, ← le_bot_iff, s.gc]
    exact inf_le_right

/-- A faithful dimension with rank-nullity implies kernel excision:
compute the dimension by peeling off the two images in either order. -/
theorem excision_of_rank {M : Type*} [AddCancelCommMonoid M]
    (dim : ∀ {A}, Cut A → M)
    (strict : ∀ {A} {u v : Cut A}, u ≤ v → dim u = dim v → u = v)
    (rn : ∀ {A B} (f : Hom A B) (u),
      dim (s.map f u) + dim (u ⊓ s.comap f ⊥) = dim u) : s.Excision := by
  intro A B C f g u h
  apply strict (s.monotone_map g inf_le_left)
  let tail := dim (s.map f u) + dim (u ⊓ s.comap f ⊥ ⊓ s.comap g ⊥)
  apply add_right_cancel (b := tail)
  calc
    dim (s.map g (u ⊓ s.comap f ⊥)) + tail = dim u := by
      unfold tail
      rw [add_left_comm, rn, rn]
    _ = dim (s.map g u) + tail := by
      unfold tail
      rw [← h, inf_right_comm, rn, rn]

theorem weakPB_of_rank {M : Type*} [AddCancelCommMonoid M] [Preorder M]
    (dim : ∀ {A}, Cut A → M)
    (strict : ∀ A, StrictMono (@dim A))
    (rn : ∀ {A B} (f : Hom A B) (u),
      dim (s.map f u) + dim (u ⊓ s.comap f ⊥) = dim u) : s.WeakPB :=
  (s.excision_of_rank dim
    (fun h e => h.eq_or_lt.resolve_right (fun l => (strict _ l).ne e))
    rn).weakPB

end Seed

end OAI.NumberTheory.BSD.RADCOM.Builder
