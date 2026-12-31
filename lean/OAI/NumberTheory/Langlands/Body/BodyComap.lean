module

public import OAI.NumberTheory.Langlands.Body.BodyEstimates

/-! Preimage of a body under a surjective homomorphism. -/

public section

namespace OAI.NumberTheory.Langlands.Body

open Combinatorics.Langlands

variable {W V : Type*} [AddCommGroup W] [AddCommGroup V]
  {F : Type*} [FunLike F W V] [AddMonoidHomClass F W V]
  (A : Body W) (B C : Body V)

theorem push_comap {f : F} (hf : Function.Surjective f) :
    (B.comap f).push f = B := by
  apply SetLike.coe_injective
  rw [coe_push, coe_comap, Set.image_preimage_eq _ hf]

theorem comap_push_add (f : F) :
    (A.push f + B).comap f = A + B.comap f := by
  ext x
  rw [mem_comap]
  constructor
  · rintro ⟨v, (hv : v ∈ (A.push f : Set V)), y, hy, he⟩
    rw [coe_push] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    refine ⟨_, ha, x - a, ?_, add_sub_cancel ..⟩
    change f (x-a) ∈ B
    rw [map_sub, ← he, add_sub_cancel_left]
    exact hy
  · rintro ⟨a, ha, w, hw, rfl⟩
    rw [map_add]
    exact add_mem (mem_push f ha) hw

variable {f : F} (hf : Function.Surjective f)
include hf

theorem comap_add : (B + C).comap f = B.comap f + C.comap f := by
  rw [← comap_push_add, push_comap B hf]

variable [Finite W] [Finite V]

theorem vol_comap_ker :
    (B.comap f).vol = B.vol + logSize {x | f x = 0} := by
  choose g hg using hf
  let e : V × W → W := fun p => g p.1 + p.2
  have he {x : V} {k : W} (hk : f k = 0) : f (e (x,k)) = x := by simp [e, hg, hk]
  have heq : (B.comap f : Set W) = e '' ((B : Set V) ×ˢ {x | f x = 0}) := by
    apply Set.Subset.antisymm
    · intro x hx
      refine ⟨(f x, x - g (f x)), ⟨hx, ?_⟩, add_sub_cancel ..⟩
      simp [hg]
    · rintro _ ⟨⟨x,k⟩, ⟨hx,hk⟩, rfl⟩
      change f (e (x,k)) ∈ B
      rwa [he hk]
  rw [vol, heq, logSize_image]
  · exact logSize_prod B.nonempty ⟨0, map_zero _⟩
  rintro ⟨x,k⟩ ⟨_,hk⟩ ⟨y,l⟩ ⟨_,hl⟩ h
  have hxy := congrArg f h
  rw [he hk, he hl] at hxy
  subst y
  simpa [e] using h

theorem vol_comap :
    (B.comap f).vol = B.vol + (Real.log (Nat.card W) - Real.log (Nat.card V)) := by
  have hk := vol_comap_ker (⊤ : Body V) hf
  rw [show (⊤ : Body V).comap f = ⊤ by ext; simp, vol_top, vol_top] at hk
  rw [vol_comap_ker B hf, hk, add_sub_cancel_left]

theorem drift_comap_right : A.drift (B.comap f) = (A.push f).drift B := by
  rw [drift, ← comap_push_add, vol_comap _ hf, vol_comap B hf, add_sub_add_right_eq_sub]; rfl

theorem drift_comap : (B.comap f).drift (C.comap f) = B.drift C := by
  rw [drift_comap_right _ _ hf, push_comap B hf]

theorem err_comap : (B.comap f).err = B.err := B.drift_comap B hf

end OAI.NumberTheory.Langlands.Body
