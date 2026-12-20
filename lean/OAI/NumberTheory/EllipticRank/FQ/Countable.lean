module
public import OAI.NumberTheory.EllipticRank.Gems.Token

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open Catalog
set_option synthInstance.maxSize 4096
variable {g : Grid} {C : Catalog.{0,0} g}

theorem Shape.finite_iso (α β : Shape g) : Finite (α.Iso β) :=
  Finite.of_injective (fun e : α.Iso β => (⇑e : α.Sig → β.Sig)) DFunLike.coe_injective

local instance (R M N : Type) [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Finite M] [Finite N] :
    Finite (M ≃ₗ[R] N) :=
  Finite.of_injective (fun e : M ≃ₗ[R] N => (⇑e : M → N)) DFunLike.coe_injective

instance (g : Grid) : Countable (Shape.Code g) := by
  apply Function.Surjective.countable
    (f := fun t : Σ n, Fin n → g.C => ⟨t.1,t.2⟩)
  intro t
  exact ⟨⟨t.n,t.cell⟩,rfl⟩

namespace Catalog

variable [Countable C.Key]

private theorem tok_layer (n : ℕ) : { t : C.Tok | t.depth < n }.Countable := by
  induction n with
  | zero => simp
  | succ n ih =>
    let T := { t : C.Tok | t.depth < n }
    have : Countable T := ih
    let make : (Σ (m : ℕ) (x : Fin m → T) (K I : Shape.Code g),
        ((SlotList.ofFamily fun i => (x i).val).bundle C.tokens).Iso (K.shape.prod I.shape) ×
        Bool) → C.Tok :=
      fun ⟨m,x,K,I,e,b⟩ => Fork.child ⟨m,fun i => (x i).val,K,I,e⟩ b
    apply ((Set.countable_range (Tok.seed (C := C))).union (Set.countable_range make)).mono
    intro t
    induction t using Tok.induction with
    | seed x => exact fun _ => .inl ⟨x,rfl⟩
    | child f b =>
      intro h
      right
      exact ⟨⟨f.n, fun i => ⟨f.arg i, (f.arg_lt i).trans_le (Nat.le_of_lt_succ h)⟩,
        f.K,f.I,f.e,b⟩, rfl⟩

instance : Countable C.Tok := by
  rw [← Set.countable_univ_iff]
  apply (Set.countable_iUnion tok_layer).mono
  exact fun t _ => Set.mem_iUnion.mpr ⟨_,Nat.lt_succ_self t.depth⟩
