module

public import OAI.NumberTheory.Langlands.FlagPoint.AlgebraBasic
public import OAI.NumberTheory.Langlands.Nested

/-! # Flags by recursion -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FlagPoint
open Submodule

variable {R S : Type} [CommRing R] [CommRing S] {M : Type} [AddCommGroup M] [Module R M]
variable {m : ℕ}

section Nil

variable {w : Fin 0 → ℕ}

instance : Subsingleton (FlagPoint R M w) :=
  ⟨fun x y => FlagPoint.ext (funext fun v => by
    rw [show v = 0 by omega, x.zero, y.zero])⟩

def nil (h : HasRank R M 0) : FlagPoint R M w where
  F _ := ⊤
  anti := antitone_const
  zero := rfl
  last := by have := h.subsingleton; exact Subsingleton.elim ..
  hasRank v := by rw [show v = 0 by omega, Fin.partialSum_zero]; exact hasRank_quot_top ..

end Nil

variable {w : Fin (m+1) → ℕ}

def head (x : FlagPoint R M w) : QuotientPoint R M (w 0) :=
  ⟨x.F (Fin.succ 0), by
    simpa only [Fin.partialSum_succ', Fin.partialSum_zero, Nat.add_zero] using x.hasRank (Fin.succ 0)⟩

def tail (x : FlagPoint R M w) : FlagPoint R x.head.kernel (Fin.tail w) where
  F v := (x.F v.succ).comap x.head.kernel.subtype
  anti _ _ h := comap_mono (x.anti (Fin.succ_le_succ_iff.mpr h))
  zero := top_unique (fun v _ => v.property)
  last := by
    rw [Fin.succ_last, x.last]
    exact bot_unique (fun v h => Subtype.ext h)
  hasRank v := by
    have h : x.F v.succ ≤ x.head.kernel :=
      x.anti (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
    have := (x.hasRank _).subquot x.head.hasRank h
    rw [Fin.partialSum_succ', Nat.add_sub_cancel_left] at this
    exact this

def cons (w : Fin (m+1) → ℕ) (x : QuotientPoint R M (w 0))
    (y : FlagPoint R x.kernel (Fin.tail w)) : FlagPoint R M w where
  F := Fin.cases ⊤ (fun v => (y.F v).map x.kernel.subtype)
  anti := Fin.antitone_iff_succ_le.mpr (by
    intro i
    cases i using Fin.cases with
    | zero => exact le_top
    | succ j => exact map_mono (y.step j))
  zero := rfl
  last := by
    change (y.F (Fin.last _)).map _ = _
    rw [y.last, Submodule.map_bot]
  hasRank v := by
    cases v using Fin.cases with
    | zero =>
      rw [Fin.partialSum_zero]
      exact hasRank_quot_top ..
    | succ i =>
      rw [Fin.partialSum_succ']
      exact x.hasRank.map_nested (y.hasRank i)

lemma cons_succ (x : QuotientPoint R M (w 0)) (y : FlagPoint R x.kernel (Fin.tail w))
    (v : Fin (m+1)) :
    (cons w x y).F v.succ = (y.F v).map x.kernel.subtype := rfl

lemma cons_head_tail (f : FlagPoint R M w) : cons w f.head f.tail = f := by
  refine FlagPoint.ext (funext (Fin.cases f.zero.symm (fun v => ?_)))
  rw [cons_succ]
  unfold tail
  simp only [map_comap_subtype]
  exact inf_eq_right.mpr (f.anti (Fin.succ_le_succ_iff.mpr (Fin.zero_le _)))

lemma head_cons (x : QuotientPoint R M (w 0)) (y : FlagPoint R x.kernel (Fin.tail w)) :
    (cons w x y).head = x := by
  apply QuotientPoint.ext
  change (cons w x y).F (Fin.succ 0) = _
  rw [cons_succ, y.zero]
  simp

lemma cons_injective (x : QuotientPoint R M (w 0)) : Function.Injective (cons w x) := by
  intro y z h
  refine FlagPoint.ext (funext fun v => ?_)
  have h' := congrArg (fun f => f.F v.succ) h
  change (y.F _).map _ = (z.F _).map _ at h'
  exact map_injective_of_injective x.kernel.injective_subtype h'

/-- Unpacking first stage. -/
def uncons (w : Fin (m+1) → ℕ) :
    FlagPoint R M w ≃ Σ x : QuotientPoint R M (w 0), FlagPoint R x.kernel (Fin.tail w) where
  toFun f := ⟨f.head, f.tail⟩
  invFun y := cons w y.1 y.2
  left_inv := cons_head_tail
  right_inv y := by
    have hi : Function.Injective (fun z :
        (Σ x : QuotientPoint R M (w 0), FlagPoint R x.kernel (Fin.tail w)) => cons w z.1 z.2) := by
      rintro ⟨x,u⟩ ⟨y,v⟩ (h : cons w x u = cons w y v)
      have h' := congrArg head h
      rw [head_cons, head_cons] at h'
      subst y
      rw [cons_injective _ h]
    exact hi (cons_head_tail _)

variable {N : Type} [AddCommGroup N] [Module S N]
variable {σ : R →+* S} {L : M →ₛₗ[σ] N} (hL : IsBC L)

/-- Naturality of cons, given compatible restriction on kernels. -/
lemma map_cons {x : QuotientPoint R M (w 0)} {x' : QuotientPoint S N (w 0)}
    {K : x.kernel →ₛₗ[σ] x'.kernel} (hK : IsBC K) (he : ∀ v, L v.val = (K v).val)
    (y : FlagPoint R x.kernel (Fin.tail w)) :
    map hL (cons w x y) = cons w x' (map hK y) := by
  refine FlagPoint.ext (funext fun v => ?_)
  cases v using Fin.cases with
  | zero => rw [zero, zero]
  | succ i =>
    rw [cons_succ, map_F, map_F, cons_succ, ← spanMap_eq_map, ← spanMap_eq_map,
      ← spanMap_comp, ← spanMap_comp]
    congr 1
    exact LinearMap.ext he

end OAI.NumberTheory.Langlands.FlagPoint
