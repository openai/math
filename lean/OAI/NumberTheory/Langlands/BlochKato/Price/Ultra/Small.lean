module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room

/-!
# Small families of coupons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Ultra

open Filter Topology
open scoped Classical

variable {k I J : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} {U : Ultrafilter J} {C : J → Room k s}
  {x y : ∀ j, (C j).V}

/-- A family qualifies for the limit. -/
structure Small (U : Ultrafilter J) (C : J → Room k s) (x : ∀ j, (C j).V) : Prop where
  support : ∃ p : Finset I, ∀ᶠ j in U, (C j).toPre.Lives p (x j)
  bound : ∃ B, ∀ᶠ j in U, (C j).h (x j) ≤ B

/-- Small families are closed under addition. -/
def Sustainable (U : Ultrafilter J) (C : J → Room k s) : Prop :=
  ∀ ⦃x y⦄, Small U C x → Small U C y → Small U C (x+y)

namespace Small

theorem congr (hx : Small U C x) (eq : ∀ᶠ j in U, x j = y j) : Small U C y := by
  obtain ⟨p, hp⟩ := hx.support
  obtain ⟨B, hB⟩ := hx.bound
  refine ⟨⟨p, ?_⟩, ⟨B, ?_⟩⟩
  · filter_upwards [hp, eq] with _ h e; rwa [← e]
  · filter_upwards [hB, eq] with _ h e; rwa [← e]

theorem unit : Small U C (fun j => (C j).u) where
  support := ⟨∅, Eventually.of_forall fun j i _ => (C j).valid.eu i⟩
  bound := ⟨1, Eventually.of_forall fun j => (C j).charge.unit.le⟩

theorem smul (hx : Small U C x) (a : k) : Small U C (a • x) := by
  obtain ⟨p, hp⟩ := hx.support
  obtain ⟨B, hB⟩ := hx.bound
  refine ⟨⟨p, ?_⟩, ⟨‖a‖ * B, ?_⟩⟩
  · filter_upwards [hp] with j h i hi
    rw [Pi.smul_apply, map_smul, h i hi]
  · filter_upwards [hB] with j h
    rw [Room.h, Pi.smul_apply, (C j).ground]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem zero : Small U C 0 := by simpa using (unit (C := C) (U := U)).smul 0

theorem tensor (hx : Small U C x) (hy : Small U C y) :
    Small U C (fun j => (C j).t (x j) (y j)) := by
  obtain ⟨p, hp⟩ := hx.support
  obtain ⟨q, hq⟩ := hy.support
  obtain ⟨A, hA⟩ := hx.bound
  obtain ⟨B, hB⟩ := hy.bound
  refine ⟨⟨p∪q, ?_⟩, ⟨A*B, ?_⟩⟩
  · filter_upwards [hp, hq] with j h g i hi
    rw [← ((C j).S i).te, (C j).valid.nat,
      h i (fun e => hi (Finset.mem_union_left _ e)),
      g i (fun e => hi (Finset.mem_union_right _ e))]
  · filter_upwards [hA, hB] with j a b
    rw [Room.h, (C j).charge.prod]
    exact mul_le_mul a b ((C j).charge.nn _) (((C j).charge.nn _).trans a)

theorem act (hx : Small U C x) (i) (a : ∀ j, ((C j).S i).R) :
    Small U C (fun j => (C j).act i (a j) (x j)) := by
  obtain ⟨p, hp⟩ := hx.support
  obtain ⟨B, hB⟩ := hx.bound
  refine ⟨⟨insert i.val p, ?_⟩, ⟨B, hB.mono (fun j => ((C j).charge.act _ _ _).trans)⟩⟩
  filter_upwards [hp] with j h l hl
  have ne : l ≠ i := by rintro rfl; exact hl (Finset.mem_insert_self ..)
  rw [← Module.End.mul_apply, ((C j).commute ne _ _).eq,
    Module.End.mul_apply, h l (fun e => hl (Finset.mem_insert_of_mem e))]

end Small
end Ultra

end OAI.NumberTheory.Langlands.BlochKato.Price
