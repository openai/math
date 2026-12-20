module
public import OAI.NumberTheory.RankCircuits.HX.SumHom

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Hom
open Obj

variable {X Y : C.Obj}

theorem range_bot_iff {f : X ⟶ₕ Y} : f.range = ⊥ ↔ f = 0 := by
  constructor
  · intro h; ext x; simpa only [h, Sub.mem_bot, zero_apply] using f.apply_mem_range x
  · rintro rfl; ext; simp [hx_mem, eq_comm]

theorem rank_eq_zero {f : X ⟶ₕ Y} : f.rank = 0 ↔ f = 0 := by
  rw [rank,Sub.dim_eq_zero,range_bot_iff]

theorem rank_zero : (0 : X ⟶ₕ Y).rank = 0 := rank_eq_zero.2 rfl

variable [G.Small I]

open Classical in
def partSum (f : I → (X ⟶ₕ Y)) (p : IPred I) : X ⟶ₕ Y :=
  ∑ₕ i, if i ∈ p then f i else 0

@[legal] theorem legal_partSum : Legal (@partSum G kx C) := by unfold partSum; legal

@[simp] theorem partSum_emptyP (f : I → (X ⟶ₕ Y)) : partSum f IPred.emptyP = 0 := by simp [partSum]
@[simp] theorem partSum_fullP (f : I → (X ⟶ₕ Y)) : partSum f IPred.fullP = sum f := by simp [partSum]

theorem partSum_plus (f : I → (X ⟶ₕ Y)) {p : IPred I} {i : I} (hi : i ∉ p)
    (hf : Legal f := by legal) : partSum f (IPred.plus i p) = f i + partSum f p := by
  classical
  unfold partSum
  rw [←sum_ite_eq i f, ←sum_add]
  apply sum_congr; intro j
  by_cases h : j = i
  · subst j; simp [hi]
  · simp [h]

/-- From one-step constancy deduce global equality by telescoping
  the rank of discrepancy (rather than trying induction). -/
theorem ipred_constant (u : IPred I → (X ⟶ₕ Y))
    (step : ∀ p i, i ∉ p → u (IPred.plus i p) = u p)
    (hu : Legal u := by legal) : u IPred.fullP = u IPred.emptyP := by
  have h := ipred_telescope (fun p => (u p - u IPred.emptyP).rank)
    (fun p i hi => by rw [step p i hi])
  rw [sub_self,rank_zero] at h
  exact sub_eq_zero.mp (rank_eq_zero.mp (le_antisymm h (rank_nonneg _)))

/-- Recover a total increment from one-step increments by applying
  `ipred_constant` after correcting by partial sums. -/
theorem sum_of_steps (u : IPred I → (X ⟶ₕ Y)) (f : I → (X ⟶ₕ Y))
    (step : ∀ p i, i ∉ p → u (IPred.plus i p) = f i + u p)
    (hu : Legal u := by legal) (hf : Legal f := by legal) :
    u IPred.fullP = sum f + u IPred.emptyP := by
  have h := ipred_constant (fun p => u p - partSum f p)
    (fun p i hi => by rw [step p i hi,partSum_plus f hi,add_sub_add_left_eq_sub])
  rw [partSum_fullP, partSum_emptyP, sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h

end Hom
end OAI.NumberTheory.RankCircuits.HX
