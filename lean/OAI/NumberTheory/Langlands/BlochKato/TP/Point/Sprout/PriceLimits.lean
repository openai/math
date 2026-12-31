module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Price
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Envelope

/-!
# Directed intersections and countable hulls
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set
open scoped ENNReal

variable {W : Field} {α β ι : Type} [Countable α] {Y : ι → Set (Tu W α)}

private theorem flat [Nonempty ι] (a : ∀ i, Kpt (Y i)) (d : Directed (· ⊇ ·) Y) :
    Net (fun p : Σ i, Above (Y i) => p.2.val) (⋂ i, Y i) where
  inh := ⟨⟨Classical.ofNonempty,Classical.ofNonempty⟩⟩
  directed := by
    rintro ⟨i,A⟩ ⟨j,B⟩
    obtain ⟨k,r,s⟩ := d i j
    exact ⟨⟨k,⟨_,fun _ h => eval_inf.mpr ⟨A.prop (r h),B.prop (s h)⟩⟩⟩,
      inf_le_left,inf_le_right⟩
  inside p := (iInter_subset _ p.1).trans p.2.prop
  exact h := mem_iInter.mpr fun i => (a i).separated _ (fun A r => h ⟨i,⟨A,r⟩⟩)

theorem price_directed (a : ∀ i, Kpt (Y i)) (d : Directed (· ⊇ ·) Y) (Z) :
    price Z (⋂ i, Y i) ≤ ⨆ i, price Z (Y i) := by
  cases isEmpty_or_nonempty ι
  · rw [iInter_of_empty,price_zero (subset_univ _)]
    exact zero_le
  rw [(flat a d).price_eq]
  exact iSup_le fun p => le_iSup_of_le p.1 (micro_price _ p.2.prop)

theorem projection_directed [Countable β] [Nonempty ι]
    (a : ∀ i, Kpt (Y i)) (d : Directed (· ⊇ ·) Y) (f : β → α) (hf : Function.Injective f) :
    (⋂ i, restr f '' Y i) ⊆ restr f '' (⋂ i, Y i) := by
  intro x hx
  refine ((flat a d).project f hf).exact fun ⟨i,A⟩ => ?_
  obtain ⟨_,hy,rfl⟩ := mem_iInter.mp hx i
  exact eval_project (A.prop hy) f hf

/-- Countable hulls. -/
theorem price_countable [Countable ι] (Y : ι → Set (Tu W α)) (Z) :
    price (Pre.hull (Endo W) (⋃ i, Y i)) Z ≤ ⨆ i, price (Y i) Z := by
  refine le_of_forall_gt_imp_ge_of_dense (fun r h => iSup_le fun B => ?_)
  choose A ok using fun i => iInf_lt_iff.mp
    ((micro_price (Y i) B.prop).trans_lt ((le_iSup (fun j => price (Y j) Z) i).trans_lt h))
  obtain ⟨E,le,e⟩ := envelope (fun i => (A i).val) B.val r ok
  have contain : (⋃ i, Y i) ⊆ eval E :=
    iUnion_subset fun i => ((A i).prop).trans ((k_eval E).reflection ((price_fee ..).trans (e i)))
  exact (micro_bound (iInter₂_subset (eval E) ⟨k_eval E,contain⟩) _).trans le

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
