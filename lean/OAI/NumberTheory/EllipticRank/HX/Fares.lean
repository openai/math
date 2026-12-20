module
public import OAI.NumberTheory.RankCircuits.HX.Weight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.IsWeight
open NSA
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] Knobs.prod

variable {G : Scale} {kx : Sig G} {C : HX G kx} {A B : kx.Wire}
variable {w : ∀ {A}, C.Zone A → G.R}
variable (hw : IsWeight (@w))
include hw

theorem ker_le (U : C.Zone A) (f : kx.Arr A B) : w (U.ker f) ≤ w U :=
  (le_add_of_nonneg_right (hw.nonneg _)).trans (hw.grade U f)

theorem grade_whereIn (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) :
    w (U.whereIn f V) + w (U.image f ⊔ V) ≤ w U + w V := by
  let g := f.comp (Knobs.fst A B) - Knobs.snd A B
  have e : (U.prod V).image g = U.image f ⊔ V := by
    ext x
    simp [g,hx_mem,Pin.exists_pair]
    constructor
    · rintro ⟨a,b,⟨ha,hb⟩,rfl⟩
      exact ⟨a, ha, _, V.neg_mem hb, (sub_eq_add_neg ..).symm⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨_,_,⟨ha,V.neg_mem hb⟩, by simp⟩

  rw [← e,← hw.prod U V]
  refine le_trans (add_le_add ?_ le_rfl) (hw.grade _ g)
  exact hw.image_le _ (Knobs.fst A B)

theorem whereIn_le (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) :
    w (U.whereIn f V) ≤ w U + w V :=
  (le_add_of_nonneg_right (hw.nonneg _)).trans (hw.grade_whereIn U f V)

theorem submod (U V : C.Zone A) :
    w (U ⊓ V) + w (U ⊔ V) ≤ w U + w V := by
  have e : U ⊓ V = U.whereIn (Knobs.id A) V := by ext; simp
  rw [e]
  have j : U.image (Knobs.id A) = U := by ext; simp [hx_mem]
  simpa only [j] using hw.grade_whereIn U (Knobs.id A) V

theorem inf_le (U V : C.Zone A) : w (U ⊓ V) ≤ w U + w V :=
  (le_add_of_nonneg_right (hw.nonneg _)).trans (hw.submod U V)

theorem sup_le (U V : C.Zone A) : w (U ⊔ V) ≤ w U + w V :=
  (le_add_of_nonneg_left (hw.nonneg _)).trans (hw.submod U V)

theorem image_zero {U : C.Zone A} (hu : w U = 0) (f : kx.Arr A B) :
    w (U.image f) = 0 := (hw.nonneg _).antisymm' ((hw.image_le ..).trans_eq hu)
theorem ker_zero {U : C.Zone A} (hu : w U = 0) (f : kx.Arr A B) :
    w (U.ker f) = 0 := (hw.nonneg _).antisymm' ((hw.ker_le ..).trans_eq hu)

theorem prod_zero {U : C.Zone A} {V : C.Zone B} (hu : w U = 0) (hv : w V = 0) :
    w (U.prod V) = 0 := by rw [hw.prod,hu,hv,add_zero]

theorem whereIn_zero {U : C.Zone A} {V : C.Zone B} (hu : w U = 0) (hv : w V = 0)
    (f : kx.Arr A B) : w (U.whereIn f V) = 0 :=
  (hw.nonneg _).antisymm' ((hw.whereIn_le ..).trans_eq (by rw [hu,hv,add_zero]))

theorem inf_zero {U V : C.Zone A} (hu : w U = 0) (hv : w V = 0) : w (U ⊓ V) = 0 :=
  (hw.nonneg _).antisymm' ((hw.inf_le ..).trans_eq (by rw [hu,hv,add_zero]))

theorem sup_zero {U V : C.Zone A} (hu : w U = 0) (hv : w V = 0) : w (U ⊔ V) = 0 :=
  (hw.nonneg _).antisymm' ((hw.sup_le ..).trans_eq (by rw [hu,hv,add_zero]))

theorem pi_zero {I : NSA.Obj.{0}} [G.Small I] {W : I → kx.Wire}
    {U : ∀ i, C.Zone (W i)} (h : ∀ i, w (U i) = 0)
    (hW : Legal W := by legal) (hU : Legal U := by legal) :
    w (Zone.pi U) = 0 := by rw [hw.pi U hW hU]; simp only [h]; simp

end OAI.NumberTheory.RankCircuits.HX.IsWeight
