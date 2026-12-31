module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameCoord
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutGraph

/-!
# Axial coordinate frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cut
open Finset hiding Nonempty

namespace FrameSum

variable {S : PP Mat} {κ : Type} {e : κ → Key} {K : Finset Key}

/-- Frame from a labelling of a finite set of keys. -/
@[simps]
def axial (e : κ → Key) (K : Finset Key) : FrameSum S κ where
  inc i := axTo (e i)
  proj i := axFrom K (e i)

variable [Fintype κ]

theorem sup_keys (he : Set.range e = K) (X : Key → Cut S) :
    (univ.sup fun i => X (e i)) = K.sup X := by
  apply eq_of_forall_ge_iff
  intro Z
  simp only [Finset.sup_le_iff, mem_univ, true_implies]
  simp only [← Finset.mem_coe, ← he, Set.forall_mem_range]

theorem good_axial (he : Set.range e = K) (hi : Function.Injective e) :
    (axial e K : FrameSum S κ).Good (axis K).ivl (fun _ => Ivl.unit) := by
  have m i : e i ∈ K := by rw [← Finset.mem_coe, ← he]; exact Set.mem_range_self _
  exact {
    inc_hom := fun i => hom_axTo' (m i)
    proj_hom := fun _ => hom_axFrom ..
    inc_proj := fun i => axTo_seq_axFrom (m i)
    inc_proj_ne := fun h => axTo_seq_axFrom_ne (m _) (hi.ne h)
    full := by
      simp only [axial_inc, ran_axTo]
      rw [sup_keys he (fun k => axis {k}), sup_axis_singleton]
      rfl
  }

theorem good_axial_val (K : Finset Key) :
    (axial Subtype.val K : FrameSum S K).Good (axis K).ivl (fun _ => Ivl.unit) :=
  good_axial (by simp) Subtype.val_injective

theorem zip_axial (e : κ → Key) (K : Finset Key) (X : κ → Cut S) :
    (axial e K).zip X = univ.sup fun i => put (e i) (X i) :=
  rfl

theorem zip_axial_place (he : Set.range e = K) (X : S.pred Mat.one) :
    (axial e K).zip (fun _ => place (.single 0) X) = K.sup fun k => place (.single k) X := by
  simp only [zip_axial, put_place_single]
  exact sup_keys he (fun k => place (.single k) X)

end FrameSum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
