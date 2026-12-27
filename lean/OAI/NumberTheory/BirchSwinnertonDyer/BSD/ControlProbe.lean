module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Generated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Evaluate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JumpProbe

/-!
# Rank probes for projective categories

Evaluation of projectives over endomorphisms of a finite-length object
is a rank probe provided that the support condition is closed. Tensoring
by spectators is continuous because it is generated additively by
the identity after enlarging supports.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD
open P2 SharedCat

variable {C A : Type*} [Category* C] [Category* A] [Abelian A] [LengthInf A] {X : A}

namespace SharedCat.Generated

theorem finite {Y : A} (h : Generated X Y) (hY : elen Y ≠ ⊤) : elen X ≠ ⊤ := by
  obtain ⟨ι,hι,s,r,e⟩ := h
  rw [← erk_id, ← e]
  refine ne_top_of_le_ne_top ?_ (erk_sum_le ..)
  exact ENNReal.sum_ne_top.mpr fun i _ => ne_top_of_le_ne_top hY
    ((erk_comp_le_left ..).trans (erk_le_elen_target _))

theorem bounds {F G : C ⥤ A} (h : Generated F G) : RankProbe.Bounds G F := by
  obtain ⟨ι,hι,s,r,e⟩ := iff_forall.mp h
  intro X Y
  refine ⟨Fintype.card ι, fun f => ?_⟩
  rw [← Category.comp_id (F.map f), ← e Y, Preadditive.comp_sum, ← Finset.card_univ,
    ← Finset.sum_const]
  refine (erk_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [NatTrans.naturality_assoc]
  exact (erk_comp_le_right ..).trans (erk_comp_le_left ..)

end SharedCat.Generated

namespace Log
open scoped ERankMetric

theorem Raw.probe (hx : elen X ≠ ⊤) : RankProbe (evaluate X) where
  finite M := Generated.finite ⟨_,inferInstance,_,_,(evaluateFrame M).total⟩ hx
  faithful := inferInstance
  closed M N := by rw [Set.range_eq_univ.mpr (evaluate X).map_surjective]; exact isClosed_univ

namespace RawOver
variable {S T U : Subring (End X)}

theorem probe (hx : elen X ≠ ⊤) (h : IsClosed (S : Set (End X))) :
    RankProbe (evaluate S) where
  finite M := (Raw.probe hx).finite M.raw
  faithful := inferInstance
  closed M N := by
    rw [← @_root_.Set.ofPred_mem_eq _ (Set.range _)]
    simp only [mem_range_evaluate_iff, _root_.Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => h.preimage ?_
    fun_prop

theorem bounds_right (h : S ≤ U) (K : Kronecker (ctrl S) (ctrl T) (ctrl U)) (N : RawOver T) :
    RankProbe.Bounds (evaluate S) (K.biAdd.right N ⋙ evaluate U) :=
  ((generated_right h K N).whiskerRight (evaluate U)).bounds

theorem bounds_left (h : T ≤ U) (K : Kronecker (ctrl S) (ctrl T) (ctrl U)) (M : RawOver S) :
    RankProbe.Bounds (evaluate T) (K.biAdd.left M ⋙ evaluate U) :=
  ((generated_left h K M).whiskerRight (evaluate U)).bounds

end RawOver
end Log
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
