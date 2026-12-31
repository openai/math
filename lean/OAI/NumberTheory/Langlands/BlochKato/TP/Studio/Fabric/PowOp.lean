module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Pow

/-!
# Spokes on powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  (F : Fabric R D) (ι : Type)

def Op.coeff (K) (i : ι) : (F.pow ι).Op F K 0 :=
  (F.powProj_carries ι i).op K

def Op.colIn (K) (i : ι) : F.Op (F.pow ι) K 0 :=
  (F.powIncl_carries ι i).op K

namespace Op

theorem coeff_diag (K i d) :
    (coeff F ι K i).diag d = F.powEval ι K d i := rfl

theorem restrict_coeff {K L} (i) (h : F.Covers K L) :
    (coeff F ι K i).restrict h = coeff F ι L i :=
  Carries.restrict_op _ _

theorem restrict_colIn {K L} (i) (h : (F.pow ι).Covers K L) :
    (colIn F ι K i).restrict h = colIn F ι L i :=
  Carries.restrict_op _ _

theorem eval_colIn (K) (i j) [Decidable (i = j)] (d) (x : F.slot K d) :
    (F.powEval ι K d i).f (((colIn F ι K j).diag d).f x) =
      if i = j then x else 0 := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  rw [colIn, diag, Carries.op_map, Carries.map_rf, powEval_rf]
  split_ifs with h
  · apply congrArg
    exact Subtype.ext (by simp [powIncl_f, h])
  · rw [← map_zero (F.rf K d).f]
    apply congrArg
    exact Subtype.ext (by simp [powIncl_f, h])

end Op

variable [Fintype ι]

open Op in
def powSpokes : F.Spokes (F.pow ι) ι where
  incl := colIn F ι ∅
  proj := coeff F ι ∅
  diag i := by
    classical
    apply ext_diag
    intro d
    rw [putL_diag, coeff_diag, id_diag]
    exact Hom.ext_apply fun x => by simp [eval_colIn]
  cross h := by
    classical
    apply ext_diag
    intro d
    rw [putL_diag, coeff_diag, zero_diag]
    exact Hom.ext_apply fun x => by simp [eval_colIn, h]
  sum := by
    classical
    apply ext_diag
    intro d
    ext x
    apply F.powEval_ext
    intro i
    rw [sum_diag, Hom.sum_f, LinearMap.sum_apply, map_sum]
    simp [putL_diag, coeff_diag, eval_colIn]

theorem powSpokes_pr (K i) : (F.powSpokes ι).pr K i = Op.coeff F ι K i :=
  Op.restrict_coeff F ι _ _

theorem powSpokes_inl (K i) : (F.powSpokes ι).inl K i = Op.colIn F ι K i :=
  Op.restrict_colIn F ι _ _

theorem powSpokes_slot (K d) : (F.powSpokes ι).slot K d = F.powSlot ι K d := by
  unfold Spokes.slot powSlot
  simp only [powSpokes_pr, Op.coeff_diag]

variable {F} {K L : Set D}

theorem Covers.pow (h : F.Covers K L) : (F.pow ι).Covers K L :=
  fun d => ((h.to d).pow ι).den

end Studio.Fabric
end OAI.NumberTheory.Langlands.BlochKato.TP
