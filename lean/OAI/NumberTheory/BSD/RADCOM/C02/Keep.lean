module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepKeep
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCatService
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Quasi
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Proof of separating-test preservation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open Sheet Filter

universe u

theorem keep [Transfer] : Keep where
  strong F _ h r d := Transfer.map F.n ⟨inferInstance⟩ ⟨inferInstance⟩ (h r d)

private lemma quasi {C D : Sheet} [C.Length] [D.Length] [D.Ab] (F : C.Map D)
    [F.Total] [F.PP] [F.IsEquiv] [F.LengthPreserving] :
    F.quasi.LengthPreserving := by
  refine .of_rk fun X _ => ?_
  rw [← F.rk_ob (by simp)]
  have e := (F.isIso_quasiTarget X (by simp)).rk_eq
  rw [Map.Trans.src_app,Map.Trans.tgt_app] at e
  exact e

theorem keepLimit [Transfer] [UPTransfer.{u}] : LimitKeep.{u} where
  limitTrim {ι} _ _ {U} _ {W} _ {_} _ {_} _ _ _ _ _ L F _ _ h r d := by
    have := quasi F.n
    apply Transfer.map (F.n.quasi.comp L.neutral) ⟨inferInstance⟩ ⟨inferInstance⟩
    exact UPTransfer.up U (fun i => (W i).N) (fun _ => ⟨inferInstance⟩)
      (h.mono fun _ t => t r d) ⟨inferInstance⟩

end OAI.NumberTheory.BSD.RADCOM.Sep
