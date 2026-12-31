module

public import OAI.NumberTheory.Langlands.Biscore.BiscorePush
public import OAI.NumberTheory.Langlands.ScoreTensorGrid
public import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit

/-!
# Independent pair
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Biscore

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (T : IndepPair L M N) (P : Biscore L) (Q : Biscore M)

theorem splits_leftHom (x) : (P.push T.leftHom).Splits (T.right x) := by
  intro t
  rw [push_pos, push_neg, RankHom.ge_mapScore, RankHom.gt_mapScore,
    inf_comm (T.right x), inf_comm (T.right x)]
  change T.rect _ _ ⊔ T.rect _ _ = _
  rw [← T.sup_rect, (P.isCompl t).sup_eq_top, T.top_rect]

theorem respects_leftHom (G : Score M) :
    (P.push T.leftHom).Respects (T.rightHom.mapScore G) :=
  fun _ => P.splits_leftHom T _

theorem comm_leftHom : (P.push T.leftHom).Comm (Q.push T.rightHom) :=
  ⟨P.respects_leftHom T _, P.respects_leftHom T _⟩

def tensor : Biscore N :=
  ⟨T.tensor P.pos Q.pos, T.tensor P.neg Q.neg, by
    rw [← T.tensor_add, P.opp, Q.opp, IndepPair.tensor,
      RankHom.mapScore_zero, RankHom.mapScore_zero, add_zero_self]⟩

@[simp] theorem tensor_pos : (P.tensor T Q).pos = T.tensor P.pos Q.pos := rfl
@[simp] theorem tensor_neg : (P.tensor T Q).neg = T.tensor P.neg Q.neg := rfl

theorem tensor_swap : Q.tensor T.swap P = P.tensor T Q :=
  Biscore.ext (T.swap_tensor _ _) (T.swap_tensor _ _)

variable {P Q T}

theorem Comm.tensor_of {R : Biscore N} (hp : R.Comm (P.push T.leftHom))
    (hq : R.Comm (Q.push T.rightHom)) : R.Comm (P.tensor T Q) :=
  ⟨hp.1.add hq.1, hp.2.add hq.2⟩

theorem Comm.tensor_left {R} (hp : P.Comm R) :
    (P.tensor T Q).Comm (R.push T.leftHom) :=
  Comm.symm (Comm.tensor_of (hp.symm.push _) (R.comm_leftHom T _))

theorem Comm.tensor_right {R} (hq : Q.Comm R) :
    (P.tensor T Q).Comm (R.push T.rightHom) :=
  Comm.symm (Comm.tensor_of (P.comm_leftHom T _).symm (hq.symm.push _))

theorem Comm.tensor (T : IndepPair L M N) {P' Q'} (hp : P.Comm P') (hq : Q.Comm Q') :
    (P.tensor T Q).Comm (P'.tensor T Q') :=
  Comm.tensor_of hp.tensor_left hq.tensor_right

end Biscore

end OAI.NumberTheory.Langlands
