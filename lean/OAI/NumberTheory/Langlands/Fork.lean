module

public import OAI.NumberTheory.Langlands.PackOn.Install
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Graph of a command on a battery and wire

Written as kernel so easy to transport; works without any category
realization.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {N : Ac} [Tensor N] (P : WireSys N)
    {E E' X Y : N}

namespace WireSys

def forkRow (t : Mor (E ⊗ₒ X) (E ⊗ₒ Y)) : Mor (E ⊗ₒ bip X Y) (E ⊗ₒ Y) :=
  (E ◁ₐ bip.fst ≫ₐ t) - E ◁ₐ bip.snd

/-- Graph on the battery. -/
def fork (t : Mor (E ⊗ₒ X) (E ⊗ₒ Y)) : P.pred (E ⊗ₒ bip X Y) :=
  P.pre (forkRow t) ⊥

theorem Emb.app_fork {P Q : WireSys N} (e : P.Emb Q) (t : Mor (E ⊗ₒ X) (E ⊗ₒ Y)) :
    e (P.fork t) = Q.fork t := by rw [fork, fork, e.app_pre, e.app_bot]

end WireSys

namespace PackOn

variable {S : Store} {B : ChartBook S} (K : PackOn B N)
  {i j k : B.Chart}

def renameCmd {m} (h : B.Sends m i j) (t : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) :
    Mor (K.bat j ⊗ₒ X) (K.bat j ⊗ₒ Y) :=
  (K.ren h).inv ▷ₐ _ ≫ₐ t ≫ₐ (K.ren h).hom ▷ₐ _

def installCmd (h : B.Split i j k) (t : Mor (K.bat j ⊗ₒ X) (K.bat j ⊗ₒ Y)) :
    Mor (K.bat k ⊗ₒ X) (K.bat k ⊗ₒ Y) :=
  (K.prepend h _).inv ≫ₐ K.bat i ◁ₐ t ≫ₐ (K.prepend h _).hom

theorem relocate_fork {m} (h : B.Sends m i j) (t : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) :
    K.relocate P h (P.fork t) = P.fork (K.renameCmd h t) := by
  let e (Z : N) := (tRight Z).iso (K.ren h)
  unfold WireSys.fork
  change P.map (e _).hom _ = _
  rw [P.toPP.map_hom, ← P.toPP.pre_seq, ← P.toPP.pre_hom_bot (e Y), ← P.toPP.pre_seq]
  congr 1
  dsimp only [e, tRight, AF.iso, WireSys.forkRow, renameCmd]
  rw [Mor.seq_sub, Mor.sub_seq]
  apply congrArg₂
  · strings
  · trans ((K.ren h).inv ≫ₐ (K.ren h).hom) ▷ₐ _ ≫ₐ K.bat j ◁ₐ bip.snd
    · strings
    rw [IsoA.inv_hom]
    strings

theorem install_fork (h : B.Split i j k) (t : Mor (K.bat j ⊗ₒ X) (K.bat j ⊗ₒ Y)) :
    K.install P h (P.fork t) = P.fork (K.installCmd h t) := by
  rw [install]
  unfold WireSys.fork
  rw [TensorPP.lcyl_pre, TensorPP.lcyl_bot, P.toPP.map_hom, ← P.toPP.pre_seq,
    ← P.toPP.pre_hom_bot (K.prepend h Y), ← P.toPP.pre_seq]
  congr 1
  simp only [installCmd, WireSys.forkRow, prepend_hom, prepend_inv]
  have e {U V} (a b : Mor U V) : K.bat i ◁ₐ (a - b) = K.bat i ◁ₐ a - K.bat i ◁ₐ b :=
    (tLeft _).map_sub a b
  rw [e, Mor.seq_sub, Mor.sub_seq]
  apply congrArg₂
  · strings
  · trans ((K.join h).inv ≫ₐ (K.join h).hom) ▷ₐ _ ≫ₐ K.bat k ◁ₐ bip.snd
    · strings
    rw [IsoA.inv_hom]
    strings

end PackOn
end OAI.NumberTheory.Langlands
