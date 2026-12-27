module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Mat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Skylight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameGrid

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)


abbrev phaseActs : PhaseActions p S.n S.mat := R.phaseActions 0 p S.n S.B

theorem mat_box_reg (i : I) (L : List I) (h : (i :: L).Nodup) (k) :
    QSlot.Reg (QSlot S.mat (S.unet.box L k)) (S.unet.c i) := by
    apply QSlot.Regular.head
    refine (S.fplus.frame S.B).gates_regular (S.fplus.isSheaf S.B) ?_ h
    have g (j : I) r : Gate Twist.rectangleHom j (expPin (S := Seam) p j r) :=
      ⟨⟨RefinedPole.exponent p r, map_nonneg _ r.2⟩, rfl⟩
    refine .cons (g _ _) ?_
    clear h
    induction L with
    | nil => exact .nil
    | cons j L ih =>
      refine .cons ?_ ih
      change Gate Twist.rectangleHom j (k j • S.unet.c j)
      rw [nsmul_unet_c]
      exact g _ _

@[expose] def scalar : Skylight S.unet S.mat where
  op := S.phaseActs.act
  dur := S.phaseActs.duration_z
  joint := S.phaseActs.act_comm
  box := S.mat_box_reg

theorem scalar_op (i) : S.scalar.op i = S.phaseActs.act i := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
