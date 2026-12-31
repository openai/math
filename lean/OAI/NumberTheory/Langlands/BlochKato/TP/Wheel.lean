module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Prints
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Zmat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes.SpokesMore
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp

/-!
# Coefficient wheels and displayed matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

namespace Studio

namespace Warp.Spokes

open Fabric

variable {X Y Z : Warp R D} {ι : Type} [Fintype ι]
  (s : X.Spokes Y ι) (t : X.Spokes Z ι)

def gauge (K) : Z.CoOp Y K 0 where
  op n := (s.sp n).gauge (t.sp n) K
  down {m n} h := by
    apply (s.sp m).ext_pr
    intro i
    rw [← s.down h, ← t.down h, ← Op.putL_assoc, Fabric.Spokes.pr_repeatOp,
      Op.putR_zeroFee, Op.putL_assoc, Fabric.Spokes.pr_gauge,
      ← Op.put_assoc, Fabric.Spokes.pr_gauge, Op.putR_zeroFee,
      Fabric.Spokes.pr_repeatOp, Op.putR_zeroFee]

theorem gauge_op (K n) :
    (s.gauge t K).op n = (s.sp n).gauge (t.sp n) K := rfl

end Warp.Spokes

def Spools.wheel (S : Spools R D) (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I] :
    (S.warp p).Spokes (S.warps p I) I where
  sp n := S.spokes (digit p n) I
  down h K := (S.spokes_repeat (digits.down p I h) (digit.down p h) (fun _ _ => rfl) K).symm

end Studio

namespace ENV.Prints

open Studio Fabric Spools

variable {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [Fintype J]
  {m : ℕ} {Z : Matrix I J ℤ} {M : Matrix I J ℤ_[p]} (h : Prints m Z M)

include h

theorem mat (x i) :
    digits.mat m M x i = ∑ j, Z i j • x j :=
  Finset.sum_congr rfl fun j _ => by rw [zsmul_eq_mul, ← h i j]; rfl

theorem mat_entry [DecidableEq J] (i j) :
    (projection (digit p m) I i).comp ((digits.mat m M).comp (injection (digit p m) J j)) =
      Z i j • AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
  change digits.mat m M (Pi.single j x) i = _
  simp [h.mat, Pi.single_apply]

theorem op [DecidableEq I] [DecidableEq J] (S : Spools R D) (K) :
    S.op (digits.mat m M) K =
      (S.spokes (digit p m) I).zmat (S.spokes (digit p m) J) K Z := by
  apply (S.spokes (digit p m) I).ext_entry (S.spokes (digit p m) J)
  intro i j
  rw [Spokes.entry_zmat, S.spokes_entry, h.mat_entry, S.op_zsmul, S.op_id]

end ENV.Prints
end OAI.NumberTheory.Langlands.BlochKato.TP
