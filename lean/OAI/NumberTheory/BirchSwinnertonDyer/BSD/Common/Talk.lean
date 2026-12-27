module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Roots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiRoot

/-!
# Talking through roots

`Br.talk` is a handy concrete invariant for a function $G×G → ℤ/N$,
given a choice of orientation of the roots. This is `pulse` after
exponentiating.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace muRep

variable {K : Type} [Field K] (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)
  (N : ℕ) [NeZero N]

/-- Positive orientation via a chosen embedding of Qbar. -/
def orient : ZMod N ≃+ muRep K N := bettiRootIsoOver e N

lemma val_orient (x) : val (orient e N x) = e (bettiRoot N) ^ x.val :=
  bettiRootIsoOver_val ..

lemma val_orient_int (k : ℤ) : val (orient e N k) = e (bettiRoot N) ^ k :=
  bettiRootIsoOver_int ..


lemma val_orient_nat (k : ℕ) : val (orient e N k) = e (bettiRoot N) ^ k := by
  simpa only [Int.cast_natCast, zpow_natCast] using val_orient_int e N k

lemma val_orient_mul (x y) : val (orient e N (x*y)) = val (orient e N y) ^ x.val :=
  bettiRootIsoOver_mul ..

lemma ρ_orient [CharZero K] (g : GalAbs K) (x) :
    (muRep K N).ρ g (orient e N x) = orient e N ((cycMod K N g).val * x) :=
  ext ((bettiRootIsoOver_cyc ..).symm)

lemma val_orient_cast (M d : ℕ) [NeZero M] (h : N*d = M)
    (w : N ∣ M) (x : ZMod M) :
    val (orient e N (ZMod.castHom w (ZMod N) x)) =
      val (orient e M x) ^ d := by
  subst M
  let : NeZero d := ⟨right_ne_zero_of_mul (NeZero.ne (N*d))⟩
  exact bettiRootIsoOver_reduce ..

end muRep

namespace Br

variable {K : Type} [NontriviallyNormedField K]
  (e : AlgebraicClosure ℚ →+* AlgebraicClosure K) (N : ℕ) [NeZero N]
local notation "G" => GalAbs K

def talk : (G → G → ZMod N) →+ QModZ where
  toFun z := pulse K (fun g h => muRep.toUnits K N (muRep.orient e N (z g h)))
  map_zero' := by simp; exact map_zero _
  map_add' z z' := by simp only [Pi.add_apply, map_add]; exact map_add _ _ _

lemma talk_apply (z) :
    talk e N z = pulse K (fun g h => muRep.toUnits K N (muRep.orient e N (z g h))) := by rfl


lemma talk_cast (M d : ℕ) [NeZero M] (h : N*d = M) (w : N ∣ M) (z : G → G → ZMod M) :
    talk e N (fun g h => ZMod.castHom w (ZMod N) (z g h)) = d • talk e M z := by
  rw [talk_apply, talk_apply, ← map_nsmul]
  refine congrArg (pulse _) ?_
  funext g t
  apply unitsRep.ext
  rw [Pi.smul_apply, Pi.smul_apply, unitsRep.val_nsmul, muRep.val_toUnits, muRep.val_toUnits]
  exact muRep.val_orient_cast _ _ _ _ h w _

lemma nsmul_talk (z) : N • talk e N z = 0 := by
  have h : N • z = 0 := by funext g t; simp [nsmul_eq_mul]
  rw [← map_nsmul, h, map_zero]

lemma talk_d [CharZero K] (c : GalAbs K → ZMod N) (hc : IsLocallyConstant c) :
    talk e N (fun g h => (cycMod K N g).val * c h - c (g*h) + c g) = 0 := by
  rw [talk_apply]
  refine Eq.trans (congrArg (pulse K) ?_) (pulse_d
    (fun g => muRep.toUnits K N (muRep.orient e N (c g)))
    (hc.comp (fun a => muRep.toUnits K N (muRep.orient e N a))).continuous)
  funext g h
  rw [map_add, map_sub, map_add, map_sub, ← muRep.ρ_orient]
  rfl


lemma talk_congr [CharZero K] (z z') (c : GalAbs K → ZMod N)
    (hc : IsLocallyConstant c)
    (h : ∀ g h, z g h - z' g h = (cycMod K N g).val * c h - c (g*h) + c g) :
    talk e N z = talk e N z' := by
  rw [← sub_eq_zero, ← map_sub]
  exact Eq.trans (congrArg (talk e N) (funext fun g => funext (h g))) (talk_d e N c hc)

end Br
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
