module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Pack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.PackImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Pack

/-! Accessor: packing formulas. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open _root_.CategoryTheory CategoryTheory Log P3.Vol
variable {C : Context} (P : Pool C)
local notation "Ω" => AlgebraicClosure ℚ
local notation "Sect" => LocallyConstant ArchSector ℂ

lemma has_alphaHom (x : Ω) :
    P.patchS.rational.Has P.patchS.rational
      (fun n => (P.trial n).alpha x) (alphaHom P x) := by
  exact Packed.has_alphaHom P x

lemma has_thetaHom (x : Sect) :
    P.patchS.real.Has P.patchS.real
      (fun n => (P.trial n).theta x) (thetaHom P x) := by
  exact Packed.has_thetaHom P x

lemma has_psi (V : Primary) (i : V.obj.ι) :
    (P.patchD V).real.Has P.patchS.real
      (fun n => (P.trial n).psi V i) (psi P V i) := by
  exact Packed.has_psi P V i

lemma has_psiInv (V : Primary) (i : V.obj.ι) :
    P.patchS.real.Has (P.patchD V).real
      (fun n => (P.trial n).psiInv V i) (psiInv P V i) := by
  exact Packed.has_psiInv P V i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
