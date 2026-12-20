module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower
public import OAI.NumberTheory.BSD.RADCOM.Cat.ScalarReps

/-!
# Scalar extensions in ultraproducts

Compatibility of a linear structure on the target of a cone with
representatives for the extension field.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.ScalarReps
open Sheet

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

structure Compatible (R : ScalarReps U k K) (F : (UP U C).Map D)
    [∀ i, (C i).Linear k] [D.Linear K] : Prop where
  sca (l : F.UPLink) (a : K) :
    l.Arr l (fun i => (l.src i).sca (R.rep a i)) (l.tgt.sca a)

end OAI.NumberTheory.BSD.RADCOM.ScalarReps
