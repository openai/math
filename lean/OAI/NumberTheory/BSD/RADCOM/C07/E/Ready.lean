module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.KernelDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Phase

/-!
# Packages of phase RF properties

* `Seeded`: the base geometric/arithmetic axioms including phase separators.
* `Prefull`: also Haar laws and interpolation.
* `Ready`: also fullness of underlying RF.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} [EvalTheory]
  (F : PhaseRF W P G) (R : Rotation (W.evalBase P) G)

structure Seeded : Prop extends F.Valid where
  transport : F.Transport R
  separates : F.Separates

structure Prefull : Prop extends F.Seeded R where
  rotation_haar : R.Haar
  haar : F.Haar
  interpolates : F.Interpolates

structure Ready : Prop extends F.Prefull R where
  isRF : F.fam.IsRF P

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
