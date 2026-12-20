module
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.OfSky
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Room

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

namespace Room

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)

lemma stamp_kit (x) : (r.kit x).Stamp r.sky := fun _ _ => rfl

instance [r.sky.MatrixLaw] (x) : (r.kit x).OfSky :=
  ⟨G, r.sky, (inferInstanceAs r.sky.MatrixLaw), r.stamp_kit x⟩

variable [UPTheory]

lemma stamp_limit : r.limit.Stamp r.sky := fun _ _ => rfl

instance [r.sky.MatrixLaw] : r.limit.OfSky :=
  ⟨G, r.sky, (inferInstanceAs r.sky.MatrixLaw), r.stamp_limit⟩

end Room

end OAI.NumberTheory.BSD.RADCOM.C10
