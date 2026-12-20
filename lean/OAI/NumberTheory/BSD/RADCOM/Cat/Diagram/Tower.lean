module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Linear
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Rack

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {C : Sheet} [C.Ab] [C.Linear K] [C.Linear L] [C.Tower K L]
    {N : Net} {P : C.Table N → Prop}

instance (R : Rack P) : R.cat.Tower K L where
  sca X a := R.faithful (by constructor <;> simp) fun i => by
    rw [pt_sca, pt_sca, Tower.sca]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Rack
