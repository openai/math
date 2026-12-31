module

public import OAI.Analysis.VectorCalculus.Matrix
public import OAI.Analysis.AsymptoticField.Vector


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

variable [Scale] {d e : ℕ}

/-- `x` represents `a`, explaining each coordinate by the scalar quotient. -/
abbrev VRep (x : RepresentativeSequence (V d))
    (a : AsymptoticVector d) : Prop := Represents (fun i => (x i).ofLp) a

/-- `x` represents `a` via its matrix entries. -/
abbrev MRep (x : RepresentativeSequence (Mat d e)) (a : AsymptoticMatrix d e) :
    Prop := Represents (fun i => matEquiv.symm (x i)) a

end AsymptoticField

end

end OAI.Analysis
