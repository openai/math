module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.ToV

/-! Crystalline operators for calibration. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory P4 Common.Hodge

namespace Setting

variable (s : Setting)

abbrev V := Cris (base s.p) (s.Y.obj.localRep s.p).V
abbrev Endo := Module.End ℚ_[s.p] s.V
abbrev φ : s.Endo := Cris.phi _ _
abbrev ψ (a : s.J) : s.Endo := Cris.map (base s.p) (Coeff.Hom.localV s.p a)

end Setting

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
