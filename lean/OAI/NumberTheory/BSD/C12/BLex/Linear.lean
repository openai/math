module

public import OAI.NumberTheory.BSD.C12.BLex.Defs
public import OAI.NumberTheory.BSD.Central.Arith.KLin
import OAI.NumberTheory.BSD.C03.Faithful

/-!
# Linearity for BLex
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AG

variable {S : LexChart} {A : AC} [A.Tensor]
  {K : Type} [CommRing K] [Over K S.X]

/-- Linearity for the indicated scalar action. -/
abbrev IsLinear (F : BLex S A) (k : A.KLin K) : Prop :=
  F.over.IsLinear k.C.toScalars

namespace IsLinear
variable {F : BLex S A} {k : A.KLin K}

theorem over (h : F.IsLinear k) : F.over.IsLinear k.C.toScalars := h

theorem map_smul (h : F.IsLinear k) (U V : S.Obj) (r : K) (f : U.vb ⟶ᵥ V.vb) :
    F.map U V (r • f) = k.act r (F.map U V f) :=
  AC.Bundle.Hom.ext (h.over.map_smul _ _ _ _)

theorem hom_smul (h : F.IsLinear k) {U V : VB S.X} (r : K) (f : U ⟶ᵥ V) :
    F.hom (r • f) = k.act r (F.hom f) :=
  h.map_smul (.ofVB U) (.ofVB V) r f

theorem gen (h : F.IsLinear k) : F.gen.IsLinear k.G.toScalars :=
  ⟨fun U V r f => congrArg AC.Bundle.Hom.fiber (h.map_smul U V r f)⟩

theorem of_gen (h : F.gen.IsLinear k.G.toScalars) : F.IsLinear k := by
  refine ⟨fun U V r f => ?_⟩
  have : F.map U V (r • f) = k.act r (F.map U V f) :=
    AC.Bundle.Hom.ext_fiber (h.map_smul U V r f)
  exact congrArg AC.Bundle.Hom.obj this

theorem iff_gen : F.IsLinear k ↔ F.gen.IsLinear k.G.toScalars :=
  ⟨gen, of_gen⟩

end IsLinear
end OAI.NumberTheory.BSD.BLex
