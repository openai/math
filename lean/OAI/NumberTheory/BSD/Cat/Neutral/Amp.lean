module

public import OAI.NumberTheory.BSD.Cat.Neutral.Map
public import OAI.NumberTheory.BSD.Cat.Neutral.Tensor
public import OAI.NumberTheory.BSD.C03.Strong.Amp

/-!
# Amplification on neutrals

The comparison isos have definitionally identity fibers. For performance,
project explicitly to an expression over G (see `nG_nTensLeft`); otherwise
the kernel may attempt to compare different neutral marks.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

variable (A : AC) [A.Tensor] [A.Ntensor] (X Y : A.N.Obj)

theorem Bundle.Neutral.presNeutral_tensLeft {A : AC} [A.Tensor] [A.Ntensor]
    {B : A.Bundle} (h : B.Neutral) : B.tensLeft.PresNeutral where
  neutral {D} k := (h.tens k).viaIso (.refl (B.obj ⊗ₒ D.obj))

instance : (A.nb X).tensLeft.PresNeutral := (A.nb_neutral X).presNeutral_tensLeft

def nTensLeft : (A.nb X).tensLeft.N.NatIso X.tensLeft where
  app Y := A.ofNbIso _ _ ((A.nb X).tensLeftLink (A.nb Y)).iso
  naturality f := by
    apply A.nG.injective_map
    exact Eq.refl ((A.nG.obj X).tensLeft.map (A.nG.map f))

theorem nG_nTensLeft :
    A.nG.mapIso ((A.nTensLeft X).app Y) = .refl (A.nG.obj X ⊗ₒ A.nG.obj Y) := rfl

theorem nC_nTensLeft :
    A.nC.mapIso ((A.nTensLeft X).app Y) = .refl (A.nC.obj X ⊗ₒ A.nC.obj Y) := by
  unfold nTensLeft
  exact A.nC_mapIso_ofNbIso _

theorem Bundle.Neutral.presNeutral_tensRight {A : AC} [A.Tensor] [A.Ntensor]
    {B : A.Bundle} (h : B.Neutral) : B.tensRight.PresNeutral where
  neutral {D} k := (k.tens h).viaIso (.refl (D.obj ⊗ₒ B.obj))

instance : (A.nb X).tensRight.PresNeutral := (A.nb_neutral X).presNeutral_tensRight

def nTensRight : (A.nb X).tensRight.N.NatIso X.tensRight where
  app Y := A.ofNbIso _ _ ((A.nb X).tensRightLink (A.nb Y)).iso
  naturality f := by
    apply A.nG.injective_map
    exact Eq.refl ((A.nG.obj X).tensRight.map (A.nG.map f))

theorem nG_nTensRight :
    A.nG.mapIso ((A.nTensRight X).app Y) = .refl (A.nG.obj Y ⊗ₒ A.nG.obj X) := rfl

theorem nC_nTensRight :
    A.nC.mapIso ((A.nTensRight X).app Y) = .refl (A.nC.obj Y ⊗ₒ A.nC.obj X) := by
  unfold nTensRight
  exact A.nC_mapIso_ofNbIso _

end OAI.NumberTheory.BSD.AC
