module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Grid
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Atlas
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Code

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open C11EC AG AG.Space

variable {C : Sheet} [C.Linear KB] {V : C.Ob} {I Λ : Type}
  (g : Grid V I Λ)

def Grid.curveReturn (x : I → ℤ) (a : I → Γ) (s : Γ) : V.End :=
  g.σ (pathT a x s)

variable [Fintype I] (A : Atlas I Λ) (x : I → ℤ) (a : I → Γ) (H : Line M)

def Atlas.curveLine (w : GridBase I Λ) : Line M :=
  H + (A.L w.1).pull (path (w.2 + a) x)

lemma Atlas.curveLine_twist {H : Line M} {h} (hH : IsTwist H h) (w) :
    IsTwist (A.curveLine x a H w) (h + A.width w.1 x) :=
  hH.add ((A.isMat w.1).pull_path _ _)

def Atlas.curveCode (w : GridBase I Λ) : Submodule KB (Γ → KB) :=
  code (A.curveLine x a H w)

def Grid.curve : SectCode V Γ :=
  SectCode.model g.B (g.curveReturn x a) (A.curveCode x a H)

end OAI.NumberTheory.BSD.RADCOM.C11
