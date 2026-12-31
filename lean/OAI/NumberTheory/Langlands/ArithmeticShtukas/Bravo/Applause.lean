module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bravo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maestro

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bravo

open CategoryTheory.Langlands

open EN ArithmeticIntersections Arith FundamentalCurve LatticeModifications

variable [GenericKit.{0}]
variable [HaveSys] {B : Base} [LengthComplete B.R.G] [B.R.NeutralTensor] {T : Tower B}
  {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

theorem virtuoso [Maestro] [Wires.ExtensionKit.{0,0}]
    {A : Cloud} [A.Central] {G : TFun B.R.N A.N} {F : TFun A.N (FB C)}
    {d : Donor T.K} {f : Festival B P R} {t a m e v}
    (h : Bravo d f (G.seq F) t a m e v) (L : Low.Dock A F) :
    a.Virtuoso L := by
  obtain ⟨g,hg⟩ := h.mixer.some_watch
  exact Maestro.make L h.chorus h.transverse ⟨g,h.mixer.on hg,h.refrain hg⟩ h.onto h.faithful

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bravo
