module
public import OAI.NumberTheory.EllipticRank.XTR.Output

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq HX
set_option synthInstance.maxSize 4096

abbrev precision := QS 502900000

/-- Input bit set and recoding menu. -/
structure Concert where
  I : NSA.Obj.{0}
  [finite : HFinite I]
  size : precision.Mod (hcard I)
  menu : Menu I
  bound : precision.Mod (hlog (HFinset.card menu + 1))

attribute [instance] Concert.finite

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}

/-- The desired flagged certificate (part of an album). -/
abbrev Concert.Book (p : Concert) (V : C.Obj) :=
  Cert V precision certRadius lanes p.menu

end OAI.NumberTheory.RankCircuits.XTR
