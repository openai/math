module
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec
public import OAI.NumberTheory.EllipticRank.XTR.Cert

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR
open NSA HX ScaleSeq
set_option synthInstance.maxSize 4096

/-- Certificate precision. -/
abbrev accuracy := QS 503000000
/-- Score box radius. -/
abbrev certRadius := Q 508000000
/-- Number of slots per lane. -/
abbrev lanes := SlackN 690000000

variable {G : Scale} {κ : HX.Sig G} {E : HX G κ}

/-- For arbitrary packet with moderate bit count, and menu with moderate log-size, a legal ray certificate
with accepted cuts. -/
def Output (P : Recipient E) : Prop :=
  ∀ (I : NSA.Obj.{0}) [HFinite I], accuracy.Mod (hcard I) →
  ∀ menu : Menu I, accuracy.Mod (hlog (HFinset.card menu + 1)) →
    ∃ (V : E.Obj) (ok : V.Sub → Prop)
      (cert : Cert V accuracy certRadius lanes menu),
      P V ok ∧ 0 < V.dim ∧
      ∀ v l t, ok ((cert.flag v l).cut t)

end OAI.NumberTheory.RankCircuits.XTR
