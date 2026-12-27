module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header.HeaderLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.RestrictionAccess

/-!
# Input at the double slot
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Bead.Hook
open P2 SharedCat
open Log Common.Hodge
variable {C : Context} (B : Bead C) (p : Nat.Primes)

private theorem vp (C : Context) (s : Spec) :
    restrictionVP C s 2 ≫ (family C s).short 1 = restrictionVP C s 1 := by
  have h : (tray C s 1 2).π ≫ shortSheaf C s 1 = (tray C s 1).π := QSlot.π_res ..
  rw [restriction_access,restriction_access]
  unfold RestrictionImpl.restrictionVP
  rw [← (hub_short C s 1).send, ← RepBy.send_comp]
  unfold restrictionDesk shortDesk
  erw [← NatTrans.comp_app, ← Γmap_comp, h]

public theorem restriction_short :
    B.restriction 2 ≫ B.shortS = B.restriction := by
  change B.peek.map (restrictionVP C B.toSpec 2) ≫
    B.peek.map ((family C B.toSpec).short 1) = _
  rw [← B.peek.map_comp, vp]
  rfl

public theorem exists_layer_over :
    ∃ e : B.S.finite p ≅ B.H.finite p,
      e.inv.over ((C.R.paletteFPlus p).live B.support) ∧
      (B.jet p 2 (GJet.t p 2)).coeHom =
        B.shortS.finite p ≫ e.hom ≫ B.incH.finite p := by
  -- Same as Result.exists_layer; retain finitary support information too.
  obtain ⟨i,he⟩ := B.header.layer_iso p
  rw [B.jet_eq]
  exact ⟨(B.indexEval p).mapIso i,
    (i.inv.shows
      (WX.beadVP_concrete _ B.header.b.light B.header.x B.header.s 1 1 _ _)
      (B.header.concrete _ _)).over B.x,
    congrArg (B.indexEval p).map he⟩

end BSD.P4.Bead.Hook

end OAI.NumberTheory.BirchSwinnertonDyer
