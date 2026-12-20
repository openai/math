module
public import OAI.NumberTheory.EllipticRank.Desk.Curtain
public import OAI.NumberTheory.EllipticRank.Desk.Threshold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux

variable {c : Quote}

def velvetClose (h : z.H.Client c) : z.DressH (z.H.closeUp c) :=
  Dress.move ( (z.velvetVx (h.live.mu.pass z.upper.stage (by trop [h.live.offstage.ports]))).copair
    (z.velvetVx (z.H.pass_cursor (by trop) (z.upper.cuff_width h) z.upper.stage
      (show c.s.mu + z.H.cuff c ≤ₐ[_] _ from by unfold Params.cuff; trop)))) rfl

def velvetCol (h : z.H.Client c) {f : z.H.Cart} (hf : z.H.Filled c f) (i : Quota) :
    z.DressH ((z.H.br c.s (f i)).comp (z.H.ev c.s c.x)) :=
  (z.velvetBr h.live ((hf i).cheap h (h.wide rfl).2)).comp
    (z.velvetEv h.live.offstage (h.wide rfl).1.width)

@[legal] theorem legal_velvetClose : Legal (@velvetClose z) := by unfold velvetClose; legal

@[legal] theorem legal_velvetCol : Legal (@velvetCol z) := by unfold velvetCol; legal

def velvetIssue (h : z.H.Client c) {f : z.H.Cart} (hf : z.H.Filled c f) :
    z.DressH (z.H.issueCols c f) :=
  Dress.move ((Dress.copi (z.velvet h.live.mu) (z.velvetCol h hf)).neg.copair
    (z.velvetEv h.live.offstage (h.wide rfl).2.width)) rfl

/-- Composed paint evidence for tubes. -/
def velvetTube (h : z.H.Client c) {f : z.H.Cart} (hf : z.H.Filled c f) :
    z.DressH (z.upper.tube c f) :=
  Dress.move (z.velvetUnsay.comp ((z.velvetClose h).comp ((z.velvetIssue h hf).twin
    (Dress.id (z.velvet (z.upper.cuff_width h)))))) rfl

@[legal] theorem legal_velvetIssue : Legal (@velvetIssue z) := by unfold velvetIssue; legal

@[legal] theorem legal_velvetTube : Legal (@velvetTube z) := by unfold velvetTube; legal

def robe (j : z.Tests) : z.DressH (z.ask.tube j) :=
  Dress.move (z.velvetTube (z.upstairs (z.client j)) (z.filled j)) rfl

@[legal] theorem legal_robe : Legal z.robe := by unfold robe; legal

lemma dressed : z.Dressed where
  plain_V :=
    let d := z.velvet z.one
    ⟨⟨_,d.1.prop⟩,⟨_,d.2.prop⟩⟩
  plain_den := ⟨fun j => (z.robe j).src.2.val, by legal, fun j => (z.robe j).src.2.prop⟩
  plain_guard := ⟨fun i => (z.velvetAlarm i).map.val, by legal, fun i => (z.velvetAlarm i).map.prop⟩
  plain_tube := ⟨fun j => (z.robe j).map.val, by legal, fun j => (z.robe j).map.prop⟩

/-- Completes the request validity check. -/
lemma valid_ask : z.ask.Valid z.pool := z.valid z.dressed

end Roost
end OAI.NumberTheory.EllipticRank.Desk
