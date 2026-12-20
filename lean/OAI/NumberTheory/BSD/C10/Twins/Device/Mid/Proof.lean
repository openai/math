module

public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Spec
public import OAI.NumberTheory.BSD.C03.Strong.Flatten.Row
public import OAI.NumberTheory.BSD.C12.Diag.Spec
import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Produce
import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.BadgeOps
import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.DrawOps

/-!
# Construction of the middle ledger
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10.Mid

namespace Setup

variable {G : PhaseGroup} {B D : Deck G} {z : B.Ext D}
variable {I : Type} {s : D.Screen I} (p : Setup z s.tr)

def ledger : Ledger z s where
  Draw := p.Draw
  Cert := p.Cert

theorem good [DiagramAPI] [AC.Transport.Flatten.RowAPI]
    (hr : s.rate = BareRate.base s.u) :
    p.ledger.Good where
  exists_draw := Draw.exists_draw p
  unique := Mid.Draw.unique
  exists_cert g h := p.exists_cert g h hr
  cert_blank f g := p.cert_blank g f
  draw := Cert.draw
  pressure := Draw.pressure
  upper := Draw.upper
  witness c v k := fun g => Cert.witness hr c v k g
  draw_tens a b := Draw.tens a b
  draw_copies := Draw.copies
  draw_via a := fun b c => Draw.via a b c
  cert_tens c c' k k' := by
    obtain ⟨α, hα⟩ := c
    obtain ⟨α', hα'⟩ := c'
    refine ⟨fun i => (α i).tens (α' i), fun w => ?_⟩
    rw [k.tr_tens k']
    exact ⟨(hα w).some.tens (hα' w).some⟩
  cert_copies c k κ _ := by
    obtain ⟨α, hα⟩ := c
    refine ⟨fun i => .piMap (fun _ : κ => α i), fun w => ?_⟩
    rw [k.tr_copies κ]
    exact ⟨(hα w).some.copies κ⟩

end Setup

public theorem ledgerSpec [AC.Transport.FlattenAPI] [AC.Transport.Flatten.RowAPI]
    [DiagramAPI] : LedgerSpec where
  exists_ledger {G A D I} b s hr := by
    obtain ⟨R, hR, ⟨f⟩⟩ :=
      s.tr.exists_flatten (fun _ : (_ : I) × ℕ => b.B.A) (fun _ => b.tr)
    let p : Setup b.z s.tr :=
      { Q := b.tr, isLimit := b.isLimit, diag := b.diag, R := R, isLimitR := hR, f := f }
    exact ⟨_, p.good hr⟩

end OAI.NumberTheory.BSD.C10.Mid
