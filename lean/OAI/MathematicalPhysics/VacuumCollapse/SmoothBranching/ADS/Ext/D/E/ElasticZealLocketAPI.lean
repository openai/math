module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCodec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session.Eligible.ElasticZealBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Bill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub

/-!
# Distributing debt on an old ray

F.D8–D9. A single-ray bill supported at the choke decomposes into
liftable families of packets over eligible sessions at the two
child nodes; each packet is packed at a title printing exactly the
stem of the parent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Kiln
open scoped Engine.ArrayFast ZoomCalc.Tablet

namespace Elastic.Zeal

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket]

def Locket [Zoom] {b : Book} (o : Office b) : Prop :=
  ∀ (d : Date b.page) (r : Ray b.page) (older : r.node.date < d),
    ∀ {f : Packet b.page}, Bill o d.val f → keep (.singleton r) f = f →
    ∀ {q : ℝ}, Price q f →
      ∃ u : Bool → Session o.a → Packet b.page,
        f = ∑ i : Bool, collected (u i) ∧
        ∀ i,
          let n := Node.kid r i d older
          Price (q - 100000000 * o.wide) (u i) ∧
          LiftsPacket (u i) ∧
          ∀ s : Session o.a,
            let p : Pod o.toJar := s.pod n
            (u i s ≠ 0 → Session.Eligible o.g n s) ∧
            Packs o p (p.stem r s.parent).word (u i s)

class LocketTheory [Charter] : Prop where
  locket [Zoom] {i z o} : Office.Honest i z o → Locket o

end Elastic.Zeal

namespace Engine.Office.Honest

export Elastic.Zeal.LocketTheory (locket)

end Engine.Office.Honest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
