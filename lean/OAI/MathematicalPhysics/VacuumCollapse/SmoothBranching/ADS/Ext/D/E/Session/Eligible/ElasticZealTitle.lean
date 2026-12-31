module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealFunding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnClaspPacket

/-!
# Eligibility yields packet titles

For compact transmission we work on sessions. Here the fees and
eligibility conditions guarantee access to packet operations in
the fresh transaction, and at its parent's ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session.Eligible

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Place Engine.Aurora Engine.Kiln

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {h : Jar b} {s : Session h.a} {n : Node b.page}
variable (hs : s.Eligible h.g n)
include hs

theorem right (hp : 0 < n.date.val) (hk : n.kind = .loom ∨ n.kind = .pair) :
    (s.pod (h := h) n).Right :=
  ⟨hp, hk, hs.works, hs.booked, hs.ap, s.int_cash, hs.cash⟩

variable [Wire] {r : Ray b.page}

theorem title_parent (hp : 0 < n.date.val) (hf : 0 < b.f) {arm}
    (hr : n.prev? = some (r, arm)) :
    (s.pod (h := h) n).Title r s.parent :=
  have pr := hs.fits.pair hr
  ⟨.inr ⟨_, hr⟩, pr.2, pr.1, hs.parent,
    Age.cash_old (Node.wage_valid hp) hf hs.parent (Node.prior_lt hr)⟩

theorem title_cap (hp : 0 < n.date.val) (hk : n.kind = .loom ∨ n.kind = .pair)
    (hf : 0 < b.f) (low : Low (b.i 2) b.cashUnit)
    (t : Tags b) (hr : r.node = n) :
    (s.pod (h := h) n).Title r (r.cap (s.pay n t)) := by
  refine ⟨.inl hr, r.visible _, s.cap_pay_ne t hr, ?_, ?_⟩
  · exact (hs.budget hp hf low ⟨rfl,hk⟩ t).cap r
  · have he (x : Chit b.page K) : r.put (r.cap x) = r.put x := by
      funext q
      rw [Ray.put_apply, Ray.put_apply, (r.visible x).eq]
    rw [he]
    exact hs.bill_pay hp hf t hr

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session.Eligible
