module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Printed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gloss
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Keystone
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Meridian
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Cleared
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Law

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open _root_.Filter LatticeModifications HalfDay
open scoped AG.Concrete Concrete

variable [Zenith]

public theorem inBusiness : press.InBusiness := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [credentials, tendsto_day.eventually ActualRead.earned,
      tendsto_day.eventually OZero.ingress] with t h e b
    exact ⟨h,e,b⟩
  · intro t o v
    change Verified t at v
    exact v.credentials.orders.program o
  · intro t o v b
    change Verified t at v
    exact Wording.write o b v.credentials.dining

public theorem charge {x : Set HalfDay} (h : Approved x) :
    DeterminantCharge (Printed x) := by
  exact press.charge inBusiness keystone h

public theorem charge_glossy (a : GlossRequest) {x : Set HalfDay} (h : Approved x) :
    DeterminantCharge (Printed (x ∩ glossy a)) := by
  apply press.run inBusiness (x ∩ glossy a)
  rw [← Set.inter_assoc]
  exact keystone_rel _ (raised_noon a) _ (press.approved inBusiness h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
