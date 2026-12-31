module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Oven
public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.TariffCard.Height
public import OAI.NumberTheory.Langlands.Meter

/-!
# Uniform erosion parameters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open LatticeModifications Clearance

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

def LatticeModifications.Clearance.TariffCard.bulletin [Probe.PricingAPI] (t : TariffCard) (D : Domain c) :=
  Sweep.publish c.totalDim (t.meter D) fun s => t.height s

namespace ArithmeticShtukas.Latitude

lemma Ordered.bulletin [Probe.PricingAPI] [Sweep.PinionAPI]
    {D : Domain c} {t : TariffCard}
    (o : Ordered D t) (pos : 0 < c.totalDim) : (t.bulletin D).Ample :=
  Sweep.publish_ample _ (o.meter pos) _

end ArithmeticShtukas.Latitude

end OAI.NumberTheory.Langlands
