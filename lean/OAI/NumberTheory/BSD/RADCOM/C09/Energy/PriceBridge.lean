module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Statement
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.PriceDefs
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Moments

/-!
# Using packet energy with a kernel price
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} (k : KernelPrice G) [k.Basic]

lemma scalingLaw_cost : ScalingLaw k.cost where
  lower hP w _ := KernelPrice.Basic.lower hP w
  rt hP w _ := KernelPrice.Basic.rt hP w
  scale hP w _ := KernelPrice.Basic.scale hP w

lemma PacketBound.regular_profile {a} (h : PacketBound a k.cost)
    (hg : G.Full) (p : Packet) : k.Regular (p.profile G) := by
  obtain ⟨_,_,he⟩ := h
  exact KernelPrice.Basic.regular (p.lsc_profile G)
    (by rw [p.mass_profile hg]; exact lt_add_of_pos_left _ zero_lt_one)
    (he p zero_lt_one).2.1

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
