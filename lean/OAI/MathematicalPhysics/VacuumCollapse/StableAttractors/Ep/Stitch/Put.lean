module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonMatchEnvelope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

-- internal

/-!
# Put algebra

Elementary closure properties of `Put` (packed profile with cage support).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.Put

set_option autoImplicit false

public section

open scoped EvRW
open ER Packet Function

variable [Epoch] {p : ℋ Parcel} {f g : ℋ CMsg} {A B : ℋ ℝ}

lemma widen (h : Put p f A) (e : K.g.Dom A B) : Put p f B := /-impl-/
  ⟨h.packed.mono e, h.caged⟩

lemma nil : Put p 0 A := /-impl-/ ⟨.zero, Ev.all fun h => (h rfl).elim⟩

lemma plus (h : Put p f A) (k : Put p g A) : Put p (f+g) A := /-impl-/ by
  refine ⟨h.packed.add k.packed, ?_⟩
  evt [h.caged, k.caged] with h k
  exact (support_add _ _).trans (Set.union_subset h k)

lemma scale_real {c : ℋ ℝ} (h : Put p f A) (e : K.g.Dom c B) :
    Put p (c • f) (B*A) := /-impl-/ by
  refine ⟨h.packed.real_smul e, ?_⟩
  evt [h.caged] with h
  intro x hx
  apply h
  exact fun h0 => hx (by simp [h0])

lemma change_put {q : ℋ Parcel} (h : Put p f A)
    (ep : Ev (p = q)) (ef : Ev (f = g)) : Put q g A := /-impl-/ by
  evrw [← ep, ← ef]
  exact h

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.Put
