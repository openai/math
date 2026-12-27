module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RepleteProof

/-!
# Containment of a unit in the leg slot
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Pool
open Log

/-- Unit retraction for a long bead. -/
public theorem replete_of_charge (C : Context) (s : Bead.Spec)
    (h : C.R.b < s.leg.charge) : Replete C s := by
  exact Repletion.replete C s h


/-- Same, on the second layer. A byproduct; here just a supported retraction
(nonuniformly). -/
public theorem repleteH (C : Context) (s : Bead.Spec)
    (h : C.R.b < s.leg.charge) (P : Pool C) :
    ∃ (i : Raw.unit _ ⟶ (s.on C P.head).H) (r : (s.on C P.head).H ⟶ Raw.unit _),
      r.over (C.R.palette.live P.supp) ∧ i ≫ r = 𝟙 _ := by
  exact Repletion.repleteH C s h P

public theorem retract_head {C : Context} (s : Bead.Spec) (P : Pool C)
    (h : C.R.b < s.leg.charge) :
    ∃ r, (s.on C P.head).restriction ≫ r = 𝟙 _ ∧ r.over (C.R.palette.live P.supp) := by
  exact Repletion.retract_head C s h P

end BSD.P4.Pool

end OAI.NumberTheory.BirchSwinnertonDyer
