module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg.InnerPact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DialBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastSeq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Bloom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Row
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg.SkyCut

/-!
# Procuring the persistent singularity and the comparison sample

Cf. ADk1–2. Here we separate out the issue of securing
* an insertable singular core, ready for perturbation and subsequent
  comparison of its fold data to that of the sample;
* observable guarantees for all its uses, with common firmware,
  target script, parameters;
* the asymptotically flat sample (with exact static end and quiet cap),
  with an actual realization certifying the final cut;
* a match at seed data level (see `HasDiary`).

This is the payoff of an additional instance of the Flat argument:
we use the calibration result, then the preparation of the
singular chambers for launches on just an inner disk (allowing
a small cosmological constant as well), and a full run through
to null infinity for unperturbed launches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star

set_option autoImplicit false
@[expose] public section

/-- Can provide samples for all the scripts for this firmware. -/
def Issues [CoreKit] (k : ℕ) (fw : Firmware) : Prop :=
  fw.Valid ∧ ∀ s : Script, fw.Allows s → FastSeq s.a → FastSeq s.b →
    ∃ (row : Row) (w : Obs.Dials),
      row.Valid k ∧ row.leg.HasCut ∧ row.leg.HasDiary (k + 50000) fw s w ∧
      ∀ c, row.reply c → Performs fw s w c

class API [CoreKit] : Prop where
  issue : ∀ k, 100 ≤ k → DialBand (Issues k)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star
