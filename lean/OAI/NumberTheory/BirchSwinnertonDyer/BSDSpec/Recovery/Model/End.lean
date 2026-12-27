module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Decoder
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Search
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Read.Check
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Tester
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Tally
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Tally.Counter
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Good
import OAI.NumberTheory.BirchSwinnertonDyer.Separation
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Recover
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget

/-! ## Assembly of the one-count result -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model

public theorem assembly : FromCounts := by
  obtain ⟨L⟩ := Read.nonempty_ledger
  obtain ⟨C⟩ := Search.nonempty_catalog L
  obtain ⟨t⟩ := nonempty_tally
  obtain ⟨c⟩ := t.counter
  obtain ⟨r⟩ := nonempty_tester
  have tr (T : Target) (p) : toTrace (row (T.P p)) 1 = T.t p 1 := T.toTrace_row p 1
  let listener := traceListener (fun l => toTrace l 1) tr (by fun_prop) Target.isogenous_of_t
  let s : Search := ⟨C,c,r,Target.P_congr,fun T U h =>
    T.isogenous_of_t U (h.mono fun p h hp => by rw [← tr, ← tr, h hp])⟩
  refine ⟨?_, point_counts, separation, sharpness, ⟨_,s.settles separation listener⟩,
    fun d => d.preview Probe.recover⟩
  intro T
  obtain ⟨a,N,_,e⟩ := L.complete T
  exact ⟨modelAt a,e.shows⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
