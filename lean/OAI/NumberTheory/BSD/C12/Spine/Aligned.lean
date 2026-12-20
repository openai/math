module

public import OAI.NumberTheory.BSD.C12.Configure
public import OAI.NumberTheory.BSD.C12.Flags

/-!
# Instantiating alignment

Use flags along the diagonal. This concretizes the milestone,
giving the alignment that we will input to the extension theorem.
-/

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C12

public theorem Configuration.aligned [RFClosed] [DiagramAPI]
    {S : ArithSys} {E : Geo} {G : PhaseGroup} {I : Type}
    {p : C07.Payload S E G} {h : p.r.IsLawful} {s : (p.deck h).Screen I}
    (d : Configuration s) {a : ℕ} (ha : s.Goal E a) :
    Nonempty (s.Align a d.q.probes) :=
  ha _ d.q.probes_good (s.flagged_of_link d.ext.F d.setting.diag d.probe)

end OAI.NumberTheory.BSD.C12
