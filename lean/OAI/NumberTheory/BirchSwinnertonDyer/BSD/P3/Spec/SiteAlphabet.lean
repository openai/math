module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Plaza
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Scope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.GenericAlphabet

/-!
# Alphabet for a Context

This specializes `GenericAlphabet`, with the underlying site of
`BaseSite`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec

open _root_.CategoryTheory CategoryTheory Limits
open Probe
open BSDSpec Laurent SAC

abbrev alphabet (C : P4.Context) : Alphabet (plaza C) :=
  gAlphabet C.R.q.up

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
