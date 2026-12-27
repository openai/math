module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.SiteAlphabet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bpi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.GenericBoard

/-!
# Specialize GenericBoard to a Context
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSD.P4.Spec

open Ports

open P3.Spec P3.Vol Probe RAb

variable (C : Context)
  {k : Type} [RCLike k]

variable {ι : Type*} {u v : ι → ℝ}

variable (k) in
abbrev board : Board (alphabet C) k := gBoard C.R.q.up k

abbrev chamber : Chamber (alphabet C) := gChamber C.R.q.up

theorem weigh_iff {X Y : ι → Ban k C.R.sat} {f : ∀ i, X i ⟶ Y i} :
    (board C k).Weigh u v f ↔ Weight u v f := gWeigh_iff C.R.q.up

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
