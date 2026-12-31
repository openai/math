module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maestro
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Warm
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Split
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Separate
import OAI.NumberTheory.Langlands.Rack.TransferClosure

/-!
# Virtuoso
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands
open Virtuoso Cyc

public theorem Maestro.proved : Maestro := by
  have : Rack.NatTransferWorks.{0,0} := Rack.natTransferWorks
  refine ⟨fun L c tr hr lifts hf => ?_⟩
  rename_i f s
  obtain ⟨g,hl,hr⟩ := hr
  have k : f.Fingered :=
    ⟨lifts,L.faithful,fun hg x z t => congrArg (genRed t) (c.spin z.property _ hg x)⟩
  exact {
    toFingered := k
    tables := fun _ z => tables L c.law z
    split := fun _ => split L tr
    warm := warm L hl hr
    separates := separates L c tr hf
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas
