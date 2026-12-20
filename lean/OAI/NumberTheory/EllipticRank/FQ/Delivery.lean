module
public import OAI.NumberTheory.EllipticRank.FQ.Plant
public import OAI.NumberTheory.EllipticRank.FQ.Chute
public import OAI.NumberTheory.EllipticRank.Low.Compiler

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096

/-- Full output. -/
structure Yield (z : Input) extends Plant z where
  compiler : Low.Pairing C H (@red) (@ht)
  budget : compiler.cold.A = z.A

/-- Factory, with compatibility across precisions. -/
structure Delivery where
  gives (z) : Yield z
  chute {z} (r : Zoom z) : Chute r (gives z).toMill (gives r.high).toMill
