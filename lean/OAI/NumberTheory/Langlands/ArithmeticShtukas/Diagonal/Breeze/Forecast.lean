module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Spin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Rain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Echo

/-!
# Boosting from a tuned harp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

open Filter
open scoped Ac Topology

open WireSys Amplifier
variable [Wires.ExtensionKit.{0,0}]
variable [GenericKit.{0}]
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S} {M : PackOn B K}
  {P Q : WireSys K} {G H : Stock K.op S}
variable [Serre.Available.{0}] [Brew]
variable (g : Console M.op P.op G) (h : Console M.op Q.op H)
variable {b : Breeze M P} {inc : Q.Emb P} {d : ℝ} (k : Harp b inc)

local notation "sky" => air g h k

theorem forecast [G.Sound] (tune : Tuned k) {r : P.Spec Q} (hb : b.Reads r inc) :
    b.Forecast g h r inc (sky) where
  laws := {
    horizontal := horizontal g h k r
    down := air_down g h k
    short := air_short g h k tune r hb }
  long := air_long g h k tune
  move := air_move g h k
  supports := air_support g h k
  cut := read_live g h k
  trace hd t x a := air_trace g h k hd t x a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
