module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Badge

/-! # Wick on a shell -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel

open Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M}

structure Isle (s : Stage σ S) [QLinear s.D.C] where
  script : Script
  seed : S.Region
  V : Duration → Vessel s script

abbrev Isle.yard (o : Isle s) (g : Game M) : Yard s where
  g := o.script
  seed := o.seed
  V := o.V
  p := g.course

variable {o : Isle s}
  {L : Lock (o.yard g)} {m : L.Officers} {h : Shell g L.years L.U m}


namespace Shell

namespace Cameo
variable (c : h.Cameo)

abbrev pilot : Pilot m := ⟨_, c.live⟩

abbrev sight : Sight m := ⟨c.pilot, c.wire, c.target, c.view⟩

def Bright (u : (L.pier m).Rate) (q : Sirocco) (P : K) :=
  c.Lit ∧ c.sight.Storm q P u
end Cameo

variable (h)

inductive Accept : Sight m → Prop where
  | cameo (c : h.Cameo) : c.OK → c.Lit → Accept c.sight

def Wick (u : (L.pier m).Rate) (q : Sirocco) (P : K) :=
  ∃ c : h.Cameo, c.OK ∧ c.Bright u q P

end Shell
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
