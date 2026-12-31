module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.OpenSupplyAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Charge
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Lights

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

theorem openSupplyAPI [ForestTheorem] : OpenSupplyAPI := by
  constructor
  intro K _ _ _ _ _ A p _ S T g I _ _ dye k ρ χ τ rope pos neg primary plus minus rib J
    prim chord strong pin arch ag crew sa sd sound hk inj four
  let s : Theater K p := ⟨A,S,T⟩
  let b : Band s dye := ⟨rope,primary⟩
  let a : Up s k := ⟨pos,plus⟩
  let d : Down s k := ⟨neg,minus⟩
  have ok : s.Open := ⟨prim,chord,strong,pin,arch⟩
  filter_upwards [(ok.plays (b := b) crew).cue four] with B hc
  intro _ _ z hz v t hv ht
  have encore : b.Encore ρ t :=
    ok.encore (a := a) (d := d) hk ag crew sa sd sound inj ht
  have concert : Concert b ρ v t := ⟨encore,hv⟩
  change s.g.OpenRedeems s.T (b.bench J B 0)
    (fun x => x ∈ J ∧ ∃ y ∈ J, x ≠ y ∧ s.A.b y = 1) z v t
  exact concert.redeems hc.2 hc.1 hz

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
