module
public import OAI.NumberTheory.EllipticRank.Low.Stockroom
public import OAI.NumberTheory.EllipticRank.Low.Shards

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

scoped instance : Sized a.b.cold a.b.t := a.b.pale.size
scoped instance : a.b.s.spool.Ready a.b.t := a.b.pale.ready

theorem hit_den : a.b.pale.Hit z.den (⊥ : a.sheets.C.Zone a.tinwire) := by
  have c := a.contained le_rfl a.den_le
  have e : a.b.pale.echo z.den (a := a.tinwire) = ⊥ :=
    Film.byFrame fun _ => (a.b.frame_white c _).trans a.d_eq.symm
  exact ⟨c,by rw [e]; exact Screens.bot⟩

abbrev high (x : ℝˢ) : Band a.b.pale.H (core a.tinwire) :=
  ⟨z.v x,z.den,z.den_le x⟩

abbrev lowBand (x : ℝˢ) : Band a.b.pale.L a.tinwire :=
  ⟨a.sheets.v x,⊥,bot_le⟩

theorem pale (x) : a.b.pale.Lit (a.high x) (a.lowBand x) :=
  ⟨a.hit_v x,a.hit_den⟩

abbrev gate (x) : Portal a.b.tune (z.V x) (a.sheets.V x) := (a.pale x).gate

section
variable {x y : ℝˢ} (F : z.V x ⟶ₕ z.V y)

theorem fresh_graph (k : a.swift a.grant F.graph.zone) :
    a.b.Fresh (w := a.pairwire) F.graph.zone :=
  ⟨((a.pale x).prod (a.pale y)).has F.graph,k⟩

def carry (k : a.swift a.grant F.graph.zone) : a.sheets.V x ⟶ₕ a.sheets.V y :=
  (a.pale x).restore (a.pale y) F _ (a.b.hit_ice (a.fresh_graph F k))

theorem maps_carry (k : a.swift a.grant F.graph.zone) :
    (a.gate x).Maps (a.gate y) F (a.carry F k) :=
  (a.pale x).maps_restore (a.pale y) F _ _

end

@[legal] theorem legal_carry : Legal (@carry z r a) := by
  legal_intro I x hx y hy F hF k hk
  change Plot (fun i => a.b.ice _ (a.fresh_graph (F i) (k i)))
  legal

end Ask
