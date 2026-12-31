module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Shore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Guild
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Bare
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp

/-! Applying the Salary Bare criterion to unary or paired width scopes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Salaire Stereo Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable {x : Years K S} {U : UFrame I} {c : Seal.Mode} {F : Face} {m : S.Records}
variable {p : x.Buttons} {s : ℕ → ℕ}

open Salaire.Bare
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

structure Shifts (k : Gear x U m F) (r : Recipe U (x.lamp m) Z) (wide : Qty → Prop) : Prop where
  staff : Hold.Staffed x U m F
  live : Tide.Live (m.station U k.face) r wide
  radial : Bear.Radial wide
  shore : DeepShore F (wide <| k.watch.width ·)
  reads : BarePlan.Reads m wide r F k.watch (x.scenery.stamp m F)

variable {k : Gear x U m F} {r : Recipe U (x.lamp m) Z} {wide : Qty → Prop}

abbrev widthGate (k : Gear x U m F) (wide : Qty → Prop) : Heading Idle F :=
  k.watch.face (fun v d => wide v ∧ d = 0) F.plainHead (fun _ => 0)

theorem Shifts.market (e : Shifts k r wide) (z : Z) : Market k r wide (widthGate k wide) z where
  price := e.live
  radial := e.radial
  pose _ h := ⟨h.1, h.2.1⟩
  sail := e.reads.sailing z
  deep := by
    obtain ⟨b,hr⟩ := e.shore
    exact ⟨fun _ => b, fun v _ s h => ⟨(hr v s h).1,(hr v s h).2,rfl⟩⟩

omit [Serre.Available] in
theorem stamped (e : Hold.Staffed x U m F) :
    (x.scenery.stamp m F).Final (m.station U F) := by
  obtain ⟨_,_,_,a⟩ := e
  exact a.scenery.final a.decks

theorem single_shifts [Bonanza] {σ : Tide.Bay F}
    (a : Tide.Primed U p s F m) (b : σ.Sound) (l : Tide.Live (m.station U F) r σ.Wide)
    (byf : BarePlan.Bounty m F σ.Wide r F) :
    Shifts (.unary (Y := F)) r σ.Wide := by
  have h : Hold.Staffed x U m F := ⟨_,_,a.age⟩
  exact ⟨h,l, bay_radial _,bay_deep b,(Bonanza.single a b l).reads byf (stamped h).1⟩

theorem pair_shifts [Bonanza] {t} {σ : Tide.Strait t}
    (a : Tide.Ready U p s t m) (b : σ.Sound) (l : Tide.Live (m.station U t.face) r σ.Wide)
    (left : BarePlan.Bounty m t.face σ.Wide r t.fx) (right : BarePlan.Bounty m t.face σ.Wide r t.fy) :
    Shifts (.unary (Y := t.face)) r σ.Wide := by
  have h : Hold.Staffed x U m t.face := ⟨_,_,a.xy.age⟩
  exact ⟨h,l, strait_radial _,strait_deep b,(Bonanza.pair a b l).reads_final left right (stamped h)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
