module

meta import OAI.NumberTheory.Langlands.ArithmeticShtukas.PalisadeTools.FinishTyped

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hoist
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Tack.Lugpost

/-!
# Sleighing under a flat forecast
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open scoped PalisadeTools
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}

variable {k : Cabin} {ρ : k.Reindex x.cabin}
namespace Rise
open Timbral Cart Yard

abbrev Pennant.snow (a : Pennant I) (d : x.RawD s r) (D : Type) : a.Forecast d D :=
  fun _ e _ _ c => c = if e then ⊥ else ⊤

namespace Tack
variable (b : x.Tack s v ρ r)
include b
variable [JacketKit]

lemma sends_bot (a : Pennant I) (i) (u : b.rd.pk i) : b.sendCut a u ⊥ = ⊥ := by
  finish_typed ((b.courier i).spool u).dye_bot (a.width i)

lemma sends_top (a : Pennant I) (i) (u : b.rd.pk i) : b.sendCut a u ⊤ = ⊤ := by
  finish_typed ((b.courier i).spool u).dye_top (a.width i)

lemma sleigh (a : Pennant I) : b.Spinnaker a (a.snow b.rd D) (a.snow b.rd' D) := by
  rintro i _ e u _ _ rfl
  cases e
  · exact b.sends_top a i u
  · exact b.sends_bot a i u


open Season


variable {j' : (x.recore k).Season} {u : x.Reads} {w : (x.recore k).Reads}
variable {d : j.Sounding s r D} {d' : j'.Sounding s (x.paint v ρ r) D}
variable {A : j.Vase s r U f D ι} {B' : j'.Vase s (x.paint v ρ r) U f D ι}

lemma lugpost (h : A.Sound d) (k' : B'.Sound d') (a : A.Buoyant) (c : B'.Buoyant)
    (g : Nonempty (b.Lugger U j.pennant j'.pennant (x.pose v u) ((x.recore k).pose v w) d d')) (m n) :
    ∃ P : Post (b.bridge U) (A.desk b.rd v u m) (B'.desk b.rd' v w n), P.Level :=
  g.elim fun l => l.post h k' a c m n

end Tack
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
