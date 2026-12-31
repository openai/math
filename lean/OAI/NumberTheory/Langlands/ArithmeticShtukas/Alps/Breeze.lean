module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Pennant

/-!
# Parallax on arbitrary ray replays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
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
open Timbral Vista

namespace Rise

open High
variable (rd : x.RawD s r) (z : x.Pose v)

end Rise

open Rise

/-- The replay geometry hypothesis. Any width, any policy. -/
structure Breeze (l : S.Scope p) (y : ℕ → S.QuakeShape) {t : Timbral m} (v : t.Valid) : Prop where
  blows {I J : Type} {U : UFrame I} {V : UFrame J} {π : V.Reindex U}
      {x : Rise l y I} {u : x.Reads} {w : (x.pre π).Reads} (a : Pennant I) :
    Policy.Replay π u w →
    ∃ (K : Type) (T : UFrame K) (C : K → Ac.{0})
      (_ : ∀ i, Abel (C i)) (_ : ∀ i, Measured (C i)) (m : Bulk T C)
      (_ : QLinear m.plan.cat),
      Nonempty (Pavilion (a.flash U (x.pose v u)) (a.glimpse π ((x.pre π).pose v w)) m)

variable {J : Type} {V : UFrame J} {π : V.Reindex U}
variable {u : x.Reads} {w : (x.pre π).Reads}
variable {rd : x.RawD s r} {a : Pennant I}
variable {d : a.Forecast rd D} {d' : (a.along π).Forecast (rd.sample π) D}

lemma Breeze.ketch (b : Breeze l y v) (h : Policy.Replay π u w)
    (e : a.Echo rd π d d') :
    Nonempty (a.Ketch rd π (a.along π) (x.pose v u) ((x.pre π).pose v w) d d') := by
  obtain ⟨_,_,_,_,_,_,_,⟨p⟩⟩ := b.blows a h
  exact ⟨e.ketch p⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
