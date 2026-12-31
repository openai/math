module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DrySkiff.Skiff
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ballast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sounding

/-!
# Prices compress if plates compress wordwise
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
private lemma sail [Wires.ExtensionKit.{0,0}] (A : Cloud) [QLinear A.C] {d e : Vista.Width}
    (l : d ≤ e) : PIT.DrySkiff (p := A.armor.lamp e) (q := A.armor.lamp d) (A.Shallow l) where
  push f h := h.push f
  wr E h := h.wr E
  join {_ _} s {_ _} h := Cloud.Shallow.join s h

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

namespace Season

variable {k : x.Season}

abbrev PlateOf (j : x.Season) (s : g.Shop) (r : x.Forms t) :=
  Plate (M := x.engine s r) (j.lamp t)

def Silt (e : k.level ≤ j.level) (P : j.PlateOf s r) (Q : k.PlateOf s r) : Prop :=
  ∀ i A, (x.shell t i).Shallow (e i) _ (P.cut i A) (Q.cut i A)


lemma skiff (e : k.level ≤ j.level) (i) :
    DrySkiff (p := j.lamp t i) (q := k.lamp t i) ((x.shell t i).Shallow (e i)) :=
  (sail (x.shell t i) (e i)).withParams (j.lamp t i).τ _ (j.pos i)
    (k.lamp t i).τ _ (k.pos i)

lemma Silt.packet {e : k.level ≤ j.level}
    {P : j.PlateOf s r} {Q : k.PlateOf s r} (d : Silt e P Q) (i) (p) (u) :
    (x.shell t i).Shallow (e i) _ (P.packet i p u) (Q.packet i p u) :=
  (skiff e i).packet (d i) p u


namespace Vase

variable {a : j.Vase s r U f D ι} {b : k.Vase s r U f D ι}

lemma compress_sound {d d'} (s : a.Sound d) (s' : b.Sound d')
    (e : k.level ≤ j.level) {p} (v : a.value p) (v' : b.value p) (c : Bool)
    (h : ∀ i p y u, d y c i p u → ∃ u', d' y c i p u' ∧
      (x.shell t i).Shallow (e i) _ u u') :
    (Season.high t U e).Compress (rd.quay p.box).wire (a.ridgeLine p c) (b.ridgeLine p c) := by
  obtain ⟨u,hu⟩ := stitchAE (s.has v c)
  obtain ⟨u',hu'⟩ := stitchAE (hu.mono fun i => h i _ _ _)
  rw [s.exact v u hu, s'.exact v' u' (hu'.mono fun _ hi => hi.1)]
  exact High.compress_of_shallow _ _ (hu'.mono fun _ hi => hi.2)

theorem compress_silt {P Q}
    (s : a.Sound (Sounding.paid P)) (s' : b.Sound (Sounding.paid Q))
    (e : k.level ≤ j.level)
    (h : ∀ y c, Silt e (P y c) (Q y c))
    {p} (v : a.value p) (v' : b.value p) (c : Bool) :
    (Season.high t U e).Compress (rd.quay p.box).wire (a.ridgeLine p c) (b.ridgeLine p c) := by
  apply compress_sound rd s s' e v v'
  rintro i p y _ ⟨u,hu,rfl⟩
  exact ⟨_,⟨u,hu,rfl⟩,(h y c).packet i p u⟩

end Vase
end Season
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
