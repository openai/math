module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer.Scroll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares.Load
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter

/-! D and actual photos on the EP station, through a spun orbit. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

namespace Ember

open Timbral DayRights

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}


open Flares Yard
open Lander Dust
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}

/- PARAMETERS -/
variable (R : t.DayRights s l y H)
variable {w : I → ℝ} (W : Covers x d w)
variable (h : x.Status t f d r) (k : x.PageOK m e d n)

abbrev Covers.height (i : I) : Height := ⟨w i, W.pos i⟩

/-- D chart before washing. -/
abbrev preprint (s : g.Shop) (i : I) :=
  (t.issuer (x.host i)).photograph s (r i) (W.height i) (h.tray i)

def negative (e : Bool) (o : x.Orbit) (i : I) :
    Layout (g.mill (d.tray i)) (loftPort m x.cabin (W.height i)) :=
  (wirePack x.cabin (W.height i) t R.amber.valid (x.isle i).v.a (x.turns e o i)).layout
    (fun _ => preprint W h s i)

abbrev copy (i : I) (j : x.cabin.J) :=
  (m.issuer R.mood.polished).photograph s (n ⟨i,j⟩) (W.height i)
    ((k.tray _).trans (h.toArea.tray ⟨i,j⟩).symm)

omit [VelocityKit] in
/-- Post agrees with the lens tint. -/
lemma post_spread (v : t.Valid) (a : Display.Band (chart p)) (c : Cabin) (z : a.Ends c.J)
    (w : Height) (X : static m c) (u : Sb ((t.actor a c).op.W.aperture w X)) :
    (loft m c).spread w X (wash c w t v a z X u) =
      (t.post v a c z).wash.s.sp ((t.actor a c).op.spread w X u) := by
  unfold post
  rw [(t.back a).sight_id]
  exact (washRaw c t v a z).spread_tintWash u

abbrev Crated (m : Actual B p) := ∀ c w, Packs m c w

variable (P : Crated m)

def positive (i : I) : Layout (g.mill (d.tray i)) (loftPort m x.cabin (W.height i)) :=
  (P x.cabin _).pack.layout (copy R W h k i)


lemma price (o : x.Orbit) (i : I) {a : Badges} (g₀ : a ⊆ (d.tray i).badges) :
    dist ((negative R W h e o i).base a) ((positive R W h k P i).base a) * w i =
      cost R W r e n o i a := by
  let X := spool m x.cabin ((g.mill (d.tray i)).b.v a)
  refine (Cloud.dist_spread (A := loft m x.cabin) (w := W.height i) (X := X) _ _).symm.trans ?_
  refine congrArg₂ dist ?_ ?_
  · refine (post_spread R.amber.valid _ _ (x.turns e o i) (W.height i) X
      ((preprint W h s i).base a)).trans ?_
    exact congrArg (t.post R.amber.valid _ _ (x.turns e o i)).wash.s.sp
      ((t.issuer (x.host i)).negative (W.height i)
        (t.charter _ R.mood.charter) (h.tray i) (h.sound i) g₀)
  · refine (spread_load m x.cabin (W.height i) X
      (fun j => (copy R W h k i j).base a)).trans ?_
    refine congrArg (Showroom.sendSub m.A x.cabin.V (w i) X) (funext fun j => ?_)
    exact (m.issuer R.mood.polished).negative (W.height i)
      R.mood.charter _ (k.sound ⟨i,j⟩) g₀

end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
