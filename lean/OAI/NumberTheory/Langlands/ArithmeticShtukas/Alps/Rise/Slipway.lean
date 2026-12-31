module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.RawD.Quay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Docket

/-!
# Cuts, window, and the washed square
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

namespace Pose

variable (z : x.Pose v) (j : x.Season) (U : UFrame I) (rd : x.RawD s r)

/-- Air wall (ambient) or gear hull for packet. -/
abbrev berth (P : rd.gang) := High.air (forward z.rawF (rd.quay P).wall) (z.dome j U)

abbrev cast {P Q : rd.gang} (g : rd.Entry P Q) :
    Mor (z.berth j U rd P) (z.berth j U rd Q) :=
  (z.dome j U).plan.map _ _ fun i => ((z.probe i).film (j.level i)).sp (g i)

end Pose

namespace Season.Vase

variable (a : j.Vase s r U f D ι)

abbrev Cargo (_ : j.Vase s r U f D ι) := Sheet (x.engine s r).N D

abbrev value (p : a.Cargo) := Valuable a.old.st a.head p

def taut : Prop := ∀ ⦃p : a.Cargo⦄, a.value p → a.office.Tight a.old.st p

variable (rd : x.RawD s r) (z : x.Pose v) (p : a.Cargo)

/-- Washed window square. -/
abbrev viewSq : Sq (z.berth j U rd p.box)
    ((a.kiosk rd v).turnsIncl (z.reel j U rd) ((a.read rd z).obj p)) :=
  (z.reel j U rd).q ((a.kiosk rd v).strip p)

/-- Unwashed price (in gear). -/
abbrev ridgeLine (b) := a.office.ridgeCut a.old.st p b


abbrev launch := (a.kiosk rd v).turnsIncl (z.reel j U rd)

theorem view_square {a : j.Vase s r U f D ι} {p q : a.Cargo}
    (ha : a.taut) (hp : a.value p) (hq : a.value q)
    {f : MX (x.engine s r) p.box q.box} (hf : a.allow rd v p q f)
    {g} (b : rd.BoardsOften v j U f g) :
    (a.viewSq rd z p).Square (a.viewSq rd z q)
      (z.cast j U rd g) ((a.launch rd z).map ((a.read rd z).map p q f)) := by
  have hc : (a.kiosk rd v).License p q f :=
    ((ha hp).pass (ha hq) (rd.storage v j.L) f false hf.1 hf.2).1
  have H := hc.play (z.reel j U rd)
    (fun i => ((z.probe i).film (j.level i)).sp (g i)) (by
      filter_upwards [b] with i h
      exact ⟨g i,h.ok,rfl,h.fits⟩)
  exact H

lemma rim_raw (b) :
    ((a.kiosk rd v).strip p).q.rim b =
      (rd.quay p.box).lift (j.dome t U) (a.ridgeLine p b) := by
  refine (((a.kiosk rd v).sleeve p).rim_home b).trans ?_
  have e : ((a.kiosk rd v).sleeve p).window.rim b = a.ridgeLine p b := by
    cases b
    · exact a.office.ridge_hi a.old.st p
    · exact a.office.ridge_lo a.old.st p
  rw [e]
  let d := rd.quay p.box
  let m := j.dome t U
  let f := fun i => rd.frame v (j.level i) (p.box i)
  let q := m.plan.sq (air d.wall m) (air d.wire m) f
  let c := fun i => (a.office.pin a.old.st p i).cut b
  change q.pull (m.plan.sub _ c) = d.lift m (m.plan.sub _ c)
  erw [show q = m.plan.sq _ _ f from rfl, ULPlan.sq_pull, Depot.lift_sub]
  exact congrArg _ <| funext fun i => (rd.quay_fits v j.level p.box i).pull _

theorem view_rim (b) :
    (a.viewSq rd z p).rim b =
      (rd.quay p.box).display z.ray (z.rises j U) (a.ridgeLine p b) := by
  refine ((z.reel j U rd).rim_home ((a.kiosk rd v).strip p) b).trans ?_
  exact congrArg ((z.reel j U rd).rinse ((a.kiosk rd v).strip p)).down (a.rim_raw (v := v) rd p b)

end Season.Vase
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
