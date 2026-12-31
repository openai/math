module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Bearings
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Mess
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Dish.Ash

/-! Stake and ash. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

lemma Fleet.stake_dist (q : Fleet) (w : Height) (d) (X : q.N)
    (h : q.D.B.rank X = 1) (s t) :
    dist (q.stake w d X s) (q.stake w d X t) = dist s t := by
  change gap (q.stake w d X s) _ + gap (q.stake w d X t) _ = gap s t + gap t s
  rw [q.gap_stake,q.gap_stake,h,mul_one,mul_one]

lemma Boat.Dish.ash_gap {q : Boat} {w : Height} (x : q.Dish w) (s) (t) :
    gap x.ash (x.feeD s) ≤ dist (x.feeD s) (x.feeA t) := by
  have h : x.ash ≤ x.feeA t ⊔ x.feeD s :=
    sup_le ((x.feeD_mono bot_le).trans le_sup_right)
      ((x.feeA_mono (.of_forall fun _ => bot_le)).trans le_sup_left)
  refine (gap_mono_left h _).trans ?_
  rw [gap_eq, sup_assoc, sup_idem, ← gap_eq, dist_comm]
  exact gap_le_rdist ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Jetstream
open scoped Ac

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
variable {a : Arena x t s U f D ι} {n : ℕ}


namespace Arena.Trail
variable (k : a.Trail)


def flagA (i : I) (P : Plate k.office.lamp)
    (u : Atom (a.engine.N i) Grade) : Sb ((k.twins i).fleet.Room (a.j.level i) u.aux u.g) :=
  ((k.twins i).fleet.plate (a.j.level i) u.aux u.g).feeA (fun j =>
    P.atom ⟨i,j⟩ ⟨u.g,(k.twins i).fleet.each u.aux j⟩ (Office.file k.engine ⟨i,j⟩ (word u)))

lemma flagA_stake (i : I) (P : Plate k.office.lamp)
    (u : Atom (a.engine.N i) Grade) :
    k.flagA i P u = (k.twins i).fleet.stake (a.j.level i) u.g u.aux (k.crestA i P u.g) := by
  let core : (k.twins i).fleet.FareA (a.j.level i) u.g :=
    fun j => P.fund ⟨i,j⟩ u.g (Office.file k.engine ⟨i,j⟩ (undeg u.g))
  refine Eq.trans ?_ ((k.twins i).fleet.priceAs_eq (a.j.level i) u.g u.aux core)
  exact congrArg ((k.twins i).fleet.plate (a.j.level i) u.aux u.g).feeA (funext fun j =>
    P.atom_eq_lcyl ⟨i,j⟩ ((k.twins i).fleet.A.socket (a.j.level i)).fit ((k.twins i).fleet.A.rich (a.j.level i))
      ((k.twins i).fleet.each u.aux j) u.g (Office.file k.engine ⟨i,j⟩ (undeg u.g)))


theorem flag_ash (i : I) (P : Plate a.office.lamp) (Q : Plate k.office.lamp)
    (u : Atom (a.engine.N i) Grade) :
    gap ((k.twins i).fleet.J (a.j.level i) u.aux u.g) (k.flag i P u) ≤ dist (k.flag i P u) (k.flagA i Q u) :=
  ((k.twins i).fleet.plate (a.j.level i) u.aux u.g).ash_gap
    (P.atom i u (Office.file a.engine i (word u)))
    (fun j => Q.atom ⟨i,j⟩ ⟨u.g,(k.twins i).fleet.each u.aux j⟩ (Office.file k.engine ⟨i,j⟩ (word u)))

theorem Bearings.tracks {k : a.Trail} (h : k.Bearings)
    {z d A μ} (live : a.old.head.live z d) (ft : Band.Foot a.old.st z A μ)
    (op : a.old.st.Open A) (u : ∀ i, Atom (a.engine.N i) Grade)
    (e : ∀ᶠ i in U.f, deg (A i) = (u i).g)
    (r : ∀ᶠ i in U.f, (a.engine.bench i).rank (u i).aux = 1) (b) :
    (a.wind μ).Dies (fun i => dist
      (k.flag i (a.office.duo.cut d b) (u i))
      (k.flagA i (k.office.duo.cut d b) (u i))) := by
  refine (h.track live ft op b).mono (fun _ => dist_nonneg) ?_
  change ∀ᶠ i in U.f, _
  filter_upwards [e,r] with i ei ri
  rw [flag_stake,flagA_stake,ei]
  exact ((k.twins i).fleet.stake_dist (a.j.level i) _ _ ri _ _).le

end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
