module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sunday
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flyer
public import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.DayRights.Wake
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Ripe.ReadyLot

/-!
# Fueling Sundays by end postage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)

open Supply
variable [VelocityKit.{0}]
open Lander Costume
variable [QLinear B.N] {g : Foundry B S} (s : g.Shop) {H : Fleet B.rates p}
variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)

namespace DayRights
variable {t s U f x}
variable (h : t.DayRights s l y H) {w : I → ℝ} {d : Deck U}

include h
theorem can (sun : Sunshine U f x d) (u : d.Under f) :
    Agenda.Can (t.patch x).agenda d := by
  obtain ⟨z,v,-,fair⟩ := sun
  intro a s n
  have r := u.subset s n
  filter_upwards [r.race_on, fair _ (s (r.valid.first_mem n))] with i ra fi
  exact (h.amber.ripe fi.balmy).works_on ra.2

variable (fl : t.Flights h.amber.valid h.mood.polished)
include fl
variable [SprintKit]

theorem refuels (sun : Sunshine U f x d)
    (one : f.slots.card ≤ 1) (u : d.Under f)
    (wide : ∀ᶠ i in U.f, 1 ≤ w i)
    {r} (ok : (t.patch x).OK d r) :
    Refuels h.mood.plate (B.fuel S) (t.castYear s x) (t.winViews s x w) d r f
      (agendaRates x) := by
  obtain ⟨z,v,fair,fs⟩ := sun
  obtain ⟨g₀, fits, c⟩ := fair.season.limit
  obtain ⟨k⟩ := h.fuel x w r z fl
  refine ⟨1, one_pos, f, y, g₀, Finset.Subset.rfl, fits, ?_⟩
  intro D near
  have rows : ∀ᶠ i in U.f, FairEnd (d.epoch.inn i) f x z v :=
    fs _ (u.valid.first_mem u.nonempty)

  have q : Tendsto (fun ij => ij.2) (U.bind d.epoch.inn).f U.f :=
    fun _ a => d.epoch.eventually_iff.mp a
  have near' := Terrain.Season.persists (V := d.epoch.inn) (R := fun ij => fieldAt x v ij.2)
    (rows.mono fun _ a => a.season) (c.pullFamily q) D near
  filter_upwards [rows, near', d.epoch.eventually_iff.mp wide, u.valid.race, u.race_on,
      d.epoch.eventually_iff.mp ((ok.sound u.valid).and ok.tray),
      ok.checks d Finset.Subset.rfl u.nonempty] with i fi ni wi ri oi si ci
  obtain ⟨g₁, mem, gf, gc⟩ := ni
  have h' : Manifest (d.epoch.inn i) f x w r z v (d.tray i) d.tray g₁ :=
    ⟨fi,gc,gf,one,wi,ri,oi.2,si,ci⟩
  exact ⟨g₁, mem, jet v k, h'.fly k⟩


theorem sunday (sun : Sunshine U f x d)
    (one : f.slots.card ≤ 1) (u : d.Under f)
    (wide : ∀ᶠ i in U.f, 1 ≤ w i) :
    t.Sunday s U x d w := by
  have ready (i : I) : (t.castYear s x i).Ready :=
    ((t.charter (x i) h.mood.charter).key (t.issuer (x i))).shiny.toReady
  have fuel : (t.patch x).Fueled U (B.fuel S) (agendaRates x) :=
    .of_forall fun _ => rfl
  exact {
    ready := ready
    fueled := fuel
    can := h.can sun u
    lights := fun ok =>
      h.house.ignites ready u fuel ok (h.refuels fl sun one u wide ok)
    sunlit := fun ok =>
      h.cafe.breakfast ready u fuel ok (h.refuels fl sun one u wide ok) }

end DayRights
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

