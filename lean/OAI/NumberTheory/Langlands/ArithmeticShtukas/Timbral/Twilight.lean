module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Calendar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Shipment
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Allow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Dispatch

/-!
# Delivery from eligible years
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
variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)

variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}

variable (A : Badges) (z : I → Badge → ℕ)

/-- Actual tender through a terminal floor. -/
abbrev PaidOut (m : Actual B p) (w : Host.Venues x)
    (k : ActualCut x z A m) :=
  Tender.Pass (Tender.actual m.outpost (Host.floors x w)) (Host.era U x)
    A (fun j => z j.1) k

namespace Amber

variable {t U f x A z}

variable (h : t.Amber l y) (d : FairDays U f x)
    (r : Tender.Rate U f A z)
    {a : Host.Posts x} {w g₀} (ep : Host.Welcomes U f x a w g₀)

include h d r ep

omit [QLinear B.N] in
theorem harvest_ep : harvest U x A = g₀.sched.harvest A := by
  let e := Host.fst U x
  have v := ep.climate.valid (A := A) (z := fun j : Host.Ix x => z j.1)
    ⟨r.face, r.flight.reindex e⟩
  exact tendsto_nhds_unique ((h.season d r).1.comp e.tendsto) v.s.harvest

theorem arrives
    (mood : m.Warranty s l H)
    (ft : Terrain.Fits f g₀)
    {b : t.Pot x A z} (hb : t.Passes U x A z b)
    {k : ActualCut x z A m} (hk : PaidOut U x A z m w k)
    {e : I → ℝ} (wide : ∀ᶠ i in U.f, 1 ≤ e i) (pos : ∀ i, 0 < e i) :
    t.Arrives h.valid U x a (dues x z A B)
      (t.coins x g z A e pos (t.submit x A z b))
      (wages x g z A e pos k) := by
  refine (h.calendar d r).dispatch_ae h.valid mood.charter ep ft
    (.of_forall (t.submit_on x A z b))
    ((h.passes d r b).mp hb) ?_ wide pos
  rw [h.harvest_ep d r ep]
  exact (mood.passes ep.climate ft ⟨r.face, r.flight.reindex (Host.fst U x)⟩ k).mp hk

end Amber
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
