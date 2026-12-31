module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Calendar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Return
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Classic
import OAI.NumberTheory.Langlands.LatticeModifications.Place.BulletPass

/-!
# Arrival clearance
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

variable (A : Badges) (z : I → Badge → ℕ)

abbrev LoftBid (m : Actual B p) :=
  Bid S (fun _ : Host.Loft x => m.outpost.sys) (fun j => A.withZoom (z j.1))

abbrev LoftPays (m : Actual B p) (v) (k : LoftBid x A z m) :=
  Tender.Pass (Tender.actual m.outpost (Host.loftFloors x v))
    (Host.loft U x) A (fun j => z j.1) k

namespace Amber
variable {t U f x A z}

theorem clearance
    (h : t.Amber l y) (fair : FairDays U f x) (r : Tender.Rate U f A z)
    {v} (guest : Host.LoftStays U f x v)
    {p : t.Pot x A z} {k : LoftBid x A z m}
    (e : ∀ᶠ i in U.f, (p i).val = t.loftAt (x i) (fun j => k ⟨i,j⟩))
    (paid : LoftPays U x A z m v k) :
    t.Passes U x A z p := by
  refine (h.passes fair r _).mpr ((h.calendar fair r).clear (q := k) guest ?_ e)
  exact (Bullet.pass_iff (fun i => (realVisible m.outpost (Host.loftFloors x v) i).toSound)
    (U := Host.loft U x) (r := harvest U x A)
    ((h.season fair r).1.comp (Host.loftFst U x).tendsto) k).mp paid

end Amber
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

