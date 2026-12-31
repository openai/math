module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gilder
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Metal
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Imprint

/-! Actual assay economics from winter descriptions. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open LatticeModifications Supply Epic
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable [Wires.ExtensionKit.{0,0}]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p}
variable {H : Fleet B.rates p} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {fit : l.Quake → Prop} {P : Legend.Patch l}

open scoped Ac

lemma winter_metal [QLinear B.N] (mem : H.Member (singer d)) (eq : H.gears S.chassis = B.gears)
    (bk : d.R.Back)
    (fit' : ∀ f (g : Terrain l y), Terrain.Fits f g → ∀ s ∈ f.slots, fit (g.venue.quake s))
    (warm : H.Warming fit) (lunch : H.Lunch fit) (econ : H.Economy fit P) :
    Metal d l y P := by
  intro I U f T g z A cli ok on card
  have ne : A.Nonempty := by
    by_contra! e
    simp [e, Badges.slots] at card
  let singers (_ : I) := (singer d).vox
  have wages := lunch (D := singers) cli (fit' _ _ ok) on (fun _ => mem.has) ne
  have sky : Shed.Sky (H.gears S.chassis) (trays d T) z A U (g.sched.harvest A) := by
    refine ⟨wages.1,wages.2.1,?_⟩
    rw [show Shed.tier (trays d T) z A = _ from Shed.tier_actual (t := g) ..]
    exact wages.2.2 card
  constructor
  · exact eq ▸ sky
  · rw [← eq, show Shed.tier (trays d T) z A = _ from Shed.tier_actual (t := g) ..]
    intro e he
    have h := warm (D := singers) cli (fit' _ _ ok) on (fun _ => mem.has) ne
    exact h.win_mono (fun _ _ _ h => h.1) he
  · rw [← eq]
    intro _ σ L op W pos
    let inst := d.toPodium
    let X i := B.rep.wire (address S B.rates (A.withZoom (z i)))
    let g' i := inst.gear bk (pos i)
    let cargo i := inst.wire ((X i ⊗ₒ tUnit _).op)
    let c := Shed.cap (H.gears S.chassis) (trays d T) z A
    let s := Shed.mine (H.gears S.chassis) (trays d T) z A (fun _ => L.loc)
    let m : Shipment g' cargo c := ⟨fun i => inst.voucher bk (pos i) (X i)⟩
    suffices h : (m.crate s.store U).Fiscal L.O (L.width g A) from
      m.profit s ⟨h.wide,h.healthy,h.pay,fun a b _ _ => h.leak a b⟩
    have hs : (m.crate s.store U).Healthy := sky.healthy (fun _ => L.loc) (fun _ => Shed.actual_sound ..) m
    revert hs
    have eqstore : s.store = (Terrain.land T g z).store A (fun _ => L.loc) := by
      unfold s Shed.mine Mine.store Station.store
      rw [show Shed.moor (trays d T) z A = _ from Shed.moor_actual (t := g) ..]
      rfl
    rw [eqstore]
    exact (econ (D := singers) cli (fit' _ _ ok) on (fun _ => mem.has) ne g').fiscal m L rfl op

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
