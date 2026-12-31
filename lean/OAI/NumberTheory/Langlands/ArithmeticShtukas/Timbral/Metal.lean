module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Carat

/-! Sufficient socioeconomic input on Actual eras. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
open Capsule
open Ordinary
open Epic

variable {I : Type} (U : UFrame I) (P : Legend.Patch l) (T : I → Terrain l y)
    (g : Terrain l y) (z : I → Badge → ℕ) (A : Badges)

abbrev trays (d : Place.Actual B p) (T : I → Terrain l y) := fun i => ground d (T i)

local notation "xcap" => Shed.cap B.gears (trays d T) z A
local notation "xtier" => Shed.tier (trays d T) z A

structure Endurance : Prop where
  sky : Shed.Sky B.gears (trays d T) z A U (g.sched.harvest A)
  win (e) : (∀ i, 1 ≤ e i) → (xcap).WinLower U xtier (g.sched.harvest A) e
  profit [U.CI] {σ : Type} {L : Legend l y A.slots σ} (op : P.OpenAt L g.venue)
      (H) (pos : ∀ i, 0 < H i) :
    (Shed.mine B.gears (trays d T) z A (fun _ => L.loc)).Profit U H L.O (L.width g A)

def Metal (d : Place.Actual B p) (l : S.Scope p) (y : ℕ → S.QuakeShape)
    (P : Legend.Patch l) : Prop :=
  ∀ {I : Type} {U : UFrame I} {f} {T : I → Terrain l y} {g z A},
    Terrain.Climate U f T g → Terrain.Fits f g → Terrain.On U f A z → A.slots.card = 1 →
    Endurance (d := d) U P T g z A

namespace Metal

variable {U P} (h : Metal d l y P) (v : t.Voyage l y U)
include h

lemma endure {z w g} (host : v.Hosts z w g) :
    Endurance (d := d) v.era P (v.floors w) g v.up v.A :=
  h host.welcome.climate host.fits v.repeated v.card

lemma funds {r} (hr : v.vol r) : v.Funded r where
  valid host := (h.endure v host).sky.valid
  paid host := tendsto_nhds_unique (v.harvest host) hr ▸ (h.endure v host).sky.paid
  win host _ he :=
    tendsto_nhds_unique (v.harvest host) hr ▸ (h.endure v host).win _ (fun _ => he _)

lemma funds_gold {σ : Type} (L : Legend l y v.A.slots σ) (o : v.Port P L) :
    ∃ x, v.tone L x ∧ t.Gold P L U v.f v.x v.z v.A x := by
  obtain ⟨r,hr⟩ := v.volume
  refine (h.funds v hr).gold o ?_
  intro _ H pos z w g wing
  exact (h.endure v (v.visits wing)).profit wing.opens _ (fun _ => pos _)

lemma amber (vt : t.Valid) (gl : t.Gloss l y) : t.AmberGold l y P where
  valid := vt
  aura {I U f x z A} mild live card := by
    let v : t.Voyage l y U := ⟨vt,gl,f,x,z,A,mild,live,card⟩
    obtain ⟨r,hr⟩ := v.volume
    exact ⟨r,hr,(h.funds v hr).aura⟩
  gold {I Z σ L U f x z A} palm live card eq := by
    subst Z
    let v : t.Voyage l y U :=
      ⟨vt,gl,f,x,z,A,palm.balmy (fun _ ht => ht.1),live,card⟩
    exact h.funds_gold v L ⟨palm⟩

end Metal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
