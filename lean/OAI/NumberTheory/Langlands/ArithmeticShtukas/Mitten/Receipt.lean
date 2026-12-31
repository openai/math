module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Exchange
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Measure

/-!
# Episode cash registration. Coupons are full, including after narrowing or
passage to visitor climates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


set_option linter.unusedSectionVars false

def Clears {I : Type} {σ : Type} {U : UFrame I} {g : I → Gear} {Y : Wire g}
    (O : Pillar.Orchard σ) (x : σ → ℝ) (p : Crate U g O.S Y)
    (slip : O.Fee → Plate g Y) : Prop :=
  ∀ a, O.Live x a → p.Room a → p.Full a (slip a)

open Lander Place Cabinet Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H)
variable {Z : Finset ℕ} {σ : Type} (L : Legend l y Z σ)
    (z : Island l y)
    {I : Type} (U : UFrame I) (c : I → Cabin) (e : I → ℝ)
    (ρ : I → Badge → ℕ) (A : Badges)
open Chief FieldSetup.Scope

abbrev Kiosk (t : Timbral m) (g : Foundry B S) (z : Island l y) (L : Legend l y Z σ)
    (c : I → Cabin) (e : I → ℝ) :=
  ∀ i, KioskSale t g z L (c i) (e i)


abbrev Clear (s : Kiosk t g z L c e) :=
  Clears L.O (hue L z A) (bank t w L z U c e ρ A)
    (fun a i => (s i a (marks ρ A i)).clip)

namespace Episode

variable {P : Legend.Patch l} {ω : FrostCode S.clock.totalDim} {f : Face}
variable {w L z U ρ A}
variable (h : Episode t w L z U ρ A P ω f)
include h

variable {v : t.Valid} {β : Pouch t w L} (hv : β.Valid v)
include hv
variable [U.CI]

lemma clear :
    Clear w L z U c e ρ A (fun i => (β.chief z).sale (c i) (e i)) := by
  intro a live room
  have full := h.dFlint_full c live ((bank_room ..).mp room)
  refine (congrArg ((bank t w L z U c e ρ A).Full a) ?_).mp full
  funext i
  exact (hv.etched (rows z c i) (e i) (marks ρ A i) a).clip.symm

lemma clear_reduced (e') (le : Lower e e') :
    Clear w L z U c e ρ A
      (fun i => (β.chief z).reduced (c i) (e i) (e' i) (le i)) := by
  intro a live room
  have adm := (bank_room ..).mp room
  have adm' : Admits U (heights e') a := by
    obtain ⟨n,x,y,b,k⟩ := adm
    exact ⟨n,x,y,b,k.mono fun i hi => hi.trans (le i)⟩
  let D := dFlint t L z c e' ρ A a
  let E : dDust t z c e ρ A := fun i => (up _ (le i)).pull (D i)
  have nar : Narrow U D E := Eventually.of_forall fun i => ⟨le i, rfl⟩
  have full := (h.dFull_iff c live adm E).mpr ((h.dFlint_peg c live adm').narrow nar adm)
  refine (congrArg ((bank t w L z U c e ρ A).Full a) ?_).mp full
  funext i
  let x := rows z c i
  exact ((t.here x).stamp_narrow (t.hereBack x) (root_tuned t w x) (span_pos _)
    (le i) (marks ρ A i) (D i)).trans
      (congrArg _ (hv.etched x (e' i) (marks ρ A i) a).clip.symm)

end Episode

namespace East

variable (T : I → Terrain l y)

abbrev Kiosk := ∀ i, L.O.Fee → (u : Sigils) → eastGift w (e i) u
abbrev Clear (x : σ → ℝ) (s : Kiosk w L e) :=
  Clears L.O x (crate w L U T e ρ A) (fun a i => (s i a (marks ρ A i)).clip)

variable {L w U e ρ A T} {v : t.Valid} {β : Pouch t w L}

lemma clear (hv : β.Valid v) {x : σ → ℝ}
    (pr : Quote L.O x (crate w L U T e ρ A))
    (width : ∀ i, L.width (T i) A = x)
    {f} (on : Terrain.On U f A ρ) (ne : A.Nonempty) :
    Clear w L U e ρ A T x (fun i => β.native (T i) (e i)) := by
  intro a live rr
  have full := gem_full pr width on ne ((room ..).mp rr) live
  refine (congrArg ((crate w L U T e ρ A).Full a) ?_).mp full
  funext i
  exact (hv.native (T i) (e i) (marks ρ A i) a).1.symm

end East

namespace Route

variable {L w z c} (d : Route z c)

abbrev kiosk (β : Pouch t w L) : East.Kiosk w L (loft c e) :=
  fun j => (β.chief z).echo (c j.1) (e j.1) (d.hop j.1) j.2

end Route

namespace Episode

variable {P : Legend.Patch l} {ω : FrostCode S.clock.totalDim} {f : Face}
variable {w L z U ρ A}
variable (h : Episode t w L z U ρ A P ω f)
include h

variable [U.CI] {v : t.Valid} {β : Pouch t w L} {c e} {d : Route z c}

lemma east_clear (hv : β.Valid v)
    (good : d.Good L U P f) (pr : Quote L.O (hue L z A) (d.crate w L U e ρ A)) :
    East.Clear w L (Cabin.era U c) (loft c e) (loft c ρ) A d.T (hue L z A) (d.kiosk e β) := by
  intro a live room
  let G : d.dust m e ρ A := fun j =>
    β.replicas (rows z c j.1) (e j.1) a (marks ρ A j.1) (d.hop j.1) j.2
  have etch := fun i => hv.etched (rows z c i) (e i) (marks ρ A i) a
  have twin : d.Twin v (dFlint t L z c e ρ A a) G :=
    fun i => (etch i).sees (d.hop i)
  have adm := (d.room w L U e ρ A a).mp room
  have full := h.full_ep good adm (h.dFlint_full c live adm) twin live pr
  refine (congrArg ((d.crate w L U e ρ A).Full a) ?_).mp full
  funext j
  exact ((etch j.1).imprint (d.hop j.1) j.2).symm

end Episode

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
