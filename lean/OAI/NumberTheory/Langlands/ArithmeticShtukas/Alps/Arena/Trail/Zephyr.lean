module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Storm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Vial
import OAI.NumberTheory.Langlands.Cloud.CloudScalar

/-! Wet engine for an accredited pulse. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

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
variable {a : Arena x t s U f D ι}

open Sparks Flue
namespace Arena
variable {A : I → Tokens} {μ : I → Marker}

namespace Trail

open CategoryTheory.Langlands

variable {k : a.Trail}


abbrev clock (k : a.Trail) (i) : (k.shore i).Hand (a.j.level i) := a.j.τ m.toPodium i

lemma calibration (k : a.Trail) (i : I) (j : x.Season) :
    (k.shore i).SetTo (j.level i) (j.τ m.toPodium i)
      ((k.twins i).solar (j.level i) (x.W i)) := by
  intro X
  cases j with
  | paid _ => rfl
  | bare =>
    let := (Timbral.epLens m x.cabin).qLinear
    exact ((k.shore i).ferry _).zero X X |>.trans
      ((Timbral.epLens m x.cabin).A.scalar_kill _ _).symm

variable {Y : I → Tokens}

def Breezy (k : a.Trail) (g : Pulse a.engine Y) (μ : I → Marker) (b : k.Lantern Y) :=
  ∃ d, (a.dTariff μ).Cheap d ∧
    ∀ᶠ i in U.f, (k.twins i).Breeze (a.j.level i) (x.W i) (k.clock i)
      (h := deg (Y i)) (g i (a.office.mask i)) (d i) (loadAsh b i)

variable {g : Pulse a.engine Y}

lemma breezy [ActionRealization.{0}] [RotorKit.{0,0}]
    (mat : Gyro.Material t) (k : a.Trail) (c : a.pollen μ Y g) :
    ∃ b, k.Breezy g μ b := by
  obtain ⟨f,p,r⟩ := c.1
  obtain ⟨d,low,r⟩ := r k.e k.spin
  have : ∀ i, Nonempty ((k.shore i).Ash (deg (Y i))) :=
    fun _ => ⟨fun _ => ⟨0,0,0,0,0⟩⟩
  have h : ∀ᶠ i in U.f, ∃ b, (k.twins i).Breeze (a.j.level i) (x.W i)
      (k.clock i) (h := deg (Y i)) (g i (a.office.mask i)) (d i) b := by
    filter_upwards [p,r] with i p r
    exact (k.twins i).breeze _ _ mat.supply (k.calibration i a.j)
      (f := f i) p.2 p.1 r
  obtain ⟨b,h⟩ := U.eventually_exists.mp h
  exact ⟨fun v => b v.1 v.2,d,(a.dTariff μ).cheap low,h⟩

variable {b : k.Lantern Y}

lemma Breezy.wet (h : k.Breezy g μ b) (w : k.Safety Y μ) :
    Watered k.edict.st k.office.lamp (fun v => μ v.1) b := by
  obtain ⟨d,r,h⟩ := h
  refine ⟨?_,w.echo.climb ?_ (w.hi.ge.cost.add r)⟩
  · exact (k.rows h).mono fun v h => h.good v.2
  exact h.mono fun i a => a.rain.congr (fun _ => by erw [Socket.drought,Socket.rcyl_top]; rfl) rfl

end Trail
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
