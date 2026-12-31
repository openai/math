module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Plain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rations

/-! Wage voyage over a chosen Legend. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage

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
variable {I : Type} {U : UFrame I} (v : t.Voyage l y U)
open Epic
variable {σ : Type} (P : Legend.Patch l) (L : Legend l y v.A.slots σ)

abbrev Wing := Host.Wing P L U v.f v.x

abbrev tone := Host.Tone L U v.x v.A

structure Port : Prop where
  palm : Host.Palm P L U v.f v.x

abbrev mine := t.ore L v.x v.z v.A
abbrev farm := Timbral.farm d L v.x v.z v.A

variable {P L}

lemma visits {z w g} (h : v.Wing P L z w g) : v.Hosts z w g :=
  ⟨h.toWelcomes,h.fits⟩

lemma color {z w g} (h : v.Wing P L z w g) : v.tone L (L.width g v.A) := by
  unfold tone Host.Tone
  rw [← v.fst.map_eq]
  have hh := L.climate_width h.climate v.live.face
  exact tendsto_map'_iff.mpr hh

namespace Port

variable {v} (o : v.Port P L)
include o

lemma trap (z : v.posts) (hz : Vesper.Racked v.era _ z) :
    ∃ w g, v.Wing P L z w g := by
  obtain ⟨w,g,a,⟨b,c⟩,d⟩ := o.palm.trap v.fst z hz
  exact ⟨w,g,a,b,c,d⟩

lemma wing : ∃ z w g, v.Wing P L z w g := by
  obtain ⟨z,hz⟩ := Vesper.exists_racked v.era (Host.flat v.x)
  exact ⟨z,o.trap z hz⟩

lemma honest : L.Honest := by
  obtain ⟨_,_,_,h⟩ := o.wing
  exact h.opens.honest

lemma pitch : ∃ c, v.tone L c ∧ L.O.wide c := by
  obtain ⟨_,_,_,h⟩ := o.wing
  exact ⟨_,v.color h,o.honest.width h.climate.toLegal v.live.face rfl⟩

end Port
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage
