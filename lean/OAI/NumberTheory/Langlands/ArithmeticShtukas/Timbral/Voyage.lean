module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Amber
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Season

/-! Era context. -/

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

structure Voyage (t : Timbral d) (l : S.Scope p) (y : ℕ → S.QuakeShape)
    {I : Type} (U : UFrame I) where
  valid : t.Valid
  gloss : t.Gloss l y
  f : Face
  x : I → Host l y
  z : I → Badge → ℕ
  A : Badges
  mild : Host.Balmy U f x (Terrain.Fits f)
  live : Terrain.On U f A z
  card : A.slots.card = 1

namespace Voyage

variable {I : Type} {U : UFrame I} (v : t.Voyage l y U)

abbrev env := Host.env v.x
abbrev core := Host.core v.x
abbrev posts := Host.Posts v.x
abbrev venues := Host.Venues v.x
abbrev floors := Host.floors v.x
abbrev Ix := Host.Ix v.x
abbrev era := Host.era U v.x
abbrev up (j : v.Ix) := v.z j.1
abbrev word (i : I) := v.A.withZoom (v.z i)
abbrev cap := t.cap v.x v.z v.A
abbrev vol := Volume U v.x v.A

structure Hosts (z : v.posts) (w : v.venues) (g : Terrain l y) : Prop where
  welcome : Host.Welcomes U v.f v.x z w g
  fits : Terrain.Fits v.f g

lemma glitters (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, t.Glitter (v.env i) v.A.slots (v.word i) n ε :=
  v.gloss v.mild v.live _ _ he

abbrev fst := Host.fst U v.x

lemma nonempty : v.A.Nonempty :=
  Finset.image_nonempty.mp (Finset.card_pos.mp (v.card.symm ▸ Nat.zero_lt_one))

lemma repeated : Terrain.On v.era v.f v.A v.up :=
  ⟨v.live.face,v.live.flight.reindex v.fst⟩

lemma trap (z : v.posts) (h : Vesper.Racked v.era _ z) :
    ∃ w g, v.Hosts z w g := by
  obtain ⟨w,g,t,hf,_⟩ := v.mild.trap v.fst z h
  exact ⟨w,g,t,hf⟩

lemma visit : ∃ z w g, v.Hosts z w g := by
  obtain ⟨z,h⟩ := Vesper.exists_racked v.era (Host.flat v.x)
  exact ⟨_,v.trap z h⟩

lemma harvest {z w g} (h : v.Hosts z w g) : v.vol (g.sched.harvest v.A) := by
  unfold vol Volume
  rw [← v.fst.map_eq]
  exact tendsto_map'_iff.mpr (h.welcome.climate.valid v.repeated).s.harvest

lemma volume : ∃ r, v.vol r := by
  obtain ⟨_,_,_,h⟩ := v.visit
  exact ⟨_,v.harvest h⟩

end Voyage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
