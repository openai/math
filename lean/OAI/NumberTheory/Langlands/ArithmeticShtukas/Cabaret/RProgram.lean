module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Joint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Fleet.Guild

/-!
Regular campaign interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open _root_.Filter _root_.Topology LatticeModifications Supply PIT Anchor Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {B : Backdrop} {R Fw : WireSys B.N}
  {T : Orchard.Tree g K B R}
  {S : Dawnfold.Fleet T Fw} {D : Daylight g.setup}
  {I : Type} {U : UFrame I} {E : U.Epoch}
  {b : Pins} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

structure CardR (T : Orchard.Tree g K B R) (I : Type) where
  v : LongVisit g K I
  h : v.d.p ∉ g.S₀
  root : (T.scope ⟨v.d,h⟩).RootDay (g.slot (T.scope ⟨v.d,h⟩))
  speed : g.clock.Panel → ℝ

namespace CardR

variable (a : CardR T I)
    (S : Dawnfold.Fleet T Fw) (b : Pins) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)

abbrev index : Orchard.Index g K := ⟨a.v.d,a.h⟩
abbrev hover := a.v.hover x (T.scope a.index)

abbrev far : Program g.setup (fun _ : I => Fw) Unit b :=
  ⟨T.o a.index,T.scope a.index,(a.hover x).rig,g.slotNest_ready _,
    a.root,a.speed,(S.voyage x a.v a.h).far⟩

abbrev near : Program g.setup (fun _ : I => R) Unit b :=
  ⟨T.o a.index,T.scope a.index,(a.hover x).rig,g.slotNest_ready _,
    a.root,a.speed,(a.hover x).near (T.turn a.index)⟩

end CardR

def Velocity {W : I → WireSys B.N} {J : Type} (p : Program g.setup W J b) (U : UFrame I) :=
  ∀ c, c = b.x ∨ c = b.y →
    Tendsto (fun j => g.clock.speed ((p.T j).colors c)) (p.during U).f (𝓝 p.speed)


structure StartsR (D : Daylight g.setup) (S : Dawnfold.Fleet T Fw)
    {w : Foundry B g.setup} {s : w.Shop}
    (b : Pins) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (E : U.Epoch)
    (C : Career s U (fun _ => R)) (wide : Qty → Prop)
    (a : CardR T I) (μ : Qty → ℝ) : Prop where
  swing : a.v.Swing U x
  velocity : Velocity (a.far S b x) U
  far : C.Funded (a.far S b x).meeting D E (a.far S b x).n wide μ
  near : C.Funded (a.near b x).meeting D E (a.near b x).n wide μ

def GovernsR (D : Daylight g.setup) (S : Dawnfold.Fleet T Fw) : Prop :=
  ∀ {I : Type} {U : UFrame I} {w : Foundry B g.setup} {s : w.Shop}
    {b : Pins} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {E : U.Epoch}
    {C : Career s U (fun _ => R)} {wide : Qty → Prop} {a a' : CardR T I} {μ μ'},
    C.f ⊆ x.shape → b.x ∈ x.shape → b.y ∈ x.shape → C.Runs →
    StartsR D S b x E C wide a μ → StartsR D S b x E C wide a' μ' →
    a.v.Duet a'.v U →
      Joint C (a.near b x).meeting (a'.near b x).meeting wide μ μ'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
