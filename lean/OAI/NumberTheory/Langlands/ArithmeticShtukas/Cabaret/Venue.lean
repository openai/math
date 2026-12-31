module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Funds
public import OAI.NumberTheory.Langlands.LatticeModifications.Stool
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Hour
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat

/-!
The era double appointment (RH/GM common mechanism).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open _root_.Filter _root_.Topology LatticeModifications Supply Anchor Almanac Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {I J : Type} {W : I → WireSys B.N} {U : UFrame I}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]

/-- Billboard shared by two appointments. -/
structure Pins where
  x : Col
  y : Col
  j : ℝ

/-- One of the appointments. Includes year campaign material. -/
structure Program (S : FieldSetup F) (W : I → WireSys B.N) (J : Type)
    (_bill : Pins) where
  o : Outpost B
  l : S.Scope o.p
  rig : l.Rigging J I
  ready : rig.nest.Ready
  root : l.RootDay rig.nest.shape
  speed : S.clock.Panel → ℝ
  run : Mission.Run W o l (fun _ => rig.nest.shape)

variable {b : Pins}

namespace Program

variable (p : Program S W J b)

abbrev nest := p.rig.nest
abbrev y := fun _ : ℕ => p.nest.shape
abbrev Land := Terrain p.l p.y
abbrev n := Cradle.of p.nest p.ready
abbrev banner : Banner p.l p.nest.shape := ⟨b.x.1,b.y.1,p.root,p.speed,b.j⟩
abbrev meeting : Meeting S W := ⟨p.o,p.l,_,p.run,p.banner⟩
abbrev camp (t : p.Land) : Camp S W J := ⟨p.o,p.l,p.rig,p.ready,p.run,t⟩
abbrev journal (s : I → Shipment) : Diary p.o p.banner W s :=
  ⟨p.run,prospectus ..⟩
abbrev during := p.run.during
abbrev T := p.run.site
abbrev town := venues p.T

structure Aims (U : UFrame I) : Prop where
  ordinary : p.nest.shape.Ordinary
  x : Tendsto (fun j => S.clock.speed ((p.T j).colors b.x)) (p.during U).f (𝓝 p.speed)
  y : Tendsto (fun j => S.clock.speed ((p.T j).colors b.y)) (p.during U).f (𝓝 p.speed)
  bright : p.n.Bright p.banner (p.during U) p.town

end Program

abbrev Customs (S : FieldSetup F) (B : Backdrop) :=
  ∀ o : Outpost B, S.Scope o.p → Prop

variable (D : Daylight S) (good : Customs S B)
    (p q : Program S W J b)

structure Duet (U : UFrame I) (g : Face) (t : p.Land) (t' : q.Land)
    {tune : Tuner} (ban : Finset Nat.Primes) (M : S.Maple J)
    (L : ∀ i, Lobby S B (W i) g tune) : Prop where
  left : (p.camp t).Pitch good U g ban M L
  right : (q.camp t').Pitch good U g ban M L
  lr : M.Shares ban U.f p.rig q.rig
  rl : M.Shares ban U.f q.rig p.rig

def Sings (U : UFrame I) (g : Face) : Prop :=
  ∃ t t' tune ban M L, Duet good p q U g t t' (tune := tune) ban M L

structure Club : Prop where
  hour : HourLaw S B
  treaty : Notary.Treaty D good
  guide : Camp.Guide S B good
  house : Playhouse S B good

structure Concert (E : U.Epoch) (f g : Face) : Prop where
  sub : f ⊆ g
  x : b.x ∈ g
  y : b.y ∈ g
  left : p.Aims U
  right : q.Aims U
  sings : Sings good p q U g
  repeats : ∀ᶠ i in U.f, Sings good p q (E.inn i) g

variable {D good p q} {f g : Face} {E : U.Epoch}

omit [Serre.Available]

lemma Sings.swap (c : Sings good p q U g) : Sings good q p U g := by
  obtain ⟨_,_,_,_,_,_,h⟩ := c
  exact ⟨_,_,_,_,_,_,h.right,h.left,h.rl,h.lr⟩

lemma Concert.swap (c : Concert good p q E f g) :
    Concert good q p E f g :=
  ⟨c.sub,c.x,c.y,c.right,c.left,c.sings.swap,c.repeats.mono fun _ e => e.swap⟩

lemma Concert.works (c : Concert good p q E f g) :
    p.run.Works U := by
  obtain ⟨_,_,_,_,_,_,h⟩ := c.sings
  exact h.left.works

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
