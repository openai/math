module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Era

/-!
# Stamping an Episode route
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

set_option autoImplicit false
open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Mountain Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  [Serre.Available.{0}]

variable {R₀ : Theme I} {U : UFrame I} {c : Crew B.N.op R₀}
  {e : Episode l a V} {u : Hut s o l} {g : Tune l a} {D : Daylight S}
  {b : U.Branch (stage V)} {σ : Shift c.years b (u.years e.width)}
  {β : TempoBand U} {A : R₀.Patch}

namespace Episode

structure Outing (e : Episode l a V) (u : Hut s o l) (c : Crew B.N.op R₀)
    (σ : Shift c.years b (u.years e.width)) (g : Tune l a)
    (p : Pack R₀ U) (k : e.Circuit u) : Prop where
  camp (i) : e.Open u.rush g (k.deck i) (k.m i)
  play : k.deck .w = p.deck.play b.playback
  step {i j} : Camp.Leg i j → e.Step u.rush g (k.deck i) (k.m i) (k.deck j) (k.m j)
  fx : k.Sent σ (diagonal V) c.p (u.buttons e.width)
    (fun _ => S.clock.totalDim) g.pair.fx p 1
  fy : k.Sent σ (diagonal V) c.p (u.buttons e.width)
    (fun _ => S.clock.totalDim) g.pair.fy p 1
  pair : k.Sent σ (diagonal V) c.p (u.buttons e.width)
    (fun _ => S.clock.totalDim) g.pair.face p 1

lemma Era.outing (h : e.Era u c σ β A g) (air : e.OnAir D g)
    {p : Pack R₀ U} {k : e.Circuit u}
    (fits : k.Fits b β e.cap A (e.patch u) σ.cable p) :
    e.Outing u c σ g p k := by
  have camp i : e.Open u.rush g (k.deck i) (k.m i) :=
    ⟨⟨over air.nonempty (fits.ok i).toLayout, covers air.sky.sub (fits.ok i).toLayout⟩,
      (fits.ok i).works⟩
  obtain ⟨fare,f,x,y,z⟩ := h
  have sent {face : Face} (ne : face.Nonempty) (sub : face ⊆ g.pair.face)
      (one : fare face = 1) :
      k.Sent σ (diagonal V) c.p (u.buttons e.width)
        (fun _ => S.clock.totalDim) face p 1 := by
    rw [← one]
    exact ⟨fits.stamp (f.crossing ne (sub.trans air.sky.sub)),
      f.active.choir ne (sub.trans air.sky.sub)⟩
  exact ⟨camp, fits.play,
    fun l => ⟨camp _,camp _,(fits.inc l).deck,(fits.inc l).agree⟩,
    sent ⟨_,g.left.property⟩ Finset.subset_union_left x,
    sent ⟨_,g.right.property⟩ Finset.subset_union_right y,
    sent ⟨_,g.left_mem⟩ (le_refl _) z⟩

lemma Era.direct [BareLaw] [Theme.GrowLaw] [CableKit]
    (h : e.Era u c σ β A g) (air : e.OnAir D g)
    (r : e.Streets u) (adj : σ.Adjusts c.streets r)
    {p : Ridge R₀ U} {k : e.Circuit u}
    (fits : k.Fits b β e.cap A (e.patch u) σ.cable (p.pack e.f))
    {face : Face} (ne : face.Nonempty) (sub : face ⊆ g.pair.face) :
    (Voyage.parcel (d := e.crew u r) σ (diagonal V) k p.data).Agree
      (.sendOff σ (e.patch u) (diagonal V) e.f p (e.stop u)) face := by
  obtain ⟨_,f,_⟩ := h
  exact Voyage.direct adj (f.crossing ne (sub.trans air.sky.sub)) fits

end Episode

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
