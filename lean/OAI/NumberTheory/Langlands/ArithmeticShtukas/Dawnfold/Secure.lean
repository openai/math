module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Camp
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Condense

/-!
# Alliance and climate at an Era
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open scoped Ac
open LatticeModifications Slot FieldSetup _root_.Filter

variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {I : Type} {U : UFrame I} {B : Backdrop} {o : Outpost B}
  {l : g.setup.Scope o.p} {f : Supply.Face}
  {W X : WireSys B.N}
variable {good : ∀ o : Outpost B, g.setup.Scope o.p → Prop}
  {tie : W.Spec X} {t : Tuner}
  {s : Slip W o} {e : X.Emb o.sys} {v : Hover l I}
  {m : g.setup.Maple Unit}

/-- Lobbies for the two camps, related on the nose at the token level. -/
structure Alliance (g : Config F) (U : UFrame I) (tie : W.Spec X) (f : Supply.Face)
    (t : Tuner) where
  far : I → Lobby g.setup B W f t
  near : I → Lobby g.setup B X f t
  fires : ∀ᶠ i in U.f, (far i).Fires tie (near i)

namespace Hover

abbrev near (v : Hover l I) (e : X.Emb o.sys) :
    Mission.Run (fun _ : I => X) o l (fun _ => v.shape) :=
  fun i => .stationary e (v.base i)

abbrev beach (v : Hover l I) (e : X.Emb o.sys) (r : v.rig.nest.Ready)
    (z : v.Area) : Camp g.setup (fun _ : I => X) Unit :=
  ⟨o,l,v.rig,r,v.near e,z⟩

abbrev sea (v : Hover l I) (s : Slip W o) (r : v.rig.nest.Ready)
    (z : v.Area) : Camp g.setup (fun _ : I => W) Unit :=
  ⟨o,l,v.rig,r,(s.brig v).far,v.changes z v.mist⟩

variable {p : Nat.Primes} {l' : g.setup.Scope p}

/-- Pure terrain geometry. -/
structure Seaworthy (v : Hover l' I) (U : UFrame I) (f : Supply.Face) : Prop where
  glides : v.Glides U f
  fitting : Terrain.Fitting U f v.base
  mistFit {z} : Terrain.Legal f z → Terrain.Fits f (v.changes z v.mist)

def Calm (v : Hover l' I) (U : UFrame I) (f : Supply.Face) (z : v.Area) : Prop :=
  Terrain.Fits f z ∧ Terrain.Climate U f v.base z

end Hover

variable [VelocityKit.{0}]

structure Secure (good : ∀ o : Outpost B, g.setup.Scope o.p → Prop)
    (a : Alliance g U tie f t) (m : g.setup.Maple Unit)
    (e : X.Emb o.sys) (s : Slip W o) (v : Hover l I) : Prop
    extends v.Seaworthy U f where
  welcome : good o l
  aligns : s.Aligns tie e
  hot : s.Hot l v.shape
  hearing (z : v.Area) :
    (v.sea s glides.ready z).Hears U g.S₀ m a.far ∧
    (v.beach e glides.ready z).Hears U g.S₀ m a.near
  self : m.Shares g.S₀ U.f v.rig v.rig

namespace Secure

variable {a : Alliance g U tie f t} (h : Secure good a m e s v)
include h

lemma calm : ∃ z, v.Calm U f z :=
  h.fitting.limit

lemma floats (i) : (s.brig v).Floats i :=
  h.aligns.floats ..

lemma docked (i) : (s.brig v).Docked (fun _ => tie) (v.near e) i :=
  h.aligns.docked ..

lemma raises : (s.brig v).Raises U 0 :=
  h.hot.raises _ h.glides h.glides.ignite

lemma fair {z} (c : v.Calm U f z) :
    (v.beach e h.glides.ready z).Fair U f where
  works := Eventually.of_forall fun i => (h.docked i).valid
  climate := Pontoon.climate (Eventually.of_forall fun i => (h.docked i).site) c.2
  fits := c.1

lemma pitch {z} (c : v.Calm U f z) :
    (v.sea s h.glides.ready z).Pitch good U f g.S₀ m a.far where
  works := Eventually.of_forall fun i => (h.floats i).valid
  climate := h.glides.smoke c.2
  fits := h.mistFit c.1.legal
  halo _ _ := h.glides.halo
  sharp := by
    filter_upwards [h.glides.floats] with i hi
    exact fun x _ y d => night_late (hi.smoke x y d)
  hears := (h.hearing z).1
  sub := le_rfl
  welcome := h.welcome
  self := h.self

open Tender

lemma rich (guide : Camp.Guide _ _ good) :
    Rich (hike (s.brig v).far) U f := by
  obtain ⟨_,c⟩ := h.calm
  exact guide.fills (h.pitch c)

lemma pulls {A z} (r : Rate U f A z) {x}
    (p : Pass (hike (s.brig v).far) U A z x) :
    Pass (hike (v.near e)) U A z (fun i => tie.sp (x i)) := by
  obtain ⟨_,c⟩ := h.calm
  exact Pontoon.pullback (Eventually.of_forall h.floats)
    (Eventually.of_forall h.docked) h.raises c.2 (h.pitch c).climate r p

lemma shares {o' : Outpost B} {l' : g.setup.Scope o'.p}
    {e' : X.Emb o'.sys} {s' : Slip W o'} {v' : Hover l' I}
    (h' : Secure good a m e' s' v')
    (guide : Camp.Guide _ _ good)
    (st : m.Shares g.S₀ U.f v.rig v'.rig)
    (ts : m.Shares g.S₀ U.f v'.rig v.rig) :
    Refines (hike (s.brig v).far) (hike (s'.brig v').far) U f := by
  obtain ⟨_,c⟩ := h.calm
  obtain ⟨_,d⟩ := h'.calm
  exact guide.transfers (h.pitch c) (h'.pitch d) st ts

end Secure
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
