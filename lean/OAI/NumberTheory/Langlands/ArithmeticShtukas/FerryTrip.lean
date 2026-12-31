module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FerryLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.VisitStart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Vault
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Royal

/-!
# Fair trips for EP

Pack the post from the receipt comparison with the calibrated
test plates. Note: the left leg stays in the **full** playbill,
selecting only sparse seeds there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG Supply

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
variable {σ : Type} [Fintype σ] {p : Pattern σ D}

abbrev Vault.rollWay (r : Vault p M) : Way M D p.line := ⟨r.count,r.allow⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail
open _root_.CategoryTheory Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}
variable {I : Type} {U : UFrame I} {x : Rise l y I}
  {f : Face} {r : x.Forms t} {d : Deck U}

variable {D ι : Type} [AddCommGroup D]
variable {a : Arena x t s U f D ι}
variable {σ : Type} [Fintype σ] {pat : Pattern σ D}

lemma seed_pair (k : a.Trail) (r : k.portage)
    (u : k.pier.yaw.Map k.platform.yaw) (hu : ∀ d, u.obj d = d)
    (x : k.pier.short.seeds.Obj) :
    k.passer.Pair (k.pier.full.grove.sheet (k.pier.widen.obj x))
      (k.platform.full.grove.sheet (r.index (G' := k.platform.yaw) u x)) :=
  ⟨(k.crossing_wrapped _).mpr (.of_forall fun _ => rfl),rfl,(hu x.2).symm⟩

structure Rigging (k : a.Trail) (r : k.portage)
    (u : k.pier.yaw.Map k.platform.yaw) (L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι)
    (d : Vault pat a.engine) (e : Vault pat k.engine) : Prop where
  admitD : k.admitD d.marker d.allow
  admitA : k.admitA e.marker e.allow
  paired : Rig.Coupled k.passer (r.index u)
    (d.rig k.pier.full k.pier.widen) (e.rig k.platform.full (.id _)) L

variable {k : a.Trail} {r : k.portage} {u : k.pier.yaw.Map k.platform.yaw}
variable {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι} {d : Vault pat a.engine} {e : Vault pat k.engine}
lemma Rigging.of_wire
    (w : d.Wire e k.passer k.pier.full k.platform.full L False)
    (hu : ∀ d, u.obj d = d)
    (hd : k.admitD d.marker d.allow)
    (he : k.admitA e.marker e.allow) :
    k.Rigging r u L d e :=
  ⟨hd,he,w.coupled _ _ _ False.elim (k.seed_pair r u hu)⟩

variable [Forge.DialLaw]

@[instance_reducible] def Route.trip (j : k.Route) (h : a.Porcelain) (w : k.Shop)
    (rig : k.Rigging r u L d e) :
    Trip k.passer (r.index u) (d.rollWay.enter k.pier) (e.rollWay.run k.platform.full) :=
  rig.paired.trip (j.post h w rig.admitD rig.admitA)

lemma Route.fair_trip (j : k.Route) (h : a.Porcelain) (w : k.Shop)
    (rig : k.Rigging r u L d e) :
    (j.trip h w rig).Fair L :=
  rig.paired.fair (j.post_level h w rig.admitD rig.admitA)

theorem launch [SailLaw]
    (j : k.Route) (h : a.Porcelain)
    (m : (k.cross r u).Seaworthy L)
    (rig : k.Rigging r u L d e) :
    ∃ g, (k.cross r u).Travels L g := by
  obtain ⟨w⟩ := h.retail k
  obtain ⟨g,t,-⟩ := Market.start (m := k.cross r u) (j.trip h w rig)
    (j.fair_trip h w rig) m.opens m.dense
  exact ⟨g,t⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail
