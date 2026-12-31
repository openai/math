module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter.BandSlowIgniter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Arrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Target

/-!
# Receipts on a cohort of reserves

For F D7–10. The purpose is to compute what a batch of reserves
will contribute, either to a wall fee or to an optical fee. At this
stage it's an exact formula (the numerical calculation on a single
chip comes later). We also record zero contributions in cutting,
and some properties of the bid even around an incumbent.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc Place Aurora
open scoped Classical
variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Place.Socket] {b : Book}

variable (o : Office b)
namespace Dawn
variable (e : Age) (d : Date b.page) (F : Batch o.a)

structure Solar : Prop where
  valid : e.Valid b
  cut : e.stage = .cut
  good : F.Good o.toJar e
  shape : F.Cut
  bound : ∃ q, Price q F

structure Lunar : Prop where
  valid : e.Valid b
  stage : e.stage ≠ .idle
  le : e.j ≤ d.val
  good : F.Good o.toJar e
  night : F.Night d
  bound : ∃ q, Price q F

section

variable (t : Target b.page) (k T z : K) (a : Air) (X : K4)

/-- Wall charge on a spoke. -/
def charge : KM :=
  Clock.mode ((F.fac o).F a) (enc 0 (t.spoke k T z) 0) X

def coin (h : Bool) (c : o.a.Cell) (x : Chit b.page K) : KM :=
  if Igniter.Order t k T z x then
    charge o (F.focus c (sun t h) x) t k T z a X else 0

/-- Bill positive heads. -/
def purse : KM :=
  ∑ h : Bool, ∫ᶻ c : o.a.Cell,
    (∫ᶻ x : Chit b.page K, coin o F t k T z a X h c x ∂gridZ)
    ∂tabZ _

structure Invoice : Prop where
  lift (h) : LiftsOn (Function.uncurry (coin o F t k T z a X h)) {u | CartInt u.2}
  live {h c x} : CartInt x → coin o F t k T z a X h c x ≠ 0 →
    (∀ i, F.strike c (sun t h) x i ≠ 0) ∧ Price (-b.i 3) x ∧
    ∃ θ, ∀ i, (e.showing o.toJar).Speaks (a, θ, X) (leg c (sun t h) x i)
  total : F.Self → charge o F t k T z a X =
    purse o F t k T z a X + (purse o F t (-k) (-T) (-z) a X).map star

end

/-- Setup for charging a bid. -/
def Basis (u : Packet b.page) : Prop :=
  u = 0 ∨ (∃ j, 0 < j ∧ e = .wage j true ∧ Incumbent o j u)

def fee (u : Packet b.page) := feeZ b (F.bid o u e.j)

structure Receipt : Prop where
  lift (k) : LiftsOn
    (fun s : o.a.Cell × Chit b.page K × K × KV 4 =>
      F.glint o d e.j s.1 k s.2.1 s.2.2.1 s.2.2.2)
    {s | CartInt s.2.1 ∧ (Node.root (.star d k)).Dated s.2.1 ∧ Walk b s.2.2.2}
  live {k c x v p} : CartInt x → (Node.root (.star d k)).Dated x → Walk b p →
    F.glint o d e.j c k x v p ≠ 0 →
    (∀ i, F.strike c (moon d k) x i ≠ 0) ∧ Price (-b.i 3) x
  tally_lift : LiftsOn (Function.uncurry (F.tally o d e.j)) {s | Walk b s.2}
  total : F.Self → ∀ ⦃p⦄, Walk b p → ∀ v, fee o e F 0 v p =
    feeZ b (F.tally o d e.j + star (F.tally o d e.j)) v p

/-- The fee depends locally and linearly on a leg, and doesn't
change much under switching from an incumbent to pilot. -/
structure Point (u : Packet b.page) (i : Part) (v : K) (p : KV 4) : Prop where
  near : fee o e F u v p ≠ 0 →
    ∃ k, F i k ≠ 0 ∧ High (2*b.d) (o.a.depth (o.a.rho k.c) - p 2)
  sub {G H} : Lunar o e d G → Lunar o e d H →
    (∀ j ≠ i, F j = G j ∧ F j = H j) → F i = G i - H i →
    fee o e F u v p = fee o e G u v p - fee o e H u v p
  lip {q r : ℝ} : Price q (F i) → (∀ j ≠ i, Price r (F j)) →
    Price (q + ((Rung.order : ℝ) - 1)*r + b.i 8) (fee o e F u v p - fee o e F 0 v p)

end Dawn

open Dawn in
structure Dawn : Prop where
  eff {e F} : Solar o e F → (F.fac o).eff = 0
  arrow {e F} : Solar o e F → ∀ ⦃p⦄, Walk b p → ∀ v, F.arrowFac o v p = 0
  invoice {e F} : Solar o e F → ∀ ⦃k T z⦄, k ≠ 0 → IntK k → IntK T → IntK z →
    ∀ t a X, Invoice o e F t k T z a X
  receipt {e d F} : Lunar o e d F → Receipt o e d F
  point {e d F u} : Lunar o e d F → Basis o e u →
    ∀ ⦃p⦄, Walk b p → ∀ i v, Point o e d F u i v p

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
