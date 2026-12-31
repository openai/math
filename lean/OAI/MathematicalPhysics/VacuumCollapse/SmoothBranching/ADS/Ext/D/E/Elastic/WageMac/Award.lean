module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticWageMacFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnOreLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealPetal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticScopeGlassBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub

/-!
# Compact response guarantees for the wage transactions

Samples are the bridge to operations in the actual chamber. This file
describes what we get out of solving for the joint tensors.
We give a `Desk`: additive response operators for joint profiles.

* `miss`: the open missing-leg residuals against a TT test
  (with one polarization also for the missing slot);
* `pay`: the packet issued along pre-existing channels on closing all legs;
* `bite`: for the pair feature, a normalization of this packet at
  the pilot, per session (tag zero).

`Theory`: success of the compact transmission argument in these terms.
In particular:

* Exact missing-equation solve; also on looms at the pilot,
  simultaneous prescription of the older output.
* `Coupons`: Given joint profiles, a **single sample table** for the
  response formulas (a finite list of incumbents). Profile coefficients,
  launches and debt values are stored on it. This is for the subsequent
  sign synthesis: issuing a single set of actual commands in the given
  chamber. If `miss` clears, each leg mode conditioned on its sample
  passes the TT test. Besides synthesis the table can be used to immediately
  transfer estimates across incumbents.
* `bite_near`: approximation by a diagonal for the pair feature.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We often have function spaces with many curried arguments.

set_option synthInstance.maxSize 2048

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Aurora Engine.Kiln
open scoped ZoomCalc.Tablet Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket]

section
variable [Zoom] {b : Book}

structure Desk (o : Office b) (n : Node b.page) where
  miss (u : Packet b.page) (x : Pairing o.a n) : Due o.a n
  pay (u : Packet b.page) (x : Pairing o.a n) : PS o.a → Packet b.page
  bite (W : Sw o.a n) : Session o.a → IOU

abbrev fee (b : Book) : ℝ := b.f * b.page.v 222.3

/-! ## Coupons -/

set_option linter.dupNamespace false in
/-- A table of coefficients, launches, and debt values. -/
structure Award (a : Atlas b) (n : Node b.page) (J : Tablet) where
  L : Leg n.kind → PS a → J → Spark
  D : Leg n.kind → PS a → J → IOU
  W : Edge n.kind → PS a → (Part → J) → KC

variable {o : Office b} {n : Node b.page} {J : Tablet}

def Award.line {a : Atlas b} (aw : Award a n J) (e : Edge n.kind) (p : PS a)
    (v : Part → J) : Part → Spark :=
  fun i => aw.L (dims.hit e i) p (v i)

/-- The table is usable: size, joint liftability, slow dependence on
each tag separately, visibility for the launches, prices. -/
structure Prize (_d : Desk o n) (U : Set (Session o.a)) (x : Pairing o.a n)
    (aw : Award o.a n J) : Prop where
  ne : Nonempty J
  card : Price (-(100 * b.i 1)) (tabCard J)
  liftL (i) : Lifts (fun z : PS o.a × J × KV 4 => aw.L i z.1 z.2.1 z.2.2)
  liftD (i) : Lifts (fun z : PS o.a × J × Booth => aw.D i z.1 z.2.1 z.2.2)
  liftW (e) : Lifts (Function.uncurry (aw.W e))
  slowL (i s t k j z α) : Delicious (fun y => aw.L i (s, Function.update t k y) j z α)
  slowD (i s t k j z α) : Delicious (fun y => aw.D i (s, Function.update t k y) j z α)
  slowW (e s t k v) : Delicious (fun y => aw.W e (s, Function.update t k y) v)
  seeL (i s t t') : (∀ k, dims.sees (dims.part i) k → t k = t' k) →
    aw.L i (s, t) = aw.L i (s, t')
  maskL (i s t) : s ∉ U → aw.L i (s, t) = 0
  maskD (i s t) : s ∉ U → aw.D i (s, t) = 0
  maskW (e s t) : s ∉ U → aw.W e (s, t) = 0
  fitL (i s t j) : Tender b n.date.val (aw.L i (s, t) j)
  fitD (i s t j) : Draft o.toJar n s (aw.D i (s, t) j)
  priceL : Price 0 aw.L
  priceD {q} : Price q x.2 → Price (q - fee b) aw.D
  priceW {q e} : Price q (x.1 e) → Price q (aw.W e)

/-- How one table implements the responses of a given incumbent for
the particular profile pair. `pay` closes all legs; `miss` tests with
one leg open. The corresponding integrals are conditioned at just
one mode of the table on that leg. -/
structure Redeems (d : Desk o n) (U : Set (Session o.a)) (x : Pairing o.a n)
    (aw : Award o.a n J) (u : Packet b.page) : Prop where
  pay (s t) : s ∈ U → d.pay u x (s, t) =
    (∑ e, packetSum fun v =>
      aw.W e (s, t) v • Trade.WS o u n s t e (aw.line e (s, t) v)) +
    (∑ i, packetSum fun j =>
      Trade.KS o u n s t i (aw.D i (s, t) j) (aw.L i (s, t) j))
  miss : d.miss u x = 0 → ∀ s ∈ U, ∀ t i j,
    Trade.DM o u n s t i (aw.D i (s, t) j) +
      (∑ e ∈ Finset.univ.filter (dims.On · i), fun z =>
        ∫ᶻ v : Part → J, if v (dims.part i) = j then
          aw.W e (s, t) v • Trade.WM o u n s t e (aw.line e (s, t) v) (dims.part i) z
        else 0 ∂tabZ _) = 0

structure Coupons (d : Desk o n) : Prop where
  award {U x} : Basket o.g n U → OK n U x → ∀ us : Finset (Packet b.page),
    (∀ u ∈ us, Incumbent o n.date.val u) →
    ∃ J, ∃ aw : Award o.a n J, Prize d U x aw ∧ ∀ u ∈ us, Redeems d U x aw u
  mask {U x u} : Basket o.g n U → OK n U x → Incumbent o n.date.val u →
    ∀ s ∉ U, ∀ t, d.pay u x (s, t) = 0

/-! ## Response laws -/

/-- Leading feature bite for inputs supported on polarization zero of
feature transactions (`White`). Uses the diagonal in active slot coordinates. -/
def leading {a : Atlas b} (n : Node b.page) (W : Sw a n) (s : Session a) : IOU :=
  fun z => ∑ e ∈ Finset.univ.filter dims.Feature,
    W e 0 (s, 0) (fun i => a.scores s.cell (n.ray (dims.hit e i)) z) •
      (fun α => KC.ofK (a.badge s.cell n none e 0 α))

structure Law (d : Desk o n) (U : Set (Session o.a)) : Prop where
  pay_lift {u x} : Incumbent o n.date.val u → OK n U x → LiftsPacket (d.pay u x)
  pay_add {u x y} : Incumbent o n.date.val u → OK n U x → OK n U y →
    d.pay u (x + y) = d.pay u x + d.pay u y
  miss_add {u x y} : Incumbent o n.date.val u → OK n U x → OK n U y →
    d.miss u (x + y) = d.miss u x + d.miss u y
  miss_shape {u x} : Incumbent o n.date.val u → OK n U x →
    OpenOK n U (d.miss u x)
  miss_price {u x q} : Incumbent o n.date.val u → OK n U x → Price q x →
    Price (q - fee b) (d.miss u x)
  miss_lip {u u' x q r} : Incumbent o n.date.val u → Incumbent o n.date.val u' →
    OK n U x → Price q x → Price r (u - u') →
    Price (q + r - fee b) (d.miss u x - d.miss u' x)
  /-- Criterion to already clear all missing equations from feature transactions. -/
  miss_vanish {u W} : Incumbent o n.date.val u → SpanOK n U W → White n W →
    (∀ s ∈ U, ∀ t e, dims.Feature e → ∀ f, (∀ i, Tender b n.date.val (f i)) →
      Trade.WM o u n s t e f = 0) →
    d.miss u (W, 0) = 0
  /-- Missing-equation solve (without any feature inputs). -/
  solve {u M q} : Incumbent o n.date.val u → OpenOK n U M → Price q M →
    ∃ x, OK n U x ∧ Filler n x.1 ∧ Price (q - fee b) x ∧ d.miss u x = M
  /-- Simultaneous solve on the loom, at pilot. We also ask for an older
  response, modulo the linearized operator on a compact correction. -/
  solve_loom {f : Session o.a → Packet b.page} {q} : n.kind = .loom →
    LiftsPacket f → (∀ s ∉ U, f s = 0) →
    (∀ s ∈ U, Packs o (s.pod n) 0 (f s) ∧ divNom o.rig (f s) = 0) →
    Price q f →
    ∃ x h, OK n U x ∧ Price (q - fee b) x ∧ d.miss 0 x = 0 ∧
      LiftsPacket h ∧ (∀ s ∉ U, h s = 0) ∧ Price (q - fee b) h ∧
      ∀ s ∈ U, Packs o (s.pod n) 0 (h s) ∧
        d.pay 0 x (s, 0) + libra o.rig (h s) = f s
  bite_add {W W'} : n.kind = .pair →
    SpanOK n U W → White n W → SpanOK n U W' → White n W' →
    d.bite (W + W') = d.bite W + d.bite W'
  bite_petal {W} : n.kind = .pair → SpanOK n U W → White n W →
    Petal n U (d.bite W)
  bite_near {W q} : n.kind = .pair → SpanOK n U W → White n W → Price q W →
    ∀ s ∈ U, ∀ z, o.a.Wax s.cell n (n.date.val + 0.2) z →
      Price (q + 0.9 * b.i 11) (d.bite W s z - leading n W s z)
  bite_roll {W} : n.kind = .pair → SpanOK n U W → White n W →
    ∀ s ∈ U, ∀ r arm, n.prev? = some (r, arm) →
      d.pay 0 (W, 0) (s, 0) =
        rollTT o (s.pod n) r s.parent ((KC.ofK (s.normer n))⁻¹ • d.bite W s)

end

class Theory [Charter] : Prop where
  desk [Zoom] {i z o} : Office.Honest i z o → ∀ n, 0 < n.date.val →
    (n.kind = .loom ∨ n.kind = .pair) →
    ∃ d : Desk o n, Coupons d ∧ ∀ U, Basket o.g n U → Law d U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac
