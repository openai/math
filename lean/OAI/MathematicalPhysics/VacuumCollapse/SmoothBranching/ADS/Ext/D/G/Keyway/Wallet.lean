module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Vestibule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.GradeFestival
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayWharf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Screen

/-!
# Wallet

Terms for doing business on the annulus in one era.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Classical Matrix

open T.Glide Head Geo DSL Lyre E Grade Grade.Therapy

section

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Pen.Press] [Flute] [E.Size]

abbrev exhibit (i : Issue) : Grade.Reel i.y :=
  ⟨i.concert.picture,i.reel⟩

/-- One demand from a fixed band; `optical` budgets extra accuracy when
we also want optical work, not just a physical correction. -/
structure Order {i : Issue} (o : Clinic i) where
  band : Band i.menu
  d : Dose
  v : File i.y
  optical : Bool

variable {i : Issue} {o : Clinic i}

namespace Order

variable (t : Order o)

abbrev h : Hue i.menu := toLex (t.band,t.d.k)

structure Valid (z : Slip) : Prop where
  settings : Settings i z t.d
  patient : o.Patient z (exhibit i) t.d.r t.v
  long : t.optical = false → t.band = 0

abbrev region := hot i (exhibit i) t.d.r t.d.a

/-- Width and active weather, and range and deck conditions. These
apply both to metric and energy invoices; decks are proper rigid motions. -/
structure Crisp (f : Sky → MF) : Prop where
  symm (a x) : (f a x).IsSymm
  width : UniformZ (Campaign.width i.y) (Function.uncurry f)
  active : Active i (exhibit i) t.d.r f
  deck {a c φ} : Campaign.Dance i a c φ → f a = φ.pull (f c)

abbrev price : ℝ := t.d.q - buffer i.y / 10

structure Note (f : Sky → MF) : Prop extends t.Crisp f where
  price : Price t.price f
  support {a x} : f a x ≠ 0 → x ∈ t.region

def fee (_ : Order o) (f : Sky → MF) : Sky → MF :=
  fun a => Raw.L i.h.lam (o.venue a) (f a)

end Order

structure Wallet (t : Order o) where
  g : Wharf i
  shop : Shop (Keys i.y)
  bought : Invoice → Prop

namespace Wallet

variable {t : Order o} (w : Wallet t)

abbrev y := w.g.yard
abbrev b : Booth i.menu := ⟨w.shop,w.y,i.post⟩

/-- Slide conditions used for decks. -/
def link (i : Issue) (a c : Sky) (t z : K) : Prop :=
  (Beat .entered i.y.time i.h.mz (a-c) ∧ t = 0 ∧ z = 0) ∨
  ((a-c) 2 = 0 ∧ t = (a-c) 0 ∧ z = (a-c) 1)

def slide (i : Issue) (a b : K) (h : Hue i.menu) (l : Launch K) : Launch K :=
  let s := i.base.b.spindle h
  l + s.delta (s.center l) (i.drift a b).1 (i.drift a b).2

/-- A coupon can be used for sending a single ink, on one two- or
24-wave ticket. -/
structure Sent {n} (g : Ticket i.menu n) (J : SkyInk) : Prop where
  send : w.g.Send (g.leaf t.h g.mark) J
  price (σ l v) : |v| ≤ 2 → Price (-(tariff i.menu i.y.f).p) (J σ l v)
  deck {σ ρ a z} : link i σ ρ a z → ∀ x ∈ w.y.patch t.h, ∀ r,
    w.y.Witness t.h x r → ∀ v, |v| ≤ 2 →
      J ρ (slide i a z t.h r.1) v = J σ r.1 v
  support {σ x r v} : x ∈ w.y.patch t.h → w.y.Witness t.h x r →
    |v| ≤ 2 → w.y.tint t.h r ≠ 0 → J σ r.1 v ≠ 0 → x ∈ t.region

def Light (q : ℝ) (f : Sky → OH) : Prop :=
  ∀ σ, ∀ p ∈ w.b.Ω, Price q (f σ p)

structure Value (p : Invoice) : Prop where
  crisp : t.Crisp p.1
  energy : Price (t.d.q - 2*buffer i.y) p.1
  light : w.Light (t.d.q - 2*media i.y) p.2

/-- Indeed, bought invoices can be cashed at the clinic. The accuracy
is tailored to the task. -/
structure Cash (p : Invoice) (E : Sky → MF) (J : Sky → OH) : Prop where
  light : w.Light (t.d.q - 2*media i.y) J
  fit : Price (t.d.q + 2000*buffer i.y) (E - plus p.1)
  optics : t.optical = true →
    Price (t.d.q + 200*media i.y) (E - plus p.1) ∧
    w.Light (t.d.q + 200*media i.y) (J - plus p.2)

/-- The cartesian aperture through a slanted test. -/
abbrev iris (i : Issue) (u p : K4) :=
  disc (tariff i.menu i.y.f).h (i.ann.pocketChart u, p)

structure Open (u p : K4) : Prop where
  aperture : iris i u p ⊆ w.b.Ω
  χ (σ) : ∀ v ∈ iris i u p, (w.b.stove.dev σ).χ v = 1
  ether {f} : w.b.hearth.ether f → ∀ σ, Hol (f σ) (iris i u p)

structure Good (z : Slip) : Prop where
  valid : w.g.Valid
  active : w.g.Active i.reel t.d.r
  legacy : Campaign.Legacy i z w.b.oracle
  nominal : w.b.nominal = w.b.oracle.venue
  venue : o.venue = w.b.nominal
  lambda : Price (-w.y.skin.fee) (i.h.lam : KC)
  next : i.y.page.Next z.page
  rate : z.x = i.y.f
  slit {u p} : u ∈ i.ann.pocketBand → Fuzzy |u 2| (10*i.y.nextDial.Hdiam) →
    Ark.Plain i.y p → Ark.Slant i.y i.ann u p → w.Open u p
  zero : w.bought 0
  add {p q} : w.bought p → w.bought q → w.bought (p+q)
  value {p} : w.bought p → w.Value p
  metric {f} : t.optical = false → t.Note f → w.bought (t.fee f, 0)
  coupon {n} {g : Ticket i.menu n} {J} :
    w.Sent g J → ∃ p, w.b.Receipt t.h g J p ∧
      ∀ c : KC, Price t.price c → w.bought (c • p)
  collect {p} : w.bought p → ∃ r, o.Change (exhibit i) t.d.r t.d.a r ∧
    w.Cash p
      ((o.out (t.v+r)).eff - (o.out t.v).eff)
      ((o.out (t.v+r)).J - (o.out t.v).J)

end Wallet

def Open (o : Clinic i) (z : Slip) : Prop :=
  ∀ t : Order o, t.Valid z → ∃ w : Wallet t, w.Good z

end

class Theory [Request] [Design] [Forecast] [Camera] [Pen.Press] [Flute] [E.Size] : Prop where
  therapy [Zoom] {i : Issue} (o : Clinic i) (z : Slip) :
    (∀ x ∈ hall i, Price 0 (i.ann.gCart x)) → Open o z → Therapy o z (exhibit i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
