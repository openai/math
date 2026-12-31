module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemKT

/-!
# KT calculus

Reflecting proof, cell mechanics. Contract for doing operations on single cells,
**independently** of the choice of profiles.

* Closure, Fit operations, covariance, arc and lifting properties.
* Elementary KT calculus and arc stability of the KT inverse.
* Rotation covariance; the inverse at a nearly axial cell respects
  the tilt gains, by comparison with a cell with exact symmetry.

Many facts are intended to be used by (possibly chaining)
wallet-ball calculus. For example, on a specified fit space,
the contract provides both a price rule and arc preservation under `Bud.G`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

variable [Through]

namespace Bud

/-- Fit in some deck. -/
def Air (x : Bud) : Prop :=
  ∃ C primary p ext, DeckOK C primary p ∧ ext ≤ primary ∧ x.Fits C ext p

/-- A compensated dilation close to the identity. -/
def Mild (a : K) : Prop := Price 1000 (a - 1)

/-- Operations at a single fit space. -/
structure Sky (C : Canopy) (ext : Bool) (p : ℝ) : Prop where
  cash : IsWallet fun r x => Fits C ext p x ∧ Price r x
  finite {x} : Fits C ext p x → ∃ r, Price r x
  mono {x} : Fits C ext p x → ∀ {ext' q}, ext ≤ ext' → p ≤ q → Fits C ext' q x
  G {x} : Fits C ext p x → Sheaf.Fits C ext p x.G
  pot {x} : Fits C ext p x → EvenZ p x.pot
  act {x} : Fits C ext p x → ∀ r α,
    Fits { C with frm := r * C.frm } ext p (act r α x)
  dil {x} : Fits C ext p x → ∀ {a}, Mild a → Fits C ext p (dil a x)

  arc {x : K → Bud} {r} : (∀ z ∈ delta, Fits C ext p (x z)) →
    Arc x → (∀ z ∈ delta, Price r (x z)) →
    Arc (fun z => (x z).G) ∧ Arc (fun z => (x z).pot) ∧ Arc (fun z => (x z).stress)
  arc_dil {x : K → Bud} {r} : (∀ z ∈ delta, Fits C ext p (x z)) →
    Arc x → (∀ z ∈ delta, Price r (x z)) →
    ∀ {a}, Arc a → (∀ z ∈ delta, Mild (a z)) →
    Arc (fun z => Bud.dil (a z) (x z))
  tilt {x h wind r} : r ≤ 0 → Fits C ext p x → Price r x → Tilt r h wind x →
    (High (c 33) h → ∀ θ, Fits C ext p (turn wind θ x)) →
    Sheaf.Tilt (10 * r - c 34) h wind x.G ∧
    PriceTilt (10 * r - c 34) (h ^ 2) x.stress ∧
    ∀ {a}, Mild a → Tilt (10 * r - c 34) h wind (Bud.dil a x)

/-- Bounds and covariance identities. -/
structure Solo (x : Bud) : Prop where
  price {q} : Price q x → q ≤ 0 → Price (10 * q - c 25) (x.G, x.pot, x.stress)
  act_price {q} : Price q x → ∀ r α, Price q (act r α x)
  G_act (r α) : (act r α x).G = Sheaf.act r α x.G
  G_dil {a} : Mild a → (dil a x).G = a⁻¹ • Sheaf.dil a x.G
  stress_turn (wind θ) : (turn wind θ x).stress = x.stress
  stress_dil {a} : Mild a → (dil a x).stress = a * x.stress
  dil_price {q} : Price q x → q ≤ 0 → ∀ {a}, Mild a →
    Price (10 * q - c 25) (dil a x)

end Bud

namespace Mem.Stem

open Classical in
/-- At a ready stem. -/
structure Exam (s : Stem) (ext : Bool) (p : ℝ) : Prop where
  geoCol (i k) : Sheaf.Fits s.can ext p (s.geoCol i k)
  phCol (i) : Sheaf.Fits s.can ext p (s.phCol i)
  price : Price (-(c 27 : ℝ)) (s.geoCol, s.phCol, s.ears)
  out (lock) {a : Aux} : a.Fits s.can ext p → (s.out lock a).Fits s.can ext p
  out_price (lock) {a : Aux} {q} :
    a.Fits s.can ext p → Price q a → Price (q - c 27) (s.out lock a)
  out_add (lock) {a b : Aux} :
    a.Fits s.can ext p → b.Fits s.can ext p →
    s.out lock (a + b) = s.out lock a + s.out lock b
  out_smul (lock) {a : Aux} :
    a.Fits s.can ext p → ∀ t : K, s.out lock (t • a) = t • s.out lock a
  -- Covariance
  out_act (lock) {a : Aux} :
    a.Fits s.can ext p → ∀ r α,
    (s.act r α).out lock (a.act r α) = (s.out lock a).act r α
  geoCol_act (r α i k) : (s.act r α).geoCol i k = Sheaf.act r α (s.geoCol i k)
  phCol_act (r α i) : (s.act r α).phCol i = Sheaf.act r α (s.phCol i)
  -- Ears and pins near s (fixed canopy), for wallet calculus.
  mass {y : Bud} : y.Fits s.can ext p →
    difZ Bud.σ s.toBud y =
      (∑ i ∈ Finset.univ.erase (0 : Clr), if s.Active i then s.dEars y i else 0) +
      y.lam * s.ears 0
  near_price {x : Bud} : x.Fits s.can ext p → Price (c 26) (x - s.toBud) →
    Price (-(c 27 : ℝ)) ((s.put x).ears, (s.put x).pins)
  near_arc {x : K → Bud} :
    (∀ z ∈ delta, (x z).Fits s.can ext p) →
    Arc x → (∀ z ∈ delta, Price (c 26) (x z - s.toBud)) →
    Arc (fun z => ((s.put (x z)).ears, (s.put (x z)).pins))

/-- Additional size conditions on output columns and backward KT system.
The time and dilation columns are scalars under rotations about
the frame axis. -/
structure Sharp (s : Stem) (primary ext lock : Bool) (p : ℝ)
    (h : K) (wind : Word) : Prop where
  tip : s.toBud.Tilt (-(c 34 : ℝ)) h wind
  geo0 (i) : Sheaf.Tilt (-(c 34 : ℝ)) h wind (s.geoCol i 0)
  geo1 (i) : Sheaf.Tilt (-(c 34 : ℝ)) h wind (s.geoCol i 1)
  ph (i) : Sheaf.Tilt (-(c 34 : ℝ)) h wind (s.phCol i)
  back {b : Aux} {q} :
    b.Fits s.can ext p → Price q b → b.Tilt q h wind →
    (s.back primary lock b).Tilt (q - c 34) h wind
  turn_fit : High (c 33) h → ∀ {p' x}, p ≤ p' → Tier p' →
    Bud.Fits s.can ext p' x → ∀ θ, Bud.Fits s.can ext p' (x.turn wind θ)

/-- Varying stems. -/
structure Travels (s : K → Stem) (primary ext : Bool) (p : ℝ) : Prop where
  cols : Arc (fun z => ((s z).geoCol, (s z).phCol, (s z).ears))
  out {a : K → Aux} {r} :
    (∀ z ∈ delta, (a z).Fits (s z).can ext p) →
    Arc a → (∀ z ∈ delta, Price r (a z)) →
    ∀ lock, Arc (fun z => (s z).out lock (a z))
  back {lock} : lock ≤ (!primary) →
    (∀ z ∈ delta, (s z).Perfect primary p) →
    ∀ {b : K → Aux} {r},
      (∀ z ∈ delta, (b z).Fits (s z).can ext p) →
      Arc b → (∀ z ∈ delta, Price r (b z)) →
      Arc (fun z => (s z).back primary lock (b z))

end Mem.Stem

namespace Mem

class CellarTheory : Prop where
  sky {C primary p ext} :
    DeckOK C primary p → ext ≤ primary → Bud.Sky C ext p
  solo {x : Bud} : x.Air → x.Solo
  joint {P R : Type} [Reps P R] {U : Set P} {x : P → Bud} {q} :
    (∀ y ∈ U, (x y).Air) →
    Bud.Joint x U → (∀ y ∈ U, Price q (x y)) →
    Sheaf.Joint (fun y => (x y).G) U ∧
    LiftsOn (fun y : P × KS2 => (x y.1).pot y.2) {y | y.1 ∈ U} ∧
    LiftsOn (fun y => (x y).stress) U ∧
    ∀ {a : P → K}, LiftsOn a U → (∀ y ∈ U, Bud.Mild (a y)) →
      Bud.Joint (fun y => (x y).dil (a y)) U

  exam {s : Stem} {primary p ext} :
    s.Ready primary p → ext ≤ primary → s.Exam ext p
  cols_joint {P R : Type} [Reps P R] {U : Set P} {s : P → Stem} :
    (∀ y ∈ U, ∃ primary p, (s y).Ready primary p) →
    Stem.Joint s U →
    (∀ i k, Sheaf.Joint (fun y => (s y).geoCol i k) U) ∧
    (∀ i, Sheaf.Joint (fun y => (s y).phCol i) U) ∧
    LiftsOn (fun y => (s y).ears) U
  out_joint {P R : Type} [Reps P R] {U : Set P} {s : P → Stem} {a : P → Aux} {q} :
    (∀ y ∈ U, ∃ primary p, (s y).Ready primary p ∧ (a y).Fits (s y).can primary p) →
    Stem.Joint s U → Aux.Joint a U → (∀ y ∈ U, Price q (a y)) →
    ∀ lock, Aux.Joint (fun y => (s y).out lock (a y)) U
  travels {s : K → Stem} {primary p ext} :
    ext ≤ primary → (∀ z ∈ delta, (s z).Ready primary p) →
    Arc s → (∀ z ∈ delta, Price (c 30) ((s z).chart - (s 0).chart)) →
    Stem.Travels s primary ext p
  sharp {s s₀ : Stem} {primary p ext lock h wind} :
    s.Perfect primary p → s₀.Perfect primary p → s₀.Pole wind →
    PriceTilt (-(c 32 : ℝ)) h (s.chart - s₀.chart) →
    ext ≤ primary → lock ≤ (!primary) → s.Sharp primary ext lock p h wind

end Mem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
