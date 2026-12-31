module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.LaunchFoundry

/-!
# Soft Einstein correction

The linearized Einstein equation with approximate source, at the working
day. Interface to the passage argument and Fefferman–Graham regularization
of ADS `gsoft`; also the pulse surgery used in `gfast`.

* `Agency.repair`: trade unwanted soft source for targets in the
  characteristic windows, plus a potential on the wall and associated
  metric variation.
* `Agent` (`Agency`'s auxiliary properties): wall-cutting, ray slots
  and flux.
* `Imprint` (`Press` interface): a weak passage over each slab.

We use compact variables, with a definite sign choice: new residual =
**original plus derivative applied to correction**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace SlabFG

open ZoomCalc AxK
open scoped Matrix

variable [Zoom]

/-- Compact spacetime tensor field. -/
abbrev Field4 := KV 4 → Sq 4 K

/-- Einstein variation. -/
abbrev vary (d : Day) : Field4 → Field4 :=
  WAction.dB omega d.g

/-- Residual divergence. -/
abbrev drain (d : Day) : Field4 → KV 4 → KV 4 :=
  resDiv omega d.g

/-- Compact field requirements at conormal rate r. -/
structure Suits (d : Day) (e : K) (r p : ℝ) (f : Field4) : Prop where
  fringe : Fringe (Mesh.wall r (d.booth.Ice e)).pad p f
  tiles : TilesOn d.booth.trueSpace (d.booth.Ice e) f
  symm : ∀ x ∈ d.booth.Ice e, (f x).IsSymm

/-- High fixed rate for loose regularity (after width below even the wall
unit there is no need to distinguish radial losses). -/
abbrev fineRate : ℝ := 1000 * HG

/-- Small debit for a repair. -/
abbrev debit (d : Day) : ℝ := d.k / 100000

def inwardJet (n : ℕ) (h : Field4) (x : KV 4) : Sq 4 K :=
  iterZ n h x (fun _ => -dr x)

/-- Wall jet for the potential. -/
def Prints (d : Day) (μ : KV 4 → Potential K) (h : Field4) : Prop :=
  ∀ x, z x = 0 → ∀ n ≤ 3,
    inwardJet n h x =
      if n = 3 then (6 : K) • Wall.stress d.seed.drum 0 μ x
      else 0

/-- The VV and VA entries vanish. (VV follows by nullness.) -/
def ClearRay (d : Day) (pen : Pencil K) (s : Bool) (x : KV 4) (h : Sq 4 K) : Prop :=
  ∀ v, pen.dq s x ⬝ᵥ v = 0 → pen.ray d.g s x ⬝ᵥ (h *ᵥ v) = 0

/-- A ray window. -/
def Strip (d : Day) (e : K) (t : Tilt) (s : Bool) (j : K) : Set (KV 4) :=
  d.booth.Ice e ∩ {x | d.booth.Opal j 0.6 ((d.fleet.pen t).q s x)}

/-! ## Repair -/

variable (d : Day)

/-- For use with the local wall extension: assume we can match wall data on
a *narrow* stencil. Only a weaker requirement on its regularity; no
sensitivity to the extension’s choice. -/
def Markable (μ : KV 4 → Potential K) (q : ℝ) : Prop :=
  ∃ (v : Field4) (p : ℝ),
    Prints d μ v ∧
    Fringe (Mesh.wall (3 * σG) (Yard ∩ Foam (1/4))).pad p v ∧
    ∀ x ∈ Yard ∩ Foam (1/4), (v x).IsSymm ∧ Price q (vary d v x)

/-- The outgoing target in the **even** windows. -/
structure Target (e : K) (r p q : ℝ) (f : Field4) : Prop where
  stored : Stored p r d.booth.trueSpace f
  symm : ∀ x, (f x).IsSymm
  hole : ∀ x, z x ≤ mon r → f x = 0
  support : ∀ x ∈ d.booth.Ice e, f x ≠ 0 →
    ∃ j ∈ d.booth.ringZ, IntK (j/2) ∧ d.booth.Opal j 0.05 (d.pencil.q true x)
  clear : ∀ x ∈ d.booth.Ice e, ClearRay d d.pencil true x (f x)
  small : ∀ x ∈ d.booth.Ice e, Price q (drain d f x)

/-- Repair output. -/
structure Trade (e : K) (r p : ℝ) (f : Field4) (μ : KV 4 → Potential K) : Prop where
  stored : Stored (p - debit d) r d.booth.trueSpace μ
  soft : ∀ x, (μ x).2 = 0
  output : Markable d μ (p + 0.60 * d.k) →
    ∃ (h g : Field4),
      Suits d e r (p - debit d) h ∧
      Prints d μ h ∧
      Target d e r (p - debit d) (p + 0.50 * d.k) g ∧
      ∀ x ∈ d.booth.Ice e, Price (p + 0.50 * d.k) (f x + vary d h x - g x)

/-! ## Additional tools -/

open Set

structure Agent : Prop where
  /-- Cut a metric variation off on the inside of a wall stencil,
  preserving the Einstein variation to high price. -/
  cut {e h h' : K} {r p q : ℝ} {g : Field4} :
    e ∈ Icc d.ret 1 → 1/2 ≤ h' → h' < h → h ≤ 1 → Low 0 (h-h') →
    r ∈ Icc σG (3 * σG) → Suits d e r p g →
    (∀ x, z x = 0 → ∀ n ≤ 3, inwardJet n g x = 0) →
    (∀ x ∈ d.booth.Ice e, x ∈ Foam h → 0 ≤ z x → Price q (vary d g x)) →
    ∃ β : Field4,
      Suits d e r (p - debit d) β ∧
      (∀ x ∈ d.booth.Ice e, x ∈ Foam h' → β x = 0) ∧
      (∀ x ∈ d.booth.Ice e, x ∉ Foam h → β x = g x) ∧
      (∀ x ∈ d.booth.Ice e, 0 ≤ z x → Price (q - debit d) (vary d (β - g) x))

  /-- Immunity of VV, VA to a variation by null square. -/
  immune {e j : K} {t : Tilt} {s : Bool} {x : KV 4} {a : KV 4 → K} :
    e ∈ Icc d.ret 1 → IntK j → x ∈ Strip d e t s j → 0 < z x → HolAt a x →
    ClearRay d (d.fleet.pen t) s x
      (vary d (fun y => a y • KerrK.square ((d.fleet.pen t).dq s y)) x)

  /-- Flux estimate. -/
  flux {e j : K} {t : Tilt} {s : Bool} {f : Field4} {p q : ℝ} :
    e ∈ Icc d.ret 1 → IntK j →
    Fringe (Mesh.disc fineRate (Strip d e t s j)).pad p f →
    (∀ x ∈ Strip d e t s j, (f x).IsSymm) →
    (∀ x ∈ Strip d e t s j, z x = 0 → ∀ n ≤ 4, inwardJet n f x = 0) →
    (∀ x ∈ Strip d e t s j, 0 < z x → ∀ v w,
      (d.fleet.pen t).dq s x ⬝ᵥ v = 0 → (d.fleet.pen t).dq s x ⬝ᵥ w = 0 →
      v ⬝ᵥ (f x *ᵥ w) = 0) →
    (∀ x ∈ Strip d e t s j, 0 < z x → Price q (drain d f x)) →
    (∀ x ∈ Strip d e t s j, 0 ≤ z x → Price (q - debit d) (f x))

  /-- The variation preserves conormal rate. -/
  vary_suits {e : K} {r p : ℝ} {h : Field4} :
    e ∈ Icc d.ret 1 → r ∈ Icc σG (3 * σG) → Suits d e r p h →
    Suits d e r (p - 1) (vary d h)

  /-- Given support away from the wall, isotropic regularity. -/
  no_fuzz {e : K} {r p : ℝ} {h : Field4} :
    e ∈ Icc d.ret 1 → r ∈ Icc σG (3 * σG) → Suits d e r p h →
    (∀ x ∈ d.booth.Ice e, z x ≤ mon r → h x = 0) →
    Fringe (Mesh.disc r (d.booth.Ice e)).pad p h

  /-- Approximate Bianchi identity. -/
  drain_vary {e : K} {p : ℝ} {h : Field4} :
    e ∈ Icc d.ret 1 →
    Fringe (Mesh.disc fineRate (d.booth.Ice e)).pad p h →
    (∀ x ∈ d.booth.Ice e, (h x).IsSymm) →
    ∀ x ∈ d.booth.Ice e, Price (p + d.k - debit d) (drain d (vary d h) x)

/-- The soft repair property at a stage. -/
structure Agency : Prop extends Agent d where
  repair {e e' : K} {r r' p : ℝ} {f : Field4} :
    d.ret ≤ e → e < e' → e' ≤ 1 → Low 0 (e'-e) →
    σG ≤ r → r < r' → r' ≤ 3 * σG → d.k ≤ p →
    Suits d e r p f →
    (∀ x ∈ d.booth.Ice e, x ∈ Foam (1/2) → f x = 0) →
    (∀ x ∈ d.booth.Sea e, Price (p + 0.60 * d.k) (drain d f x)) →
    ∃ μ, Trade d e' r' p f μ

/-! ## Unfolded slabs

To work on all slabs at once we unfold them, shifting them apart by many
periods so even the widened slabs are well separated. Each slab will be
used on a shorter passage inside. The shift is by a whole number of
periods, allowing us to use the metric unchanged.
-/

def stamp (j : K) : K :=
  d.booth.center j + j * 100 * d.booth.period

def book : K :=
  (1 + 100 * d.booth.beats) * d.booth.period

def bookPer : KV 4 := vec4 (book d) 0 0 0

def window (j lo hi : K) : Set K :=
  {t | ∃ δ, High 0 δ ∧ t - stamp d j ∈ Icc (lo - δ) (hi + δ)}

def plate (lo hi : K) : Set K :=
  {t | ∃ j, IntK j ∧ t ∈ window d j lo hi}

def tube (e lo hi : K) : Set (KV 4) :=
  d.booth.Ice e ∩ {x | x 0 ∈ plate d lo hi}

/-- A force on the unfolded slabs, with early switch-on and a hole at the wall. -/
structure Paper (e : K) (r p : ℝ) (f : Field4) : Prop where
  stored : Stored p r (bookPer d) f
  symm : ∀ x, (f x).IsSymm
  hole : ∀ x, z x ≤ mon r → f x = 0
  early : ∀ x, x 0 ∈ plate d (-100) (-90) → f x = 0
  small : ∀ x ∈ tube d e (-100) 100, Price (p + 0.58 * d.k) (drain d f x)

/-- Anisotropic hoods: angular/time rate r, radial rate u **relative to z**.
Used at z positive, 0 ≤ r ≤ u. `cost` parameter adjusts for the smallest
radial depth considered. It is not used in `Mesh.pad`. -/
def raw (r u cost : ℝ) (s : Set (KV 4)) : Mesh (KV 4) where
  s := s
  hood x := {y | High r (y - x) ∧ High u ((z y - z x) / z x)}
  cost := cost
  self _ := ⟨by rw [sub_self]; exact .zero, by rw [sub_self, zero_div]; exact .zero⟩

def surface (e : K) : Set (KV 4) :=
  tube d e (-99) 99 ∩ {x | 0 < z x}

/-- A weak solution: without regularity to the wall.
The duration leaves room for disc tests and propagation. -/
structure Draft (e : K) (r p : ℝ) (f h : Field4) : Prop where
  tiles : TilesOn (bookPer d) (surface d e) h
  symm : ∀ x ∈ surface d e, (h x).IsSymm
  early : ∀ x ∈ surface d e, x 0 ∈ plate d (-99) (-95) → h x = 0
  fringe : Fringe (raw r r 0 (surface d e)).pad (p - d.tickCost)
    (fun x => (z x)⁻¹ • h x)
  solved : ∀ x ∈ surface d e, Price (p + 0.56 * d.k) (f x + vary d h x)

/-- Weak passage solver property. -/
structure Imprint : Prop where
  press {e e' : K} {r p : ℝ} {f : Field4} :
    d.ret ≤ e → e < e' → e' ≤ 1 → Low 0 (e'-e) →
    r ∈ Icc σG (3 * σG) →
    Paper d e r p f → ∃ h, Draft d e' r p f h

end SlabFG
end

namespace Foundry

variable [Request] [Design] [Block] [Foundry]

class Press : Prop where
  established : DayEstablished model SlabFG.Imprint

class Slab : Prop where
  established : DayEstablished model SlabFG.Agency

end Foundry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
