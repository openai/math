module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Cabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Scope.HearScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields

/-!
# Calculus for matched profiles

For ADS qscreen. `HearTheory` covers
* Through-domain estimates (the definitions include halos)
* Algebra, limits and differentiation
* Refinements of profile parameters
* Sufficient conditions to check prices using bands at the two ends,
  rather than the full range of radii

Splitting and matching get a separate API.

Single-plan results can be read off using singleton families. Most
operations are stated at the family level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

open Hear

namespace Hear

/-- The subset needed for testing prices. The outer band consists of
points at a radius not smaller than d^D (in valuation). The inner band
is similarly limited by a maximal radius in inner units. -/
def Test (m : K) (D : ℝ) (x : KV 4) : Prop :=
  Price (-D) (rhoDisk x)⁻¹ ∨ m ≠ 0 ∧ Price (-D) (rhoDisk x / m)

end Hear

namespace Range

/-- Singleton family. -/
def single (R : Range) (σ : Speed) : Scope Unit where
  F := Family.singleton R.P R.k
  Q _ := R.Q
  w := R.w
  T := R.T
  σ _ := σ
  sync _ _ _ := False

end Range

namespace Scope

/-- Through-domain (definitionally the same for every range of a scope). -/
def thru {X : Type} (S : Scope X) (m : K) : Set (KV 4) :=
  {x | 0 < rhoDisk x ∧
       (3 * m ≤ rhoDisk x ∨ High S.w ((rhoDisk x - 3 * m) / rhoDisk x))} ∩
    kThick (2 * S.F.k) kTube

/-- Refinement along `f` of parameters for ordinary matched profiles.
Between valid families, with heat permitted to increase as well.
Includes in particular restriction to a subfamily. -/
structure Adapt {X RX Y RY : Type} [Reps X RX] [Reps Y RY]
    (S : Scope X) (S' : Scope Y) (f : Y → X) : Prop where
  mapsTo : Set.MapsTo f S'.F.dom S.F.dom
  lifts : LiftsOn f S'.F.dom
  paths {a h} : S'.F.paths a h → S.F.paths (fun z => f (a z)) h
  sync {a b r} : S'.sync a b r → S.sync (f a) (f b) r
  k : S.F.k ≤ S'.F.k
  width : S.w ≤ S'.w
  buffer : Price 0 (S.T / S'.T)
  axes {a} : a ∈ S'.F.dom → S'.Q a = S.Q (f a)
  plan {a} : a ∈ S'.F.dom → (S'.F.plan a).Refines (S.F.plan (f a))

end Scope

namespace HearAPI

local macro "∀shape " A:ident ", " e:term : term =>
  `(∀ {$A B : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A B] [AddCommGroup B] [Module ℝ B] [RepsCart $A B], $e)
local macro "∀scope " X:ident S:ident ", " e:term : term =>
  `(∀ {$X R : Type} [Reps $X R] {$S : Scope $X}, $e)
local macro "∀field " X:ident S:ident m:ident j:ident v:ident A:ident u:ident ", " e:term : term =>
  `(∀scope $X $S, ∀shape $A, ∀ {$m : K} {$j $v : ℝ} {$u : $X → TField $A}, $e)

/-! ## Geometry -/

class Areas : Prop where
  fieldSet_ftn : fieldSet ftn = shell gate 1
  hot {R : Range} {j} : R.Valid j → (hot R.P j).Valid R.k
  b_pos {R : Range} {j} : R.Valid j → ∀ t, 0 < b R.P.s j t
  inv_b {R : Range} {j} : R.Valid j → ∀ t, Price (-j - R.k) (b R.P.s j t)⁻¹
  gap {R : Range} {j m} :
    R.Valid j → Mass m → ∀ t, Neck.Gap (gapScale R.P.s m R.T j t)
  field_subset (R : Range) (m) :
    fieldSet m ⊆ R.thru m
  spot_subset {R : Range} {j} :
    R.Valid j → ∀ m, R.spot m j ⊆ R.thru m
  spot_tube {R : Range} {j} :
    R.Valid j → ∀ m, R.spot m j ⊆ kTube
  spot_time {R : Range} {j m} :
    R.Valid j → ∀ x ∈ R.spot m j, ∀ t ∈ timeDisc R.P (x 0),
      ktx t (space x) ∈ R.spot m j
  spot_near {R : Range} {j m} :
    R.Valid j → Mass m → ∀ x ∈ R.spot m j, ∀ y ∈ earDisc R.w x,
      ktx (x 0) y ∈ R.spot m j
  spot_wide {R : Range} {j m} :
    R.Valid j → Mass m → ∀ x ∈ R.spot m j, High 0 (yRat m R.T x) →
      ∀ y ∈ earDisc R.P.p x,
        ktx (x 0) y ∈ R.spot m j ∧ High 0 (yRat m R.T (ktx (x 0) y))
  thick {R : Range} {j} :
    R.Valid j → kThick (R.w + life) (R.thru ftn) ⊆ R.thru ftn
  ray_mem {R : Range} {j m} :
    R.Valid j → Mass m → ∀ t n, ∀ ξ ∈ Neck.belt (gapScale R.P.s m R.T j t),
      ktx t ((b R.P.s j t * ξ / 2) • (n : KS2).1) ∈ R.spot m j ∩ fieldSet m

/-! ## Through properties -/

class Outlook : Prop where
  perT : ∀shape A, ∀ {R : Range} {m j v} {u : TField A},
    R.FieldOK m j v u → R.Valid j → Mass m → PerT u (R.thru m)
  deck_thru : ∀shape A, ∀ {R : Range} {m j v} {u : TField A},
    R.FieldOK m j v u → R.Valid j → Mass m → DeckT u (R.thru m)
  price_thru : ∀shape A, ∀ {R : Range} {m j v} {u : TField A},
    R.FieldOK m j v u → R.Valid j → Mass m → ∀ θ x, x ∈ R.thru m → Price v (u θ x)
  lifts : ∀shape A, ∀ {R : Range} {m j v} {u : TField A},
    R.FieldOK m j v u → R.Valid j → Mass m →
    LiftsOn (Function.uncurry u) (Set.univ ×ˢ R.thru m)
  regularZ : ∀shape A, ∀ {R : Range} {j v} {u : TField A},
    R.Full j v u → R.Valid j →
    RegularZ (R.w + life) (Function.uncurry u) (Set.univ ×ˢ R.thru ftn)
  /-- Hol through any halo point. On the outer face this does not ask
  for a uniform radius all the way toward zero. -/
  germ : ∀shape A, ∀ {R : Range} {m j v} {u : TField A},
    R.FieldOK m j v u → R.Valid j → Mass m → ∀ x ∈ R.thru m,
    ∃ d : ℝ, disc d x ⊆ R.thru m ∧
      ∀ θ, Hol (Function.uncurry u) (disc d θ ×ˢ disc d x)
  /-- To test a price, enough to check on bands.
  The bands need not cover the domain. -/
  sentinel : ∀shape A, ∀ {R : Range} {m j v} {u : TField A} {D v'},
    R.FieldOK m j v u → R.Valid j → Mass m →
    2 * R.k < D → (m ≠ 0 → High (-D) R.T) →
    (∀ θ x, x ∈ fieldSet m → Test m D x → Price v' (u θ x)) →
    R.FieldOK m j v' u
  reprice : ∀shape A, ∀ {R : Range} {m j v} {u : TField A} {v'},
    R.FieldOK m j v u → R.Valid j → Mass m →
    (∀ θ x, x ∈ fieldSet m → Price v' (u θ x)) → R.FieldOK m j v' u

class Settings : Prop where
  valid_heat : ∀scope X S, ∀ {j j'},
    S.Valid j → Heat j' → S.Valid j'
  hot : ∀scope X S, ∀ {j},
    S.Valid j → (S.hot j).Valid
  valid_single {R : Range} {j σ} :
    R.Valid j → Price 0 σ → (R.single σ).Valid j
  knows_single {R : Range} {v u} :
    R.Knows v u → ∀ σ, (R.single σ).Knows v (fun _ => u)
  mantle_single : ∀shape A, ∀ {R : Range} {m j v} {u : TField A},
    R.Mantle m j v u → ∀ σ, (R.single σ).Mantle m j v (fun _ => u)
  field_single : ∀shape A, ∀ {R : Range} {m j v} {u : TField A},
    R.FieldOK m j v u → R.Valid j → Mass m →
    ∀ σ, (R.single σ).FieldOK m j v (fun _ => u)

class Unity : Prop where
  eval : ∀field X S m j v A u,
    S.FieldOK m j v u → S.Valid j → Mass m →
    ∀ a ∈ S.F.dom, (S.range a).FieldOK m j v (u a)
  agree : ∀field X S m j v A u,
    S.FieldOK m j v u → S.Valid j → Mass m →
    ∀ {a b r}, S.sync a b r → AgreeT r (u a) (u b) (S.thru m)
  joint : ∀field X S m j v A u,
    S.FieldOK m j v u → S.Valid j → Mass m →
    JointT u S.F.dom (S.thru m)
  /-- If the movement of axes is within the compact-part width
  and there is no rephasing, one can use ordinary pointwise arcs.
  (Not intended for larger movements.) -/
  arc : ∀field X S m j v A u, ∀ {a},
    S.FieldOK m j v u → S.Valid j → Mass m → S.F.paths a (fun _ => id) →
    (m ≠ 0 → ∀ z ∈ delta, High S.w (S.Q (a z) - S.Q (a 0))) →
    ∀ θ x, x ∈ S.thru m → Arc (fun z => u (a z) θ x)
  reprice : ∀field X S m j v A u, ∀ {v'},
    S.FieldOK m j v u → S.Valid j → Mass m →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Price v' (u a θ x)) →
    S.FieldOK m j v' u
  sentinel : ∀field X S m j v A u, ∀ {D v'},
    S.FieldOK m j v u → S.Valid j → Mass m →
    2 * S.F.k < D → (m ≠ 0 → High (-D) S.T) →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Test m D x → Price v' (u a θ x)) →
    S.FieldOK m j v' u

/-! ## Algebra -/

class CoreAlgebra : Prop where
  mono : ∀field X S m j v A u, ∀ {v'},
    S.Mantle m j v u → v' ≤ v → S.Mantle m j v' u
  congr : ∀field X S m j v A u, ∀ {u' : X → TField A},
    S.Mantle m j v u → S.Valid j → Mass m →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ (S.range a).spot m j → u a θ x = u' a θ x) →
    S.Mantle m j v u'
  const : ∀scope X S, ∀shape A, ∀ {m j v} {c : A},
    S.Valid j → Mass m → Price v c → S.Mantle m j v (fun _ _ _ => c)
  zero : ∀scope X S, ∀shape A, ∀ {m j v},
    S.Valid j → Mass m → S.Mantle m j v (fun _ _ _ => (0 : A))
  add : ∀field X S m j v A u, ∀ {u' : X → TField A},
    S.Mantle m j v u → S.Mantle m j v u' → S.Valid j → Mass m →
    S.Mantle m j v (fun a θ x => u a θ x + u' a θ x)
  neg : ∀field X S m j v A u,
    S.Mantle m j v u → S.Valid j → Mass m →
    S.Mantle m j v (fun a θ x => -u a θ x)
  sub : ∀field X S m j v A u, ∀ {u' : X → TField A},
    S.Mantle m j v u → S.Mantle m j v u' → S.Valid j → Mass m →
    S.Mantle m j v (fun a θ x => u a θ x - u' a θ x)
  smul : ∀field X S m j v A u, ∀ {q} {f : X → TField K},
    S.Mantle m j q f → S.Mantle m j v u → S.Valid j → Mass m →
    S.Mantle m j (q + v) (fun a θ x => f a θ x • u a θ x)
  coord : ∀field X S m j v A u,
    S.Mantle m j v u → S.Valid j → Mass m →
    ∀ i, S.Mantle m j v (fun a θ x => Cart.coord (u a θ x) i)
  of_coord : ∀field X S m j v A u, S.Valid j → Mass m →
    (∀ i, S.Mantle m j v (fun a θ x => Cart.coord (u a θ x) i)) →
    S.Mantle m j v u
  linear : ∀field X S m j v A u, ∀shape C,
    S.Mantle m j v u → S.Valid j → Mass m →
    ∀ L : A →ₗ[K] C, (∀ y, Price 0 y → Price 0 (L y)) →
    S.Mantle m j v (fun a θ x => L (u a θ x))
  of_item : ∀scope X S, ∀shape A, ∀ {m j v} {f : X → A},
    S.Valid j → Mass m → S.Item v f → S.Mantle m j v (fun a _ _ => f a)
  approx : ∀field X S m j v A u, S.Valid j → Mass m →
    (∀ p, ∃ g, S.Mantle m j v g ∧
      ∀ a ∈ S.F.dom, ∀ θ x, x ∈ (S.range a).spot m j → Price p (g a θ x - u a θ x)) →
    S.Mantle m j v u
  of_bell : ∀scope X S, ∀shape A, ∀ {m j v} {f : X → K → A},
    S.Valid j → Mass m → S.Bell v f →
    S.Mantle m j v (fun a _ x => f a (x 0))

class Algebra : Prop where
  mono : ∀field X S m j v A u, ∀ {v'},
    S.FieldOK m j v u → v' ≤ v → S.FieldOK m j v' u
  congr : ∀field X S m j v A u, ∀ {u' : X → TField A},
    S.FieldOK m j v u → S.Valid j → Mass m →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → u a θ x = u' a θ x) →
    S.FieldOK m j v u'
  const : ∀scope X S, ∀shape A, ∀ {m j v} {c : A},
    S.Valid j → Mass m → Price v c → S.FieldOK m j v (fun _ _ _ => c)
  zero : ∀scope X S, ∀shape A, ∀ {m j v},
    S.Valid j → Mass m → S.FieldOK m j v (fun _ _ _ => (0 : A))
  add : ∀field X S m j v A u, ∀ {u' : X → TField A},
    S.FieldOK m j v u → S.FieldOK m j v u' → S.Valid j → Mass m →
    S.FieldOK m j v (fun a θ x => u a θ x + u' a θ x)
  neg : ∀field X S m j v A u,
    S.FieldOK m j v u → S.Valid j → Mass m →
    S.FieldOK m j v (fun a θ x => -u a θ x)
  sub : ∀field X S m j v A u, ∀ {u' : X → TField A},
    S.FieldOK m j v u → S.FieldOK m j v u' → S.Valid j → Mass m →
    S.FieldOK m j v (fun a θ x => u a θ x - u' a θ x)
  smul : ∀field X S m j v A u, ∀ {q} {f : X → TField K},
    S.FieldOK m j q f → S.FieldOK m j v u → S.Valid j → Mass m →
    S.FieldOK m j (q + v) (fun a θ x => f a θ x • u a θ x)
  coord : ∀field X S m j v A u,
    S.FieldOK m j v u → S.Valid j → Mass m →
    ∀ i, S.FieldOK m j v (fun a θ x => Cart.coord (u a θ x) i)
  of_coord : ∀field X S m j v A u, S.Valid j → Mass m →
    (∀ i, S.FieldOK m j v (fun a θ x => Cart.coord (u a θ x) i)) →
    S.FieldOK m j v u
  linear : ∀field X S m j v A u, ∀shape C,
    S.FieldOK m j v u → S.Valid j → Mass m →
    ∀ L : A →ₗ[K] C, (∀ y, Price 0 y → Price 0 (L y)) →
    S.FieldOK m j v (fun a θ x => L (u a θ x))
  of_item : ∀scope X S, ∀shape A, ∀ {m j v} {f : X → A},
    S.Valid j → Mass m → S.Item v f → S.FieldOK m j v (fun a _ _ => f a)
  approx : ∀field X S m j v A u, S.Valid j → Mass m →
    (∀ p, ∃ g, S.FieldOK m j v g ∧
      ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → Price p (g a θ x - u a θ x)) →
    S.FieldOK m j v u

class Plant : Prop where
  bulk : ∀field X S m j v A u,
    S.Valid j → Mass m → S.Bulk j v u → S.FieldOK m j v u
  /-- Pasting criterion, in place of checking the palette
  directly for a crop. -/
  paste : ∀field X S m j v A u, ∀ {g : X → TField A},
    S.Valid j → Mass m → S.Mantle m j v u → S.Bulk j v g →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → 2 ≤ xRat (S.F.plan a).s j x →
      u a θ x = g a θ x) →
    S.FieldOK m j v u
  cut : ∀field X S m j v A u,
    S.Valid j → Mass m → S.Mantle m j v u →
    S.FieldOK m j v (fun a θ x => (1 - mask (S.F.plan a).s j x) • u a θ x)
  cropped : ∀field X S m j v A u,
    S.FieldOK m j v u → S.Valid j → Mass m →
    S.FieldOK m j v (fun a => Hear.crop (S.F.plan a).s j (u a))
  rho : ∀scope X S, ∀ {m j}, S.Valid j → Mass m →
    S.FieldOK m j 0 (fun _ _ x => rhoDisk x)
  dir : ∀scope X S, ∀ {m j}, S.Valid j → Mass m →
    S.FieldOK m j 0 (fun _ _ x => (rhoDisk x)⁻¹ • space x)
  mass_ratio : ∀scope X S, ∀ {m j}, S.Valid j → Mass m →
    S.FieldOK m j 0 (fun _ _ x => m / rhoDisk x)
  xRat : ∀scope X S, ∀ {m j}, S.Valid j → Mass m →
    S.Mantle m j 0 (fun a _ x => xRat (S.F.plan a).s j x)
  zCoord : ∀scope X S, ∀ {m j}, S.Valid j → Mass m →
    S.FieldOK m j 0 (fun _ _ x => kZ x)
  inv_z : ∀scope X S, ∀ {m j}, S.Valid j → Mass m →
    S.Mantle m j 0 (fun _ _ x => (kZ x)⁻¹)
  cropped_invr : ∀scope X S, ∀ {j}, S.Valid j →
    S.Bulk j (-j - S.F.k) (fun a => Hear.crop (S.F.plan a).s j (fun _ x => (rhoDisk x)⁻¹))
  div_rho : ∀scope X S, ∀shape A, ∀ {j v q} {u : X → TField A},
    S.Front j v u → S.Valid j →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet 0 → Price q ((rhoDisk x)⁻¹ • u a θ x)) →
    S.Front j q (fun a θ x => (rhoDisk x)⁻¹ • u a θ x)

/-! ## Families and derivatives -/

class Vary : Prop where
  inv_near_one : ∀scope X S, ∀ {m j v} {u : X → TField K},
    S.FieldOK m j 0 u → S.Valid j → Mass m → 0 < v →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Price v (u a θ x - 1)) →
    S.FieldOK m j 0 (fun a θ x => (u a θ x)⁻¹)
  sqrt_near_one : ∀scope X S, ∀ {m j v} {u : X → TField K},
    S.FieldOK m j 0 u → S.Valid j → Mass m → 0 < v →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Price v (u a θ x - 1)) →
    S.FieldOK m j 0 (fun a θ x => K.sqrt (u a θ x))
  arc_thru : ∀shape A, ∀ {R : Range} {m j v} {u : K → TField A},
    R.Valid j → Mass m → (∀ z ∈ delta, R.FieldOK m j v (u z)) →
    (∀ θ x, x ∈ fieldSet m → Arc (fun z => u z θ x)) →
    ∀ θ x, x ∈ R.thru m → Arc (fun z => u z θ x)
  difZ : ∀scope X S, ∀shape A, ∀ {m j v} {u : K → X → TField A},
    S.Valid j → Mass m → (∀ z ∈ delta, S.FieldOK m j v (u z)) →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Arc (fun z => u z a θ x)) →
    S.FieldOK m j v (fun a θ x => difZ (fun z => u z a θ x) 0 1)

class Differential : Prop where
  core_time : ∀field X S m j v A u,
    S.Mantle m j v u → S.Valid j → Mass m →
    S.Mantle m j (v - 2 * S.F.k) (fun a θ => kDderiv 0 (u a θ))
  core_rhoD : ∀field X S m j v A u, ∀ {q},
    S.Mantle m j v u → S.Valid j → Mass m →
    2 * S.F.k ≤ q → (m ≠ 0 → S.w ≤ q) → ∀ i,
    S.Mantle m j (v - q) (fun a θ x => rhoDisk x • kDderiv i (u a θ) x)
  time : ∀field X S m j v A u,
    S.FieldOK m j v u → S.Valid j → Mass m →
    S.FieldOK m j (v - 2 * S.F.k) (fun a => Lab.D (S.σ a).ν 0 (u a))
  rhoD : ∀field X S m j v A u, ∀ {q},
    S.FieldOK m j v u → S.Valid j → Mass m →
    2 * S.F.k ≤ q → (m ≠ 0 → S.w ≤ q) → ∀ i,
    S.FieldOK m j (v - q) (fun a θ x => rhoDisk x • Lab.D (S.σ a).ν i (u a) θ x)

/-! ## Screen knobs -/

class Knobs : Prop where
  price {R : Range} {j v a} : R.Knows v a → R.Valid j → Price v a
  mono : ∀scope X S, ∀ {v v' a}, S.Knows v a → v' ≤ v → S.Knows v' a
  reprice : ∀scope X S, ∀ {v v' a},
    S.Knows v a → (∀ x ∈ S.F.dom, Price v' (a x)) → S.Knows v' a
  bell : ∀scope X S, ∀ {v a},
    S.Knows v a → ∀ n, S.Bell v (fun x t => Knob.point n (a x (t / ftn)))
  of_bell : ∀scope X S, ∀ {j v} {u : X → K → K × K},
    S.Valid j → S.Bell v u → S.Knows v (fun x T => (0, u x (ftn * T)))
  zero : ∀scope X S, ∀ {j v}, S.Valid j → S.Knows v 0
  add : ∀scope X S, ∀ {v j a b},
    S.Knows v a → S.Knows v b → S.Valid j → S.Knows v (a + b)
  neg : ∀scope X S, ∀ {v j a}, S.Knows v a → S.Valid j → S.Knows v (-a)
  sub : ∀scope X S, ∀ {v j a b},
    S.Knows v a → S.Knows v b → S.Valid j → S.Knows v (a - b)
  bell_smul : ∀scope X S, ∀ {q v j} {f : X → K → K} {a},
    S.Knows v a → S.Bell q f → S.Valid j →
    S.Knows (q + v) (fun x T => f x (ftn * T) • a x T)
  approx : ∀scope X S, ∀ {v j} {a : X → K → Knob}, S.Valid j →
    (∀ p, ∃ b, S.Knows v b ∧ ∀ x ∈ S.F.dom, Price p (b x - a x)) → S.Knows v a
  dif : ∀scope X S, ∀ {v j} {a : K → X → K → Knob},
    S.Valid j → (∀ z ∈ delta, S.Knows v (a z)) →
    (∀ x ∈ S.F.dom, ∀ T n, Arc (fun z => Knob.point n (a z x T))) →
    S.Knows v (fun x T => Kin.dTime (fun z => a z x T) 0)

/-! ## Refinement -/

class Refresh : Prop where
  reflect : ∀scope X S, S.Adapt S id
  core_full : ∀scope X S, ∀shape A, ∀ {j v} {u : X → TField A},
    S.Mantle 0 j v u → S.Valid j → S.Mantle ftn j v u
  full : ∀scope X S, ∀shape A, ∀ {j v} {u : X → TField A},
    S.Front j v u → S.Valid j → S.Full j v u
  core_adapt : ∀field X S m j v A u, ∀scope Y S', ∀ {j'} {f : Y → X},
    S.Mantle m j v u → S.Valid j → S'.Valid j' → Mass m →
    S.Adapt S' f → j ≤ j' →
    S'.Mantle m j' v (fun a => u (f a))
  adapt : ∀field X S m j v A u, ∀scope Y S', ∀ {j'} {f : Y → X},
    S.FieldOK m j v u → S.Valid j → S'.Valid j' → Mass m →
    S.Adapt S' f → j ≤ j' →
    S'.FieldOK m j' v (fun a => u (f a))
  item_adapt : ∀scope X S, ∀scope Y S', ∀ {f : Y → X}, ∀shape A, ∀ {v} {u : X → A},
    S.Item v u → S.Adapt S' f → S'.Item v (fun a => u (f a))
  bell_adapt : ∀scope X S, ∀scope Y S', ∀shape A,
    ∀ {f : Y → X} {j j' v} {u : X → K → A},
    S.Bell v u → S.Valid j → S'.Valid j' →
    S.Adapt S' f → S'.Bell v (fun a => u (f a))
  bulk_adapt : ∀scope X S, ∀scope Y S', ∀shape A,
    ∀ {f : Y → X} {j j' v} {u : X → TField A},
    S.Bulk j v u → S.Valid j → S'.Valid j' →
    S.Adapt S' f → j ≤ j' → S'.Bulk j' v (fun a => u (f a))
  face_adapt : ∀scope X S, ∀scope Y S', ∀shape A,
    ∀ {f : Y → X} {j j' v} {u : X → WField A},
    S.Face v u → S.Valid j → S'.Valid j' →
    S.Adapt S' f → S'.Face v (fun a => u (f a))
  knows_adapt : ∀scope X S, ∀scope Y S', ∀ {j j' v} {f : Y → X} {u},
    S.Knows v u → S.Valid j → S'.Valid j' →
    S.Adapt S' f → S'.Knows v (fun a => u (f a))

end HearAPI

open HearAPI

/-- Matched-profile calculus on the two-ended and outer-face domains. -/
class HearTheory : Prop where
  toAreas : HearAPI.Areas
  toOutlook : HearAPI.Outlook
  toSettings : HearAPI.Settings
  toUnity : HearAPI.Unity
  toCoreAlgebra : HearAPI.CoreAlgebra
  toAlgebra : HearAPI.Algebra
  toPlant : HearAPI.Plant
  toVary : HearAPI.Vary
  toDifferential : HearAPI.Differential
  toKnobs : HearAPI.Knobs
  toRefresh : HearAPI.Refresh

attribute [instance]
  HearTheory.toAreas HearTheory.toOutlook HearTheory.toSettings
  HearTheory.toUnity HearTheory.toCoreAlgebra HearTheory.toAlgebra
  HearTheory.toPlant HearTheory.toVary HearTheory.toDifferential
  HearTheory.toKnobs HearTheory.toRefresh

/-! ## API exports -/

namespace Hear
export HearAPI.Areas (fieldSet_ftn)
end Hear

namespace Range

export HearAPI.Areas (field_subset)

namespace Valid
export HearAPI.Areas (hot b_pos inv_b gap spot_subset spot_tube spot_time spot_near spot_wide
  thick ray_mem)
export HearAPI.Settings (valid_single)
end Valid

namespace Knows
export HearAPI.Settings (knows_single)
export HearAPI.Knobs (price)
end Knows

namespace Mantle
export HearAPI.Settings (mantle_single)
end Mantle

namespace FieldOK
export HearAPI.Outlook (perT deck_thru price_thru lifts germ sentinel reprice regularZ)
export HearAPI.Vary (arc_thru)
export HearAPI.Settings (field_single)
end FieldOK

end Range

namespace Scope

namespace Valid
export HearAPI.Settings (valid_heat hot)
end Valid

namespace Mantle
export HearAPI.CoreAlgebra (mono congr const zero add neg sub smul coord of_coord linear of_item
  approx of_bell)
export HearAPI.Plant (xRat inv_z)
export HearAPI.Differential (core_time core_rhoD)
export HearAPI.Refresh (core_full core_adapt)
end Mantle

namespace FieldOK
export HearAPI.Unity (eval agree joint arc reprice sentinel)
export HearAPI.Algebra (mono congr const zero add neg sub smul coord of_coord linear of_item approx)
export HearAPI.Plant (bulk paste cut cropped rho dir mass_ratio zCoord div_rho)
export HearAPI.Vary (inv_near_one sqrt_near_one difZ)
export HearAPI.Differential (time rhoD)
export HearAPI.Refresh (full adapt)
end FieldOK

namespace Knows
export HearAPI.Knobs (mono reprice bell of_bell zero add neg sub bell_smul approx dif)
export HearAPI.Refresh (knows_adapt)
end Knows

namespace Adapt
export HearAPI.Refresh (reflect)
end Adapt

namespace Item
export HearAPI.Refresh (item_adapt)
end Item

namespace Bell
export HearAPI.Refresh (bell_adapt)
end Bell

namespace Bulk
export HearAPI.Plant (cropped_invr)
export HearAPI.Refresh (bulk_adapt)
end Bulk

namespace Face
export HearAPI.Refresh (face_adapt)
end Face

end Scope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
