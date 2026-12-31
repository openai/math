module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.TurboMute

/-!
# Profiles and matching at the two faces

For ADS qscreen. See the basic matched-profile calculus `HearTheory`.

* `fore` extracts an outer-face profile from a full one.
* `aft` extracts an inner-face profile.
* `join` puts together two face profiles.

For joining with useful estimates we need compatibility at the common
end. We measure it by comparing the leading terms, expressed as
log-Tate fields in the cabin coordinates.

We use no truncations besides taking leading terms and splitting
expansions at degree zero. The gain estimates control the difference
at each point with a price improvement depending on the radial variable.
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

open AxK

namespace Hear

variable {A : Type}

/-- Read an inner-face field in lab coordinates. -/
def inlay (Q : KMat 3 3) (u : K → KV 4 → A) : TField A :=
  fun _ x => u (x 0) (Kin.toCabin ftn Q x)

/-- Outer profile along a ray in the inner coordinates. -/
def station (Q : KMat 3 3) (u : TField A) (t : K) (n : KS2) (r : K) : A :=
  u 0 (Kin.toLab ftn Q (ktx (t / ftn) (r • n.1)))

variable [AddCommGroup A] [Module K A] [Prices A]

/-- The leading term at the outer face, in the station coordinates. -/
def corner (Q : KMat 3 3) (u : TField A) (t : K) (y : KV 4) : A :=
  Neck.coeff 0 (station Q u t (KSph.toSph (ksp y))) 0 (K.log (srad y))

/-- Extract outer face. Away from the body we retain this profile
on its own. -/
protected def fore (s : Strip) (j : ℝ) (T : K) (u : TField A) : TField A :=
  fun θ x => Neck.mute (gapScale s ftn T j (x 0))
    (ray s j u θ (x 0) (KSph.toSph (space x))) (xRat s j x)

/-- Extract inner face. -/
def aft (s : Strip) (j : ℝ) (T : K) (Q : KMat 3 3) (u : TField A) (t : K) (y : KV 4) : A :=
  Neck.mute (gapScale s ftn T j t)
    (fun η => station Q u t (KSph.toSph (ksp y)) (T / η)) (T / srad y)

/-- Join two faces using a cutoff. Near the inner and outer ends,
the error will be estimated in terms of the leading-term mismatch. -/
def join (s : Strip) (j : ℝ) (T : K) (Q : KMat 3 3) (u : TField A) (v : K → KV 4 → A) :
    TField A :=
  fun θ x => u θ x + (1 - mask s j x) •
    (inlay Q v θ x - inlay Q (fun t => Ear.top T 0 (v t)) θ x)

end Hear

open Hear

namespace Scope

/-- Profile at the corner. Like `Root` but log-homogeneous at all scales. -/
structure Notch {X RX : Type} [Reps X RX] (S : Scope X)
    {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A B]
    (v : ℝ) (u : X → K → KV 4 → A) : Prop where
  note (a) : a ∈ S.F.dom → ∀ t, Note (S.F.plan a).p 0 (u a t)
  bell (y) : y ∈ punctured → S.Bell v (fun a t => u a t y)
  joint : LiftsOn (fun p => u p.1 p.2.1 p.2.2) (S.F.dom ×ˢ (Set.univ ×ˢ punctured))

end Scope

namespace HearMatchAPI

local macro "∀shape " A:ident ", " e:term : term =>
  `(∀ {$A B : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A B] [AddCommGroup B] [Module ℝ B] [RepsCart $A B], $e)
local macro "∀scope " X:ident S:ident ", " e:term : term =>
  `(∀ {$X R : Type} [Reps $X R] {$S : Scope $X}, $e)
local macro "∀root " X:ident S:ident A:ident j:ident v:ident u:ident ", " e:term : term =>
  `(∀scope $X $S, ∀shape $A, ∀ {$j $v : ℝ} {$u : $X → K → KV 4 → $A}, $e)
local macro "∀front " X:ident S:ident A:ident j:ident v:ident u:ident ", " e:term : term =>
  `(∀scope $X $S, ∀shape $A, ∀ {$j $v : ℝ} {$u : $X → TField $A}, $e)

class Roots : Prop where
  price : ∀root X S A j v u, S.Root v u → S.Valid j →
    ∀ a ∈ S.F.dom, ∀ t y, y ∈ extAF S.w → Price v (u a t y)
  congr : ∀root X S A j v u, ∀ {u' : X → K → KV 4 → A},
    S.Root v u → S.Valid j →
    (∀ a ∈ S.F.dom, ∀ t y, y ∈ extAF S.w → u a t y = u' a t y) →
    S.Root v u'
  reprice : ∀root X S A j v u, ∀ {q}, S.Root v u → S.Valid j →
    (∀ a ∈ S.F.dom, ∀ t y, y ∈ extAF S.w → Price q (u a t y)) →
    S.Root q u
  of_bell : ∀scope X S, ∀shape A, ∀ {j v} {f : X → K → A}, S.Valid j →
    S.Bell v f → S.Root v (fun a t _ => f a t)
  zero : ∀scope X S, ∀shape A, ∀ {j v}, S.Valid j →
    S.Root v (fun _ _ _ => (0 : A))
  add : ∀root X S A j v u, ∀ {u' : X → K → KV 4 → A}, S.Root v u → S.Root v u' → S.Valid j →
    S.Root v (fun a t y => u a t y + u' a t y)
  sub : ∀root X S A j v u, ∀ {u' : X → K → KV 4 → A}, S.Root v u → S.Root v u' → S.Valid j →
    S.Root v (fun a t y => u a t y - u' a t y)
  smul : ∀root X S A j v u, ∀ {q} {f : X → K → KV 4 → K},
    S.Root q f → S.Root v u → S.Valid j →
    S.Root (q + v) (fun a t y => f a t y • u a t y)
  linear : ∀root X S A j v u, ∀shape C, S.Root v u → S.Valid j →
    ∀ L : A →ₗ[K] C, (∀ y, Price 0 y → Price 0 (L y)) →
    S.Root v (fun a t y => L (u a t y))
  coord : ∀root X S A j v u, S.Root v u → S.Valid j →
    ∀ i, S.Root v (fun a t y => Cart.coord (u a t y) i)
  of_coord : ∀root X S A j v u, S.Valid j →
    (∀ i, S.Root v (fun a t y => Cart.coord (u a t y) i)) →
    S.Root v u
  top : ∀root X S A j v u, S.Root v u → S.Valid j →
    S.Notch v (fun a t => Ear.top S.T 0 (u a t))
  introduce : ∀root X S A j v u, S.Root v u → S.Valid j →
    S.Mantle ftn j v (fun a => inlay (S.Q a) (u a))

class Notches : Prop where
  price : ∀root X S A j v u, S.Notch v u → S.Valid j →
    ∀ a ∈ S.F.dom, ∀ t y, y ∈ punctured → Price v (u a t y)
  congr : ∀root X S A j v u, ∀ {u' : X → K → KV 4 → A},
    S.Notch v u → S.Valid j →
    (∀ a ∈ S.F.dom, ∀ t y, y ∈ punctured → u a t y = u' a t y) →
    S.Notch v u'
  reprice : ∀root X S A j v u, ∀ {q}, S.Notch v u → S.Valid j →
    (∀ a ∈ S.F.dom, ∀ t y, y ∈ punctured → Price q (u a t y)) →
    S.Notch q u
  of_bell : ∀scope X S, ∀shape A, ∀ {j v} {f : X → K → A}, S.Valid j →
    S.Bell v f → S.Notch v (fun a t _ => f a t)
  zero : ∀scope X S, ∀shape A, ∀ {j v}, S.Valid j →
    S.Notch v (fun _ _ _ => (0 : A))
  add : ∀root X S A j v u, ∀ {u' : X → K → KV 4 → A}, S.Notch v u → S.Notch v u' → S.Valid j →
    S.Notch v (fun a t y => u a t y + u' a t y)
  sub : ∀root X S A j v u, ∀ {u' : X → K → KV 4 → A}, S.Notch v u → S.Notch v u' → S.Valid j →
    S.Notch v (fun a t y => u a t y - u' a t y)
  smul : ∀root X S A j v u, ∀ {q} {f : X → K → KV 4 → K},
    S.Notch q f → S.Notch v u → S.Valid j →
    S.Notch (q + v) (fun a t y => f a t y • u a t y)
  linear : ∀root X S A j v u, ∀shape C, S.Notch v u → S.Valid j →
    ∀ L : A →ₗ[K] C, (∀ y, Price 0 y → Price 0 (L y)) →
    S.Notch v (fun a t y => L (u a t y))
  coord : ∀root X S A j v u, S.Notch v u → S.Valid j →
    ∀ i, S.Notch v (fun a t y => Cart.coord (u a t y) i)
  of_coord : ∀root X S A j v u, S.Valid j →
    (∀ i, S.Notch v (fun a t y => Cart.coord (u a t y) i)) →
    S.Notch v u
  root : ∀root X S A j v u, S.Notch v u → S.Valid j → S.Root v u
  introduce : ∀root X S A j v u, S.Notch v u → S.Valid j →
    S.Mantle 0 j v (fun a => inlay (S.Q a) (u a))

local macro "∀ray " R:ident A:ident j:ident v:ident u:ident ", " e:term : term =>
  `(∀shape $A, ∀ {$R : Range} {$j $v : ℝ} {$u : TField $A}, $e)

class Corner : Prop where
  notch : ∀front X S A j v u, S.Mantle 0 j v u → S.Valid j →
    S.Notch v (fun a => corner (S.Q a) (u a))

  gain : ∀ray R A j v u, R.Mantle 0 j v u → R.Valid j →
    ∀ θ x, x ∈ R.spot 0 j → ∀ {d}, Price d (xRat R.P.s j x) →
      Price (v + d) (u θ x - inlay R.Q (corner R.Q u) θ x)

  /-- Identification on a window. Testing at a single valuation of X
  gives the estimate everywhere, down to arbitrarily tiny radii. -/
  test_corner : ∀ray R A j v u, R.Mantle 0 j v u → R.Valid j →
    ∀ {q d} {k : KV 4 → A}, Note R.P.p 0 k → 0 < d → ∀ t,
    (∀ x ∈ R.spot 0 j, x 0 = t → ExactPrice d (xRat R.P.s j x) →
      Price q (u 0 x - k (Kin.toCabin ftn R.Q x))) →
    ∀ y ∈ punctured, Price q (corner R.Q u t y - k y)

  add_corner : ∀ray R A j v u, ∀ {w} {u' : TField A},
    R.Mantle 0 j v u → R.Mantle 0 j w u' → R.Valid j →
    ∀ t y, y ∈ punctured →
      corner R.Q (fun θ x => u θ x + u' θ x) t y =
        corner R.Q u t y + corner R.Q u' t y

  linear_corner : ∀ray R A j v u, ∀shape C, R.Mantle 0 j v u → R.Valid j →
    ∀ (L : A →ₗ[K] C) t y, y ∈ punctured →
      corner R.Q (fun θ x => L (u θ x)) t y = L (corner R.Q u t y)

  smul_corner : ∀ray R A j v u, ∀ {w} {f : TField K},
    R.Mantle 0 j w f → R.Mantle 0 j v u → R.Valid j →
    ∀ t y, y ∈ punctured →
      corner R.Q (fun θ x => f θ x • u θ x) t y =
        corner R.Q f t y • corner R.Q u t y

  bulk_corner : ∀ray R A j v u, R.Mantle 0 j v u → R.Valid j →
    (hot R.P j).Bulk R.k u →
    ∀ t y, y ∈ punctured →
      corner R.Q u t y = u 0 (ktx t 0)

  /-- Remove one order after killing the leading term. -/
  remove : ∀front X S A j v u, S.Mantle 0 j v u → S.Valid j →
    (∀ a ∈ S.F.dom, ∀ t y, y ∈ punctured → corner (S.Q a) (u a) t y = 0) →
    S.Mantle 0 j v (fun a θ x => (xRat (S.F.plan a).s j x)⁻¹ • u a θ x)

  remove_front : ∀front X S A j v u, S.Front j v u → S.Valid j →
    (∀ a ∈ S.F.dom, ∀ t y, y ∈ punctured → corner (S.Q a) (u a) t y = 0) →
    S.Front j (v - j - S.F.k) (fun a θ x => (rhoDisk x)⁻¹ • u a θ x)

  /-- A radial profile regular as a function of radius.
  (It need not be regular in Cartesian coordinates through the center.) -/
  radial : ∀scope X S, ∀ {m j v}, S.Valid j → Mass m → ∀ {u : K → K},
    LiftsOn u (kThick 0 (Set.Icc 0 2)) → (∀ x ∈ kThick 0 (Set.Icc 0 2), Price v (u x)) →
    (∀ x ∈ Set.Icc 0 2, Hol u (disc 0 x)) →
    S.FieldOK m j v (fun _ _ x => u (rhoDisk x))

class Split : Prop where
  fore : ∀front X S A j v u, S.Full j v u → S.Valid j →
    S.Front j v (fun a => Hear.fore (S.F.plan a).s j S.T (u a))

  aft : ∀front X S A j v u, S.Full j v u → S.Valid j →
    S.Root v (fun a => Hear.aft (S.F.plan a).s j S.T (S.Q a) (u a))

  corner_fore : ∀ray R A j v u, R.Full j v u → R.Valid j →
    ∀ t y, y ∈ punctured →
      corner R.Q (Hear.fore R.P.s j R.T u) t y =
        Ear.top R.T 0 (Hear.aft R.P.s j R.T R.Q u t) y

  fore_eq : ∀ray R A j v u, R.Full j v u → R.Valid j →
    ∀ θ x, x ∈ R.thru ftn → 1 ≤ xRat R.P.s j x →
      Hear.fore R.P.s j R.T u θ x = u θ x

  gain_fore : ∀ray R A j v u, R.Full j v u → R.Valid j →
    ∀ θ x, x ∈ R.thru ftn → ∀ {d}, Price d (yRat ftn R.T x) →
      Price (v + d) (u θ x - Hear.fore R.P.s j R.T u θ x)

  gain_aft : ∀ray R A j v u, R.Full j v u → R.Valid j →
    ∀ θ x, x ∈ R.thru ftn → ∀ {d}, Price d (xRat R.P.s j x) →
      Price (v + d) (u θ x - inlay R.Q (Hear.aft R.P.s j R.T R.Q u) θ x)

class Join : Prop where
  join : ∀front X S A j v u, ∀ {i},
    S.Front j v u → S.Root v i → S.Valid j →
    S.Full j v (fun a =>
      Hear.join (S.F.plan a).s j S.T (S.Q a) (u a) (i a))

  join_outer : ∀front X S A j v u, ∀ {i},
    S.Front j v u → S.Root v i → S.Valid j →
    ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru ftn →
      ∀ {d}, Price d (yRat ftn S.T x) →
      Price (v + d)
        (Hear.join (S.F.plan a).s j S.T (S.Q a) (u a) (i a) θ x -
          u a θ x)

  join_inner : ∀front X S A j v u, ∀ {i},
    S.Front j v u → S.Root v i → S.Valid j →
    ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru ftn →
      ∀ {q}, Price (q - v) (xRat (S.F.plan a).s j x) →
      Price q (corner (S.Q a) (u a) (x 0) (Kin.toCabin ftn (S.Q a) x) -
        Ear.top S.T 0 (i a (x 0)) (Kin.toCabin ftn (S.Q a) x)) →
      Price q
        (Hear.join (S.F.plan a).s j S.T (S.Q a) (u a) (i a) θ x -
          inlay (S.Q a) (i a) θ x)

end HearMatchAPI

open HearMatchAPI

class HearMatchTheory : Prop where
  roots : Roots
  notches : Notches
  corner : Corner
  split : Split
  join : Join

attribute [instance] HearMatchTheory.roots HearMatchTheory.notches
  HearMatchTheory.corner HearMatchTheory.split HearMatchTheory.join

namespace Range.Mantle

export HearMatchAPI.Corner (gain test_corner add_corner linear_corner smul_corner bulk_corner)

end Range.Mantle

namespace Range.FieldOK

export HearMatchAPI.Split (corner_fore fore_eq gain_fore gain_aft)

end Range.FieldOK

namespace Scope

namespace Root

export HearMatchAPI.Roots (price congr reprice of_bell zero add sub smul linear coord of_coord top introduce)

end Root

namespace Notch

export HearMatchAPI.Notches (price congr reprice of_bell zero add sub smul linear coord of_coord root introduce)

end Notch

namespace Mantle

export HearMatchAPI.Corner (notch remove)

end Mantle

namespace FieldOK

export HearMatchAPI.Corner (remove_front radial)
export HearMatchAPI.Split (fore aft)
export HearMatchAPI.Join (join join_outer join_inner)

end FieldOK

end Scope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
