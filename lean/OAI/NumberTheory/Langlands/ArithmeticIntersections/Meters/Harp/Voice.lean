module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.OldLens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate.Resonates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys

/-!
# Old lattice points in raw geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

variable (k : (h.film L).price.Recovery)

def pitch : (B.prime p).Eval := (haze.ultra.map h.sample).lim

omit [Full B.R] in
lemma pitch_lim : Tendsto h.sample haze.f (𝓝 h.pitch) :=
  (haze.ultra.map h.sample).le_nhds_lim

abbrev chord (x : (B.prime p).Lat A.asB.bdl) : Chord p A :=
  fun _ => Crate.canonical x

variable [HaveSys]

abbrev GroundOld (p : Nat.Primes) (B : Base) [Full B.R] : LMS B.R.Bs :=
  (B.prime p).system.pull B.R.bs.inclR

def spread {A : Row B.R.Bs} (y : GroundOld p B A) : k.S.pull L.inclR A :=
  let f : (B.prime p).Lat A.asB.bdl → GroundOld p B A := fun x => x.pt
  k.map (h.strum L (chord (Function.invFun f y)))

/-- Old lift criterion. -/
def Close (_h : Harp B p N) (x : (B.prime p).Lat A.asB.bdl)
    (r : ℕ → Reed (port p A)) : Prop :=
  ∃ (c : Chord p A) (δ : ℕ → ℝ), Tendsto δ haze.f (𝓝 0) ∧ ∀ᶠ s in haze.f,
    (c s).Good ∧ (c s).Resonates (r s) ∧
    shift x (-δ s) ≤ (c s).x ∧ (c s).x ≤ shift x (δ s)


abbrev TargetOld := k.S.pull L.inclR

structure Voice : Prop where
  lens : h.OldLens L k
  lift {A : Row B.R.Bs} {x : (B.prime p).Lat A.asB.bdl} {r}
      (hc : h.Close x r) :
    ∃ a, a.strip = h.string L r ∧ k.map a = h.spread L k x.pt
  sample_dist {A : Row B.R.Bs} (x y : (B.prime p).Lat A.asB.bdl) :
    dist (h.spread L k x.pt) (h.spread L k y.pt) =
      dist (h.pitch.pt x) (h.pitch.pt y)
  zero (A : Row B.R.Bs) : h.spread L k (A := A) 0 = 0
  shift {A : Row B.R.Bs} (x : GroundOld p B A) (hx : IsScalarBound 0 x) (t : ℝ) :
    h.spread L k (shift x t) = shift (h.spread L k x) t
  act {A C : Row B.R.Bs} (g : A.Iso C) (x : GroundOld p B A) (hx : IsScalarBound 0 x) :
    h.spread L k ((GroundOld p B).act g x) = (h.TargetOld L k).act g (h.spread L k x)
  sum {A C : Row B.R.Bs} (g : A.Same C) (x : GroundOld p B A) (y : GroundOld p B C)
      (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    h.spread L k ((GroundOld p B).sum g x y) =
      (h.TargetOld L k).sum g (h.spread L k x) (h.spread L k y)
  mul {A C : Row B.R.Bs} (x : GroundOld p B A) (y : GroundOld p B C)
      (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    h.spread L k ((GroundOld p B).mul x y) =
      (h.TargetOld L k).mul (h.spread L k x) (h.spread L k y)

lemma spread_pt (x : (B.prime p).Lat A.asB.bdl) :
    h.spread L k x.pt = k.map (h.strum L (chord x)) :=
  congrArg (fun w => k.map (h.strum L (chord w)))
    (Function.leftInverse_invFun Place.Lat.pt_injective x)

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
