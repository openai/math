module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lyre
public import OAI.NumberTheory.Langlands.Charts.Price.Fleck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue

/-!
# Interface for literal charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

-- Include the sample parameter for lens-dependent results by field notation.
def Tight (_h : Harp B p N) (M : ℝ) (c : Chord p A) : Prop :=
  ∀ᶠ s in haze.f, (c s).Good ∧ shift 0 (-M) ≤ (c s).x ∧ (c s).x ≤ shift 0 M

def Sound (c : Chord p A) : Prop := ∃ M, h.Tight M c

/-- Lens interface for old charts. -/
structure OldLens (k : (h.film L).price.Recovery) : Prop where
  canonical {A : Row B.R.Bs} (x : (B.prime p).Lat A.asB.bdl) :
    (Crate.canonical x).Good
  lyre {A : Row B.R.Bs} {c : Chord p A} (hc : h.Sound c) :
    (h.strum L c).strip = h.lyre L c
  mild {A : Row B.R.Bs} {M} {c : Chord p A} (hc : h.Tight M c) :
    (h.film L).price.Mild (fun J => Real.exp (M/J)) (h.strum L c)
  rank {A : Row B.R.Bs} {c : Chord p A} (hc : h.Sound c) :
    Tendsto (fun s => (h.sample s).value (c s).x / A.dim) haze.f
      (𝓝 (rk (k.map (h.strum L c))))
  left {A : Row B.R.Bs} {c d : Chord p A} (hc : h.Sound c) (hd : h.Sound d)
      (le : ∀ᶠ s in haze.f, (c s).x ≤ (d s).x) :
    (h.film L).price.Left (h.strum L c) (aid _) (h.strum L d)

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
