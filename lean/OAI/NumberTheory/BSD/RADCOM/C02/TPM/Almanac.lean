module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Spine
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor

/-!
# Data after twisting

We work on disjoint pages; an almanac will contain enough
information to extract an arithmetic price and glue the pages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Raw Obj)

abbrev Ray := OAI.NumberTheory.EllipticRank.Star.Ray

abbrev Pages (S : Type) := Ray × Duet S ℝ

variable {K S X : Type} [Field K] [Finite X]

abbrev entry (L : Layout S X) (T : X → K) : Obj K S := (Raw.of L T).obj

abbrev line (K : Type) [Field K] (x y : S) : Obj K S :=
  (Raw.edge K x y Bool).obj

abbrev Edge := {e : Ray × Ray // e.1 ≠ e.2}
abbrev Side := Bool
abbrev Slot := Edge × Side

def whereAt (s : Slot) : Ray := if s.2 then s.1.1.2 else s.1.1.1

variable [Zero S]

def tip (i : Ray) : Pages S := (i, WithLp.toLp _ (0,1))

def seam (i : Ray) (x : S) : Pages S := (i, WithLp.toLp _ (x,0))

def target (K S : Type) [Field K] [Zero S] : Obj K (Pages S) :=
  ∏ e : Edge, line K (tip e.1.1) (tip e.1.2)

def rad [MetricSpace S] (x : Pages S) := dist 0 x.2

def dilate [SMul ℝ S] (r : ℝ) (x : Pages S) : Pages S := (x.1, r • x.2)

/-- Tensor-sublinear rate and arithmetic weak-context principle. -/
structure Almanac (S K : Type) [MetricSpace S] [Zero S] [SMul ℝ S] [Field K] where
  rate : Obj K (Pages S) → ℝ
  mono {x y} (h : Obj.Res x y) : rate y ≤ rate x
  mul (x y) : rate (x * y) ≤ rate x + rate y
  sq (x) : rate (x ^ 2) = 2 * rate x
  dbl (x y) : rate (Obj.map (dilate 2) x * y) = rate (x ^ 2 * y)
  flat (i : Ray) (u v : Duet S ℝ) {x} (hx : x ≠ 0) :
    rate (x * line K (i,u) (i,v)) = rate x + dist u v * Real.log 2
  stitch (i j : Ray) (x : S) : rate (line K (seam i x) (seam j x)) = 0
  contact : Nat.card Edge * (2 * Real.log 2) ≤ rate (target K S)
  weak {X Y : Type} [Finite X] [Finite Y] (N : Layout (Pages S) Y)
    (L : Layout (Pages S) X) (s : Finset (Pages S)) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {C : Y → K} {T : X → K}
    (hc : C ≠ 0) (ht : T ≠ 0) (ic : ∀ y, IsIntegral ℤ (C y)) (it : ∀ x, IsIntegral ℤ (T x))
    (τ : ℝ) (hτ : 0 ≤ τ) (σ₀ : Arch K) (vs : Finset (Flavor K)) (team : Team vs)
    (cap : Flavor K → ℝ)
    (offer : ∀ v ∈ vs, Offer T
      (fun U => rate (entry N C * entry L U) - rate (entry N C * entry L T))
      τ (postage rad s τ) σ₀ v (cap v)) :
    0 ≤ ∑ v ∈ vs, (cap v + τ * v.mass (v.emb σ₀ ∘ C))

def Rich (S K : Type) [MetricSpace S] [Zero S] [SMul ℝ S] [Field K] : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    Ready (Duet S E) K

def AlmanacThm : Prop :=
  ∀ (K S : Type) [Field K] [NumberField K] [MetricSpace S] [Zero S] [SMul ℝ S],
    Charts S → Rich S K → Nonempty (Almanac S K)

end OAI.NumberTheory.BSD.RADCOM.TPM
