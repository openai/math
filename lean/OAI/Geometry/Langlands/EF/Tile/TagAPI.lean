module

public import OAI.Geometry.Langlands.EF.Word
public import OAI.Geometry.Langlands.EF.TagDefs
public import OAI.Geometry.Langlands.EF.Obar
public import OAI.Geometry.Langlands.EF.Post
public import OAI.Geometry.Langlands.EF.Cheap

/-!
# Tile expansion interface

For Tag in the auxiliary proof of Euclidean flats. Exact dyadic tensor expansion
of one small tagged block tensored with identity ("catalyst") wires.
Each leaf has an associated score (job count). We require a price bound
incorporating a penalty for high score; on the other hand we require a
trivalent realization with one sparse-matching Post plugged, load equal to score.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.Geometry.Langlands.EF.Tile

variable {k Z V : ℕ}

/-- Uniform in debt tolerance. -/
structure Param (k Z V : ℕ) where
  A : ℕ
  c : ℕ
  M : ℕ
  δ : ℝ
  A_pos : 0 < A
  δ_pos : 0 < δ

abbrev Label (l : ℕ) :=
  ((BitVec l × BitVec l) × (BitVec l × BitVec l)) × BitVec l

def Label.weight {l : ℕ} (i : Label l) : Obar.Weight :=
  ((i.1.1.1.toNat, i.1.1.2.toNat), (i.1.2.1.toNat, i.1.2.2.toNat))

def Label.score {l : ℕ} (i : Label l) : ℕ := i.2.toNat

namespace Param

variable (p : Param k Z V) (u : ℕ)

def cap := 2 * p.A * (V * u) * 2 ^ u


abbrev Pins := (Axis k → BitVec (p.cap u)) × TagPins u (Z * (V * u))

def demand (x : p.Pins u) : ℤ :=
  iv (∀ i, x.1 (i, false) = x.1 (i, true)) * tag x.2

def cost (P : ℕ) (i : Label (2 * u)) : ℝ :=
  2 * (k : ℝ) * p.cap u +
    p.δ * (6 * 2 ^ u - (i.score : ℝ)) * V * u + (Obar.mass i.weight : ℝ) / P

structure Stage (p : Param k Z V) (P K u : ℕ) where
  leaf : Label (2 * u) → p.Pins u → ℤ
  expand (x) : Obar.Four (p.M * u * 2 ^ u) Label.weight (p.demand u x) (fun i => leaf i x)
  cheap (i) : CheapCtx (p.cost u P i) (fun a t => (leaf i (a, t) : ℚ))
  cut : Label (2 * u) × p.Pins u × Post u p.c (V * u) → ℤ
  plug (i x) : leaf i x = ∑ᶠ y, cut (i, x, y) * iv y.Matches
  tv : TV (K * u * 2 ^ u * (1 + u.log2)^K) cut
  height (x) : (cut x).natAbs ≤ 2 ^ (p.M * u * 2 ^ u)
  load (i x y) : cut (i, x, y) ≠ 0 → Post.load y = Label.score i

end Param

def Exists (k : ℕ) : Prop :=
  ∀ Z : ℕ, 0 < Z → ∀ᶠ V in atTop, ∃ p : Param k Z V,
    ∀ P : ℕ, 0 < P → ∃ K, ∀ᶠ u in atTop, Nonempty (p.Stage P K u)

end OAI.Geometry.Langlands.EF.Tile
