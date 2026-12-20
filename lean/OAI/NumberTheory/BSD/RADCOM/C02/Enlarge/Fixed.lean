module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Ready

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR C02 Mark

variable {F : Frame} [Copies F] {S : Signals F}
  {τ : Type} {σ : Type 1}
  {α : τ → Type}

abbrev Family (r : σ → Meter S τ) (X : Mark.frame F τ) := ∀ a, (r a).W X

/-- Isomorphic to a fixed finite row set. -/
def Tiny (A : F) : Prop := ∃ I : Slots, Nonempty (F.copy I ⟶ᵍ A)

open Filter
open scoped Topology

/-- Closed system of fixed point families (on tiny rows). -/
structure Fixed (r : σ → Meter S τ) where
  has {X} : Family r X → Prop
  origin (X) (h : Tiny X.1) : has (0 : Family r X)
  shift {X} {x : Family r X} (t : ℝ) (h : has x) :
    has (fun a => shift (x a) t)
  inf {X} {x y : Family r X} (hx : has x) (hy : has y) : has (x ⊓ y)
  sup {X} {x y : Family r X} (hx : has x) (hy : has y) : has (x ⊔ y)
  closed {X} {x : ℕ → Family r X} {y}
      (hx : ∀ n, has (x n)) (hy : ∀ a, Tendsto (x · a) atTop (𝓝 (y a))) : has y
  ten {X Y} {x : Family r X} {y : Family r Y} (hx : has x) (hy : has y) :
    has (fun a => x a ⊗ᵍ y a)
  act {X Y} (g : X ⟶ᵍ Y) {x : Family r X} (hx : has x) :
    has (fun a => g ▷ᵍ x a)
  stack (I : Slots) {X} {x : I → Family r X} (hx : ∀ i, has (x i)) :
    has (fun a => lstk I (x · a))
  mix (I : Slots) {X} (ht : Tiny X.1)
      (g : I.GLQ) {x : Family r (I ▤ X)} (hx : has x) :
    has (fun a => lmix I g (x a))
  tiny {X} {x : Family r X} (hx : has x) : Tiny X.1
  dist_eq {X} {x y : Family r X} (hx : has x) (hy : has y) (a b : σ) :
    dist (x a) (y a) = dist (x b) (y b)

namespace Fixed
variable {r : σ → Meter S τ}

def Supports (k : Fixed r) (pt : ∀ a, Paint (r a).W α) : Prop :=
  ∀ (L : Layout τ) (I : Slots) (x : QBox I (L.Letters α)), x.Good →
    k.has (fun a => pt a L I x)

def Compares (k : Fixed r) (Δ : (σ → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  ∀ {A B C : F} {L : Layout τ}
    (z : Broadcast S A) (m : Cue (A ▣ B)) (t : ℝ) (_ : 0 < t)
    (x : Cue (B ▣ C)) (y : Family r (C ⌢ₘ L)), k.has y →
    Δ (fun a => (r a).boxPair (.ten z (.cue x)) (F.assoc A B C)⁻¹ᵍ m t (y a)) ≤
      c * z.cost

def Raises (k : Fixed r) (pt : ∀ a, Paint (r a).W α) : Prop :=
  ∀ Δ c, TestDiff Δ → ComparesBoxes r pt Δ c → k.Compares Δ c

end Fixed

class Raising : Prop where
  fixed {F : Frame} [Copies F] [Full F] {S : Signals F}
      {τ : Type} {α : τ → Type} [∀ t, Fintype (α t)] {σ : Type 1} [Nonempty σ]
      {D₀ : ℕ → ℕ} {req : τ → Sep.Request} {r : σ → Meter S τ}
      {pt : ∀ a, Paint (r a).W α} :
    Ready D₀ req r pt → ∃ k : Fixed r, k.Supports pt ∧ k.Raises pt

end OAI.NumberTheory.BSD.RADCOM.Enlarge
