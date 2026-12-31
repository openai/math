module

public import OAI.NumberTheory.Langlands.Digit.Warm
public import OAI.NumberTheory.Langlands.Fr.Ribbon

/-!
Binary temperatures: a ribbon arranged in hot and cold halves with
depth offsets. This interface records the single-row estimates for the
curvature construction. No analytic arc assumptions here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

set_option autoImplicit false

open Matrix Digit LatticeModifications.Period

section
variable (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]

/-- Two ribbons joined end-to-end. -/
@[ext] structure Clasp (α : Type) where
  first : Fr p ι
  mid : Fr p ι
  last : Fr p ι
  hot : List α
  cold : List α

end

namespace Clasp

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type}
section
variable (x : Clasp p ι α) (c : α → Cell p ι)

def head : Ribbon p ι α := ⟨x.first, x.mid, x.hot⟩

def tail : Ribbon p ι α := ⟨x.mid, x.last, x.cold⟩

def joined : Ribbon p ι (Bool × α) :=
  ⟨x.first, x.last, x.hot.map (true, ·) ++ x.cold.map (false, ·)⟩

abbrev cells : Bool × α → Cell p ι := fun a => c a.2

structure Fit : Prop where
  head : x.head.Fit c
  tail : x.tail.Fit c

/-- Temperature at each cell. -/
def temp (d : α → ι → ℝ) (t u : ℝ) (a : Bool × α) (i : ι) : ℝ :=
  (if a.1 then t else 0) + Real.exp u * d a.2 i


def Desc (l : List α) (d : α → ι → ℝ) : Prop :=
  l.Pairwise fun a b => ∀ i ∈ (c a).pick, ∀ j ∈ (c b).pick, d b j ≤ d a i

/-- Bounds in depth units. -/
structure Sorted (h : ℝ) (d : α → ι → ℝ) : Prop where
  hot : ∀ a ∈ x.hot, ∀ i ∈ (c a).pick, d a i ∈ Set.Icc (-h) 0
  cold : ∀ a ∈ x.cold, ∀ i ∈ (c a).pick, d a i ∈ Set.Icc 0 h
  desc_hot : Desc c x.hot d
  desc_cold : Desc c x.cold d

end

variable (r : ℝ → Clasp p ι α) (c : α → Cell p ι)

/-- Total hot offset. -/
def moment (d : α → ι → ℝ) : ℝ :=
  ∫ u in slit p, Real.exp u * (r u).head.sum c d

/-- Total cold offset. -/
def rest (d : α → ι → ℝ) : ℝ :=
  ∫ u in slit p, Real.exp u * (r u).tail.sum c d

def Spaced (h : ℝ) (d : α → ι → ℝ) : Prop :=
  ∀ u ∈ slit p, (r u).Sorted c h d

variable (g b : GL ι ℚ_[p])

open Classical in
/-- Use ⊥ off-slit. -/
def shell (d : α → ι → ℝ) (t : ℝ) : DShell p (Rel g b) :=
  fun u => if u ∈ slit p then
    Ribbon.shell (fun v => (r v).joined) (cells c) g b t (temp d t) u else ⊥


variable (T B : ℝ)

def warm (d : α → ι → ℝ) : Warm p (Rel g b) where
  upper := shell r c g b d T
  lower := shell r c g b d B
  moment := moment r c d

variable (h k : ℝ)

structure Based : Prop where
  step : StepOn r (slit p)
  fit : ∀ u ∈ slit p, (r u).Fit c
  le : lat b ≤ lat g
  lower : SubTo T (fun _ => rat b) (fun u => (r u).last)
  upper : SubTo T (fun u => (r u).first) (fun _ => rat g)
  count : ∀ u ∈ slit p, ((r u).hot.length : ℝ) + ((r u).cold.length : ℝ) ≤ k
  k_nonneg : 0 ≤ k
  nonneg : 0 ≤ h
  small : h + h ≤ B
  range : B ≤ T

/-- Convenient uniform factor for totals. -/
def pad (p : ℕ) (ι : Type) [Fintype ι] (k : ℝ) :=
  4 + 4 * logP p * Fintype.card ι * k

local notation "topR" => (fun u => Clasp.first (r u))
local notation "botR" => (fun u => Clasp.last (r u))
local notation "ctr" => (fun u => Clasp.mid (r u))
local notation "w" => warm r c g b T B

structure Exact : Prop where
  first : Bounds g b topR T
  last : Bounds g b botR T
  mid : Bounds g b ctr T
  sandwich {d t} : Spaced r c h d → B ≤ t → t ≤ T → ∀ u ∈ slit p,
    shell r c g b d t u ∈ Set.Icc (path g b botR t u) (path g b topR t u)
  cost {d t} : Spaced r c h d → B ≤ t → t ≤ T →
    (physical p (Rel g b)).cost (shell r c g b d t) =
        rate g ctr * t + moment r c d + rest r c d
  ready {d} : Spaced r c h d →
    (w d).Ready (rate g ctr) (pad p ι k * h) T B (path g b ctr T)
  tiny {d d' ε} : Spaced r c h d → Spaced r c h d' → 0 ≤ ε →
    (∀ u ∈ slit p, ∀ a ∈ (r u).hot ++ (r u).cold, ∀ i ∈ (c a).pick,
      |d a i - d' a i| ≤ T * ε) →
    (w d).Tiny (w d') (pad p ι k * T) ε
  affine {d v : α → ι → ℝ} {s : Set ℝ} :
    (∀ t ∈ s, Spaced r c h (d + t • v)) →
    Warm.Affine (fun t => w (d + t • v)) s

end Clasp

class ClaspAPI (p : ℕ) [Fact p.Prime] : Prop where
  exactness {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type}
    {r : ℝ → Clasp p ι α} {c : α → Cell p ι}
    {g b : GL ι ℚ_[p]} {T B h k : ℝ} (base : Clasp.Based r c g b T B h k) :
    Clasp.Exact r c g b T B h k

end OAI.NumberTheory.Langlands.Fr
