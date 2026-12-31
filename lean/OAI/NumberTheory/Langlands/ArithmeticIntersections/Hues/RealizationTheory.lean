module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Scroll

/-!
# Input criterion theorems

The outputs here are the Jensen script predicates, whereby these explicit
inputs are eligible for joint Jensen primitives.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Combinatorics.Langlands

open Digit Mist Filter BLine Study TensorProduct
open scoped ENNReal Topology

variable (p : ℕ) [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable [IsAlgClosed (Tilt p (Cp p))]
open MeasureTheory

structure Theory : Prop where
  /-- Physical, H1.6 and :T:Jensen. -/
  physical_pages {S : Study K} {V} {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
    {U : K → DShell p D} {w} (hw : 0 ≤ w) {e}
    (h : Printed S V U w e)
    (hc : HarmOn V (fun z => (physical p D).cost (U z))) :
    MovesOn S V U

  /-- Ordinary, :T:Jensen. -/
  ordinary_pages {S : Study K} {V : Set (BLine K)} (hv : IsOpen V) {s : Scale}
    {D : ℕ → Type} [∀ i, AddCommGroup (D i)] [∀ i, Finite (D i)] [∀ i, PPower p (D i)]
    (hr : s.FiniteRate D)
    {U : K → OShell p D} {w : ℝ} (hw : 0 ≤ w) {e}
    (h : ∀ᶠ i in s.l, Printed S V (fun z => U z i) (s.n i * w) e)
    {c : K → ℝ} (hc : HarmOn V c)
    (ht : ∀ z, pt z ∈ V → Tendsto
      (fun i => (physical p (D i)).cost (U z i) / ((s.n i : ℝ)^2 * s.M i)) s.l (𝓝 (c z)))
    (hf : ∀ z, pt z ∈ V → ∀ᶠ d in buds z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.l,
      ∀ᶠ y in d.fronds, (physical p (D i)).rank (U y i) (U z i) /
        ((s.n i : ℝ)^2 * s.M i) ≤ ε) :
    BranchMovesOn s S V U

  /-- H1.7: we only need integrated cost constant and the pair Gauss/center. -/
  scrolls {V : Set (BLine K)} (hv : IsOpen V) {s : Scale}
    {D : ℕ → Type} [∀ i, AddCommGroup (D i)] [∀ i, Finite (D i)] [∀ i, PPower p (D i)]
    (hr : s.FiniteRate D)
    {U : K → OShell p D} {w : ℝ} (hw : 0 ≤ w)
    {c : ∀ i, Scroll V (D i)}
    (h : ∀ᶠ i in s.l, (c i).Writes (fun z => U z i) (s.n i * w))
    (hc : ∀ᶠ i in s.l, ∀ y, pt y ∈ V → ∀ z, pt z ∈ V →
      (physical p (D i)).cost (U y i) = (physical p (D i)).cost (U z i))
    (hp : Scroll.pair s c) :
    BranchMovesOn s (line K) V U

  /-- Gauss-rank convention is finite and is the limit on fronds. -/
  nib_finite {V : Set (BLine K)} {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
    {R} (a : Nib V D R) (d : Disk K) (hd : d.g ∈ V) (z : K) :
    valGap (hazeVal d) (a.gauze d hd) (a.middle d z) ≠ ⊤ ∧
      valGap (hazeVal d) (a.middle d z) (a.gauze d hd) ≠ ⊤
  bill_limit {V : Set (BLine K)} (hv : IsOpen V)
    {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
    {U : K → DShell p D} {w : ℝ} (hw : 0 ≤ w)
    {c : Scroll V D} (h : c.Writes U w)
    (d : Disk K) (hd : d.g ∈ V) (z : K) (hz : pt z ∈ V) :
    IntegrableOn (fun u => Real.exp u * (c.nib u).gaussRank d hd z) (slit p) ∧
      Tendsto (fun y => (physical p D).rank (U y) (U z)) d.fronds
        (𝓝 (c.bill d hd z))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
