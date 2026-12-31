module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division.AngularLocal

/-!
# Local tilt bounds (Ri3)

On a tilted spacetime patch we transfer the oriented estimates for the
horizontal error fields to estimates in the tilted frame. Orientation and
scale cost stay exactly as in the horizontal bills. For the quadratic
second-order field Z the transfer involves a new division: we sum Z before
re-splitting on tilted dyads, and here we claim the output bills only
above the bottom frequency.

We work in the tilted torus coordinates of a `Form` (rate one).
Horizontal torus coordinates are related by a simple shear.

* `LocalAPI.transfer`: transfer when we have horizontal wave price.
* `LocalAPI.second`: the second-order case (Z).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stat Render Micro EAlg Stat.D
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Stat.D.Division (Terrain)

local notation "N" => Freq.N

section

variable [Freq]

/-- Small smooth shear. -/
structure Slope (φ : Hy (V 3 → ℝ)) : Prop where
  per : Ev (TPer φ)
  nice : Nice sharp 1 1 φ
  small : Ev (∀ x, |φ x| ≤ 1 / 100)

/-- Horizontal to tilted coordinates, the negative shear.
Writing `(s,x)` for tilted and `(t,x)` for horizontal, `t = s + φ(x)`. -/
def fromLevel (φ : V 3 → ℝ) (y : V 4) : V 4 :=
  tx (y 0 + (-φ) (sp y)) (sp y)

def horizontal (φ : V 3 → ℝ) (x : V 3) : V 4 :=
  tx 1 (fun j => pd j φ x)

/-- In addition to the temporal condition in the form's own coordinates
(the tilted ones), we need it in the horizontal coordinates. -/
structure DualTime (φ : Hy (V 3 → ℝ)) (F : Hy Form) : Prop where
  slope : Slope φ
  rate : Ev (F.rate = 1)
  temporal (y : Hy (V 4)) (hy : Ev (y ∈ tsupport F.cut)) :
    Halo 2 {q : Ten ℝ × V 4 | Sliced (mat q.1) ∧ (Cone.ofSlice (mat q.1)).temporal q.2}
      ((F.val y).arg.g0, (F.val y).W *ᵥ horizontal φ (sp y))

variable {P I : Hy Type}

/-- A real masked bill in the patch. Labels `I`, parameter port `P`. -/
abbrev TCost (m : Family (Mask I)) (x : Bool) (tight : Prop)
    (p : Hy ℝ) (f : Family (P → I → Tensor)) (B : Hy ℝ) : Prop :=
  (masked subpow m x).Bill tight p
    (fun i : P × I => injectField ℂ (f i.1 i.2)) B

/-- A horizontal bill. -/
abbrev HCost (φ : Hy (V 3 → ℝ)) (m : Family (Mask I)) (x : Bool) (tight : Prop)
    (p : Hy ℝ) (f : Family (P → I → Tensor)) (B : Hy ℝ) : Prop :=
  TCost m x tight p (fun t k => f t k ∘ fromLevel φ) B

/-- Subpower-sized sum. -/
def Pile {E : Hy Type} [∀ [UIdx], AddCommMonoid E]
    (test : Family E → Prop) (f : Family E) : Prop :=
  ∃ (s : Hy (Finset ℕ)) (g : Family (ℕ → E)),
    (fun [UIdx] => (s.card : ℝ)) ≲ₛ 1 ∧
    (∀ i : Hy ℕ, Ev (i ∈ s) → test (g i)) ∧
    Ev (f = ∑ i ∈ s, g i)

/-- Assumptions for the leading wave `A`. Already transferred the bill
on `A` itself. Piecewise bounds for `w` in the horizontal slicing only.
Strengthened *horizontal* equation bound. -/
structure Primary (φ : Hy (V 3 → ℝ)) (F : Hy Form)
    (w : Family (P → Tensor)) (A : Family (P → I → Tensor)) : Prop where
  value (a : Bool) : TCost (mask a) (!a) True N A (N ^ (-1.5 : ℝ) / N)
  low : Pile (fun v : Family (P → Tensor) => ∃ k : Hy ℝ, Scale k ∧ k ≲ₛ N ∧ ∀ t : Family P,
    Slip False k (v t ∘ fromLevel φ) (1 / (N * bern k))) w
  motion (a : Bool) : HCost φ (mask a) (!a) True N
    (fun t i => F.lhs (A t i) + (2 : ℝ) • F.quadOp (w t) (A t i)) (N ^ (-1.5 : ℝ) / N)

def zPrice (a b : Bool) (p : Hy ℝ) : Hy ℝ :=
  if a = b then N ^ (-1.5 : ℝ) / p else N ^ (-2.5 : ℝ)

/-- Assumptions for second order, one orientation (`a`, `b` noise, `x` space).
Aggregate first: in the equation, restore the quadratic source in full,
allowing an unpriced term at low frequencies. -/
structure Secondary (φ : Hy (V 3 → ℝ)) (F : Hy Form)
    (A : Family (P → I → Tensor)) (Z : Family (P → I × I → Tensor))
    (a b x : Bool) : Prop where
  proper : a ≠ x ∨ b ≠ x
  value : Pile (fun g => ∃ k : Hy ℝ, High k ∧
    HCost φ (mask2 a b) x True k g (zPrice a b k / k)) Z
  source : ∃ low : Family (P → I × I → Tensor),
    (∀ (t : Family P) (i : Family (I × I)), Low (N ^ (0.46 : ℝ)) (low t i)) ∧
    Pile (fun g => ∃ k : Hy ℝ, High k ∧ HCost φ (mask2 a b) x True k g (zPrice a b k))
      (fun t i => F.lhs (Z t i) + F.quadOp (A t i.1) (A t i.2) - low t i)

end

class LocalAPI : Prop where
  transfer [Freq] [Later] {P I : Hy Type} [∀ [UIdx], Nonempty P] [∀ [UIdx], Nonempty I]
      {φ : Hy (V 3 → ℝ)} {F : Hy Form} {m : Family (Mask I)} {x : Bool} {p B : Hy ℝ}
      {u : Family (P → I → Tensor)} {η : Hy (V 4 → ℝ)} :
    Form.Good F → DualTime φ F → Screen 1 η → Ev (Nest η F.cut) → High p →
    HCost φ m x True p u (B / p) →
    HCost φ m x True p (fun t i => F.lhs (u t i)) B →
    TCost m x True p (fun t i y => Cyl.wrapFun η y • u t i y) (B / p)
  second [Freq] [Later] {P I : Hy Type} [∀ [UIdx], Nonempty P] [∀ [UIdx], Nonempty I]
      {φ : Hy (V 3 → ℝ)} {d : Hy Terrain} {w : Family (P → Tensor)}
      {A : Family (P → I → Tensor)} {Z : Family (P → I × I → Tensor)}
      {a b x : Bool} {η : Hy (V 4 → ℝ)} {p : Hy ℝ} :
    Division.Terrain.Good d → DualTime φ d.form → Screen 1 η → Ev (Nest η d.m₀) →
    Primary φ d.form w A → Secondary φ d.inner A Z a b x →
    High p → N ^ (0.46 : ℝ) ≺ₛ p → p ≲ₛ N →
    TCost (mask2 a b) x True p
      (fun t i y => Cyl.wrapFun η y • tLP p (Z t i) y) (zPrice a b p / p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt
