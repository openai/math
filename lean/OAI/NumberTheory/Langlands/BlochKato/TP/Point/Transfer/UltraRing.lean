module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd

/-!
# Transferring rings

For `T : Transfer src u s κ`, a family of commutative rings and a
proof `h : RingInput src u X` (multiplication and one eventually
equivariant), use `letI := T.commRing h`.

No ring action assumptions on `E.R` beyond the action on the underlying
module. In particular equivariance of multiplication means that for
each `m : E.M`, `(m • x) * (m • y) = m • (x * y)`. This need *not* hold for
scalars in all of `E.R`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Set

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

open Filter
open scoped Topology

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
variable {κ : I → Cardinal.{0}} (T : Transfer src u s κ)

/-- Requirement for lifting rings. -/
structure RingInput (src : I → Point) (u : Ultrafilter I) (X : I → Type)
    [∀ i, MulAction (src i).M (X i)] [∀ i, CommRing (X i)] : Prop where
  mul : ∀ᶠ i in u, (src i).Equivar (fun p : X i × X i => p.1 * p.2)
  one : ∀ᶠ i in u, ∀ m : (src i).M, m • (1 : X i) = 1

variable {X : I → Type} [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, CommRing (X i)] (h : RingInput src u X)

local instance : One (T.Obj X) := ⟨T.val (fun _ => 1)⟩
local instance : Mul (T.Obj X) := ⟨T.map₂ (fun _ p => p.1 * p.2)⟩

include h

theorem rep_one : ∀ᶠ ω in T.env, T.rep (1 : T.Obj X) ω = 1 :=
  T.rep_val h.one

theorem rep_mul (x y : T.Obj X) :
    ∀ᶠ ω in T.env, T.rep (x * y) ω = T.rep x ω * T.rep y ω :=
  T.rep_map₂ h.mul x y

theorem smul_one (m : T.target.M) : m • (1 : T.Obj X) = 1 :=
  T.smul_val h.one m

theorem smul_mul (m : T.target.M) (x y : T.Obj X) :
    m • (x * y) = (m • x) * (m • y) :=
  T.smul_map₂ h.mul m x y

variable [∀ i, ActsAdd (src i) (X i)]

/-- Lifted ring. -/
abbrev commRing : CommRing (T.Obj X) where
  mul_assoc x y z := by
    apply T.ext
    filter_upwards [T.rep_mul h (x*y) z, T.rep_mul h x (y*z), T.rep_mul h x y, T.rep_mul h y z]
      with _ a b c d
    rw [a, b, c, d, mul_assoc]
  one_mul x := by
    apply T.ext
    filter_upwards [T.rep_mul h 1 x, T.rep_one h] with _ a b
    rw [a, b, one_mul]
  mul_one x := by
    apply T.ext
    filter_upwards [T.rep_mul h x 1, T.rep_one h] with _ a b
    rw [a, b, mul_one]
  zero_mul x := by
    apply T.ext
    filter_upwards [T.rep_mul h 0 x, T.rep_zero (X := X)] with _ a b
    rw [a, b, zero_mul]
  mul_zero x := by
    apply T.ext
    filter_upwards [T.rep_mul h x 0, T.rep_zero (X := X)] with _ a b
    rw [a, b, mul_zero]
  left_distrib x y z := by
    apply T.ext
    filter_upwards [T.rep_mul h x (y+z), T.rep_add y z, T.rep_add (x*y) (x*z),
      T.rep_mul h x y, T.rep_mul h x z] with _ a b c d e
    rw [a, b, c, d, e, mul_add]
  right_distrib x y z := by
    apply T.ext
    filter_upwards [T.rep_mul h (x+y) z, T.rep_add x y, T.rep_add (x*z) (y*z),
      T.rep_mul h x z, T.rep_mul h y z] with _ a b c d e
    rw [a, b, c, d, e, add_mul]
  mul_comm x y := by
    apply T.ext
    filter_upwards [T.rep_mul h x y, T.rep_mul h y x] with _ a b
    rw [a, b, mul_comm]

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
