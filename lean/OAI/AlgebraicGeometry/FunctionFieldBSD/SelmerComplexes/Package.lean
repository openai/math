module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Frame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Splits

/-!
# Arithmetic data for the index calculation

* `X` and `Y`: rational points of dual abelian varieties
* `h`: height pairing
* `Q`: quotient by local subgroups
* `S`: Tate–Shafarevich group
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
open Function

structure Package (F : Frame)
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (h : X →+ Y →+ ℚ)
    (Q S : Type*) [AddCommGroup Q] [AddCommGroup S] where
  good : F.Good
  negative (i : ℤ) : i < 0 → Subsingleton (F.ar.H i)
  high (i : ℤ) : 2 < i → Subsingleton (F.ar.H i)
  tf : Module.IsTorsionFree ℤ (F.ar.H 0)
  inc : F.ar.H 0 →+ X
  loc : X →+ Q
  delta : Q →+ F.ar.H 1
  out : F.ar.H 1 →+ S
  inj : Injective inc
  ex₁ : Exact inc loc
  ex₂ : Exact loc delta
  ex₃ : Exact delta out
  surj : Surjective out
  dual : F.ar.H 2 →+ Y →+ Circ
  splits : Flat.Splits dual
  pairing (b : F.ar.H 0) (y : Y) :
    ∃ z : ℤ, h (inc b) y = (z : ℚ) ∧
      ∀ (n : ℕ) [NeZero n], dual (Frame.cup good n rfl b) y = Circ.frac n z

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
