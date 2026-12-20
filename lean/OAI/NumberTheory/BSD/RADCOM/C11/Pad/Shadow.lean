module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs

/-!
# Shadowing

A comparison of arithmetic realizations before and after tensoring
the generic carrier by a spectator object; at distinguished cuts,
passing to cylinders preserves degree and interval slope laws,
and there are synchronized interval optimizers at each strike.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Shadowing of degrees and optimizers on distinguished cuts.
Use when `S` has rank one, `B` lies over `S` times the carrier
of `A`, and `R` singles out distinguished regular cuts. -/
structure Shadowing (D : Coh) (S : D.G.Ob) (A B : D.C.Ob)
    (R : D.G.Cut → Prop) : Prop where
  left {x} : R x → D.Reg A x
  right {x} : R x → D.Reg B (S.full * x)
  deg {x} : R x → D.deg B (S.full * x) = D.deg A x
  slope {x y} : R x → R y → x ≤ y →
    ((D.D B).interval (S.full * x) (S.full * y)).slope =
    ((D.D A).interval x y).slope
  opt {x y} : R x → R y → x ≤ y → ∀ t,
    ∃ z z', ((D.D A).interval x y).Opt t z ∧
      ((D.D B).interval (S.full * x) (S.full * y)).Opt t z' ∧ z'.1 = S.full * z.1

end OAI.NumberTheory.BSD.RADCOM.Coh
