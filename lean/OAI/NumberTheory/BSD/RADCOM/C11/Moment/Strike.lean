module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs

/-!
# Generic strikes and preservation of interval calls
-/

@[expose] public section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open MeasureTheory OAI.NumberTheory.HeckeWeil.AR Set

variable {L : Type*} [Len L]

/-- Calls with an added indicator charge admit optimizers at generic strikes. -/
def Strike [SemilatticeInf L] (d : Deg L ℝ) : Prop :=
  ∀ x, d.Reg x → ∀ c : ℝ, 0 ≤ c → ∀ᵐ t, ∃ y,
    (d.plus (fun z => c * len (z ⊓ x))).Opt t y

/-- Extension with preservation of interval calls (even though the regular
set may grow). -/
structure Echo [Preorder L] (d d' : Deg L ℝ) : Prop where
  reg {x} : d.Reg x → d'.Reg x
  eq {x} : d.Reg x → d'.deg x = d.deg x
  bound {x y t b} (hx : d.Reg x) (hy : d.Reg y)
    (h : ∀ z ∈ Icc x y, d.Reg z → d.score t z ≤ b) :
    ∀ z ∈ Icc x y, d'.Reg z → d'.score t z ≤ b

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
