module

public import OAI.NumberTheory.HeckeWeil.AR.Bnd
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI

/-!
# The arithmetic register
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

universe u v

namespace Arith

variable {ι : Type v} {ν : ι → ℝ} (A : Arith.{u} ν)
    [AngleAPI.{u, v}]

/-- The underlying single-register angle data. -/
abbrev reg : Register ν where
  L := A.L
  X i := Bnd (A.Y i)
  ht := A.ht
  ht_nonneg := A.ht_nonneg
  ht_bot := A.ht_bot
  ht_top := A.ht_top
  spec i x t := ⟨A.spec i x t, (A.isSpec i).capped ..⟩
  isSpec i := {
    rate := (A.isSpec i).rate
    nonpos := fun x _ ht => Region.ext ((A.isSpec i).nonpos x ht)
    mono := fun h => (A.isSpec i).mono h
    bot := fun t => Region.ext ((A.isSpec i).bot t)
    top := fun ht => Region.ext ((A.isSpec i).top ht)
    len := fun x _ ht => (A.isSpec i).len x ht
    inf_anchor := fun x _ _ hs hst => Region.ext ((A.isSpec i).inf_anchor x hs hst)
    sup_anchor := fun x _ _ hs hst => Region.ext ((A.isSpec i).sup_anchor x hs hst)
  }
  angle := A.angle

lemma reg_spec_val (i : ι) (x : A.L) (t : ℝ) :
    (A.reg.spec i x t).val = A.spec i x t := rfl

end OAI.NumberTheory.HeckeWeil.AR.Arith
