module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Build

/-!
# Fractional lengths on local dual cuts

On torsion objects normalize bmass by the full bmass; across different
objects no compatibility needed. Use `attribute [local instance] Coh.blFrac`
to get `ValLat W.C.Back.Cut` on the whole dual lattice. This permits
reuse of all valuation lattice inequalities while working with length
fractions and changing ambients/hosts.

(Do not combine the instance with a sheet-Length instance for `W.C`,
which we don't expect.)
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

section
open scoped Classical
variable {C : Sheet} (q : C.Charge)

private def f (X : C.Ob) (U : C.Cut) : ℝ :=
  if MonotoneOn q (Set.Iic X.full) then q U / q X.full else 0

private lemma f_bot (X : C.Ob) : f q X ⊥ = 0 := by simp [f]

public def cutFractionLen (U : C.Cut) : ℝ := Cut.fiberSum (f q) U

public theorem cutFractionLen_val (U V : C.Cut) :
    cutFractionLen q (U ⊓ V) + cutFractionLen q (U ⊔ V) =
      cutFractionLen q U + cutFractionLen q V :=
  Cut.fiberSum_val _ (f_bot q) U V (by
    intro X A B
    unfold f
    split
    · rw [← add_div, q.val, add_div]
    · rfl)

public theorem cutFractionLen_mono : Monotone (cutFractionLen q) := by
    intro U V h
    refine Cut.fiberSum_mono _ (f_bot q) h fun X => ?_
    unfold f
    split
    next hmono =>
      exact div_le_div_of_nonneg_right
        (hmono (Set.mem_Iic.mpr inf_le_right) (Set.mem_Iic.mpr inf_le_right)
          (inf_le_inf_right _ h))
        (q.zero ▸ hmono (show (⊥ : C.Cut) ≤ X.full from bot_le) Set.self_mem_Iic bot_le)
    next => exact le_rfl

@[expose, instance_reducible] public def cutFractions : ValLat C.Cut where
  len := cutFractionLen q
  len_val := cutFractionLen_val q
  len_mono := cutFractionLen_mono q

end

namespace Coh

variable (W : Coh)

/-- Valuation on the dual coherent lattice, normalized on each
host with monotone dual charge. -/
@[instance_reducible, expose] public def blFrac : ValLat W.C.Back.Cut :=
  cutFractions W.bmass

attribute [local instance] blFrac

public theorem blFrac_len_bot : len (⊥ : W.C.Back.Cut) = 0 :=
  Cut.fiberSum_bot _

public theorem blFrac_eq {X : W.C.Back.Ob} {U : W.C.Back.Cut}
    (h : U ≤ X.full) (hmono : MonotoneOn W.bmass (Set.Iic X.full)) :
    len U = W.bmass U / W.bmass X.full :=
  (Cut.fiberSum_single _ (f_bot W.bmass) h).trans (ite_eq_left hmono)

end Coh
end OAI.NumberTheory.BSD.RADCOM
