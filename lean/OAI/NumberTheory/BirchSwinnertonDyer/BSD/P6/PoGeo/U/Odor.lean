module
public import OAI.NumberTheory.BirchSwinnertonDyer.TopImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Setup

/-!
# The volume period formula (accessor)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U

open BSD.Plate
open scoped BSD.Common.Analytic

variable {d : ℕ} (g : Poly (Fin d) Qbar)
local notation "q" => qbarComplex.toRingHom

lemma top_eq_impl : top g = Impl.top g := by
  rfl

lemma period_form (f : Reg g) :
    ((U g).scene q).period (form g q f) =
      (Sing.inflateN ((U g).pt q) ℂ d (top g f)).val := by
  rw [top_eq_impl, Impl.inflate_top]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U
