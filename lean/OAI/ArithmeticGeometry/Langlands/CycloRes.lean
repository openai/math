module

public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import OAI.NumberTheory.Langlands.GaloisMap

/-!
# Restriction compatibility of the cyclotomic character
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
  (p : ℕ) [Fact p.Prime] (f : ClosureHom K L) (g : AbsGal L)

@[simp] theorem cyclo_galMap : cyclo K p (f.galMap g) = cyclo L p g := by
  apply Units.ext
  apply cyclo_unique
  intro n ζ hζ
  apply f.bar.injective
  rw [f.bar_galMap, map_pow]
  exact cyclo_spec p g _ (by rw [← map_pow, hζ, map_one])

@[simp] theorem cycloQ_galMap : cycloQ K p (f.galMap g) = cycloQ L p g := by
  rw [cycloQ_apply, cyclo_galMap, cycloQ_apply]

end OAI.ArithmeticGeometry.Langlands
