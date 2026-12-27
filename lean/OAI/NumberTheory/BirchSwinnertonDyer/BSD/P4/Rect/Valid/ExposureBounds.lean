module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.CompactKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.ReadG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PlateEpi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FixedLaurent

/-!
# Exact sequences feeding the exposure/stability calculations

See `PlateEpi`, `FixedLaurent` for proofs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


open SharedCat Category
attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v
variable {p : Cfg} {C D D' : Type*}
  [Category.{v} C] [Category.{v} D] [Category.{v} D']
  [Abelian C] [Abelian D] [Abelian D']
  {X : Raw p C} {Y : Raw p D} {Z : Raw p D'}
  {x : Valid X} {y : Valid Y} {z : Valid Z}

namespace Valid
variable (x : Valid X)

/-- Cokernel already in the inner pro. -/
lemma fixed_laurent (s) (c) :
    Ind.yoneda.essImage (cokernel (x.gcIn s c ≫ x.gl.app s)) := by
  exact x.fixed_laurent_impl s c

/-- Every plate over the given face, even below the floor. -/
lemma plate_epi (B : Plate) :
    Epi (x.beamer.plate x.G B le_rfl) := by
  exact x.plate_epi_impl B

variable [fl : Flooring p]
lemma GA_epi (i) : Epi (x.GR.app i ≫ x.RA.app i) := by
  exact x.GA_epi_impl i

lemma KR_RA_ses : IsSES x.KR x.RA :=
  .of_app fun i ↦ ⟨x.KR_RA_exact.app i,inferInstance,
    @epi_of_epi _ _ _ _ _ (x.GR.app i) _ (x.GA_epi i)⟩

end Valid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
