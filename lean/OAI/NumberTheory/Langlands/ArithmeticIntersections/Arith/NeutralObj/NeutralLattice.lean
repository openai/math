module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Lattice calculus for neutral subobjects

Inside a neutral ambient object, neutral subobjects are closed under the
lattice operations and push and pull along morphisms. Also under tensor
cylinders with neutral objects (assuming NeutralTensor).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralObj

open scoped Ac

variable {R : Arith} {X Y : R.C} {U U' : Sb X} {V : Sb Y}

theorem of_range_of_monic (h : NeutralObj X) {f : Mor X Y} (hf : f.Monic) :
    NeutralObj f.range.obj :=
  h.of_iso (f.range.incl_monic.iso hf f.range.range_incl)

theorem top (h : NeutralObj X) : NeutralObj (⊤ : Sb X).obj :=
  h.sub _ ((R.deg_top _).trans h.deg)

theorem bot (X : R.C) : NeutralObj (⊥ : Sb X).obj := by
  have hf : (0 : Mor 0 X).Monic := fun _ _ _ => Subsingleton.elim ..
  simpa using (zero R).of_range_of_monic hf

theorem push (hu : NeutralObj U.obj) (hy : NeutralObj Y) (f : Mor X Y) :
    NeutralObj (f.push U).obj := by
  simpa only [Mor.range_seq, Sb.range_incl] using hu.range hy (U.incl ≫ₐ f)

theorem push_of_monic (hu : NeutralObj U.obj) {f : Mor X Y} (hf : f.Monic) :
    NeutralObj (f.push U).obj := by
  simpa only [Mor.range_seq, Sb.range_incl] using hu.of_range_of_monic (U.incl_monic.seq hf)

theorem pull (hv : NeutralObj V.obj) (hy : NeutralObj Y) (hx : NeutralObj X)
    (f : Mor X Y) : NeutralObj (f.pull V).obj := by
  simpa only [Mor.ker_seq, Sb.ker_proj] using hx.ker (hy.quot V hv.deg) (f ≫ₐ V.proj)

theorem inf (hu : NeutralObj U.obj) (hu' : NeutralObj U'.obj) (hx : NeutralObj X) :
    NeutralObj (U ⊓ U').obj := by
  simpa only [Mor.push_pull, Sb.range_incl] using
    (hu.pull hx hu' U'.incl).push hx U'.incl

theorem sup (hu : NeutralObj U.obj) (hu' : NeutralObj U'.obj) (hx : NeutralObj X) :
    NeutralObj (U ⊔ U').obj := by
  have hq := hx.quot U' hu'.deg
  simpa only [Mor.pull_push, Sb.ker_proj] using
    (hu.push hq U'.proj).pull hq hx U'.proj

variable [R.NeutralTensor]

protected theorem tRight (hu : NeutralObj U.obj) (hy : NeutralObj Y) :
    NeutralObj ((tRight Y).sub U).obj := by
  have := hy.isBundle
  exact (hu.tensor hy).of_range_of_monic ((R.exact_right Y).map_monic U.incl_monic)

protected theorem tLeft (hv : NeutralObj V.obj) (hx : NeutralObj X) :
    NeutralObj ((tLeft X).sub V).obj := by
  have := hx.isBundle
  exact (hx.tensor hv).of_range_of_monic ((R.exact_left X).map_monic V.incl_monic)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralObj
