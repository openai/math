module

public import OAI.NumberTheory.Langlands.FRep.FRepInductionDefs
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.FRep.InductionRestriction

/-!
# Semisimplicity of induced representations in characteristic zero

Restrict to a finite-index normal core; there Mackey restriction splits into
a direct sum of restrictions along conjugate maps.
-/

public section

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands
open GroupTheory.Langlands

open Function

variable {k : Type} [Field k] {H G : Type*} [Group H] [Group G]

lemma Semisimple.ind_of_surjective {X : FRep k H} (hx : X.Semisimple)
    {f : H →* G} [f.range.FiniteIndex] (hf : Surjective f) :
    (X.ind f).Semisimple := by
  refine ((X.ind f).semisimple_comp_iff hf).mp (hx.of_injective (X.indCounit f) ?_)
  intro x y he
  change X.indEval f 1 x = X.indEval f 1 y at he
  refine ind_ext fun g => ?_
  obtain ⟨a,rfl⟩ := hf g
  rw [← mul_one (f a), indEval_mul, indEval_mul, he]

variable [CharZero k]

private lemma semisimple_ind_subtype (S : Subgroup G) [S.FiniteIndex]
    {X : FRep k S} (hx : X.Semisimple) :
    (X.ind S.subtype).Semisimple := by
  let N := S.normalCore
  let incl : N →* S := Subgroup.inclusion S.normalCore_le
  have hy : (X.comp incl).Semisimple := by
    let e := (Subgroup.subgroupOfEquivOfLe S.normalCore_le).symm
    exact (hx.res (N.subgroupOf S)).comp_of_surjective
      (f := e.toMonoidHom) e.surjective
  let e := (equivShrink.{0} (G ⧸ S.subtype.range)).symm
  have := Finite.of_injective _ e.injective
  let r i : G := (e i).out
  have hr : Bijective (fun i => (r i : G ⧸ S.subtype.range)) := by
    have eq (i) : (r i : G ⧸ S.subtype.range) = e i := Quotient.out_eq _
    simpa only [eq] using e.bijective
  let c i : MulAut N := MulAut.conjNormal (r i)⁻¹
  let a i : N →* S := incl.comp (c i).toMonoidHom
  have he := X.ind_split (g := N.subtype) S.subtype_injective a r hr (fun i x => by
    change x.1 * _ = _ * ((r i)⁻¹ * x.1 * ((r i)⁻¹)⁻¹)
    simp [← mul_assoc])
  refine ((X.ind _).semisimple_res_iff N).mp (he.semisimple.mpr (Semisimple.pi fun i => ?_))
  exact hy.comp_of_surjective (f := (c i).toMonoidHom) (c i).surjective

lemma Semisimple.ind {X : FRep k H} (hx : X.Semisimple)
    (f : H →* G) [f.range.FiniteIndex] : (X.ind f).Semisimple := by
  have := finiteIndex_range_of_surjective f.rangeRestrict_surjective
  exact (X.ind_trans f.rangeRestrict f.range.subtype).semisimple.mp
    (semisimple_ind_subtype _ (hx.ind_of_surjective f.rangeRestrict_surjective))

lemma semisimple_ind_iff (X : FRep k H)
    {f : H →* G} [f.range.FiniteIndex] (hf : Injective f) :
    (X.ind f).Semisimple ↔ X.Semisimple :=
  ⟨fun h => (((X.ind f).semisimple_comp_iff_of_finiteIndex f).mpr h).of_surjective
      (X.indCounit f) (X.indEval_surjective hf 1),
    fun h => h.ind f⟩

end OAI.NumberTheory.Langlands.FRep
