module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
public import OAI.NumberTheory.Langlands.AF.SubquotDense

/-!
# Trimmedness and density via the generic-fiber functor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith)

theorem generic_proj_isIso (X : R.C) : (R.η.map (R.tors X).proj).IsIso := by
  rw [Mor.isIso_iff, Mor.monic_iff_ker, ← R.exact.sub_ker, Sb.ker_proj, R.sub_tors]
  exact ⟨rfl, R.exact.map_epic (R.tors X).proj_epic⟩

/-- Bundle over the given coherent object's generic fiber, via the bundle quotient. -/
@[instance_reducible]
def torsFree (X : R.C) : R.Bundle :=
  ⟨_, _, (R.generic_proj_isIso X).iso.symm, inferInstance⟩

theorem fiber_torsFree (X : R.C) (U) :
    (R.torsFree X).fiber U = R.η.sub ((R.tors X).proj.pull U) := by
  rw [R.exact.sub_pull]
  let i := (R.generic_proj_isIso X).iso
  change i.inv.push _ = i.hom.pull _
  exact (i.pull_eq_push _).symm

theorem rational_torsFree (X : R.C) (p) :
    (R.torsFree X).Rational p ↔ p ∈ Set.range R.η.sub := by
  refine ⟨fun ⟨U, hU⟩ => ⟨_, (R.fiber_torsFree X U).symm.trans hU⟩, ?_⟩
  rintro ⟨U, rfl⟩
  refine ⟨(R.tors X).proj.push U, ?_⟩
  rw [R.fiber_torsFree, R.exact.sub_pull, R.exact.sub_push]
  exact (R.generic_proj_isIso X).monic.pull_push _

theorem Trimmed.subquotDense_gen [Trimmed R] : R.gen.SubquotDense := by
  intro Y
  obtain ⟨A, p, f, hf⟩ := Trimmed.generated Y
  exact ⟨A, p.obj, p.incl, f, p.incl_monic, hf⟩

theorem Trimmed.subquotDense [Trimmed R] : R.η.SubquotDense := by
  intro Y
  obtain ⟨A, p, f, hf⟩ := Trimmed.generated Y
  exact ⟨A.obj, p.obj, _, f, p.incl_monic.seq A.iso.inv_monic, hf⟩

theorem trimmed_iff_subquotDense_gen : Trimmed R ↔ R.gen.SubquotDense := by
  refine ⟨fun _ => Trimmed.subquotDense_gen R, fun h => ⟨fun Y => ?_⟩⟩
  obtain ⟨A, Z, i, f, hi, hf⟩ := h Y
  have : i.factor.IsIso := by
    apply Mor.Monic.isIso _ i.factor_epic
    exact Mor.Monic.of_seq (show (i.factor ≫ₐ i.range.incl).Monic by rwa [i.factor_incl])
  exact ⟨A, i.range, _, this.iso.inv_epic.seq hf⟩

theorem trimmed_iff_subquotDense : Trimmed R ↔ R.η.SubquotDense := by
  refine ⟨fun _ => Trimmed.subquotDense R, fun h => (R.trimmed_iff_subquotDense_gen).mpr ?_⟩
  intro Y
  obtain ⟨X, Z, i, p, hi, hp⟩ := h Y
  exact ⟨R.torsFree X, Z, i, p, hi, hp⟩

theorem dense_range_sub [IsDense R] (X : R.C) : DenseRange (R.η.sub (X := X)) :=
  (R.torsFree X).dense.mono (fun p hp => (R.rational_torsFree X p).mp hp)

theorem isDense_iff_denseRange :
    IsDense R ↔ ∀ X : R.C, DenseRange (R.η.sub (X := X)) := by
  refine ⟨fun _ => R.dense_range_sub, fun h => ⟨fun A => ?_⟩⟩
  change DenseRange (A.iso.hom.push ∘ R.η.sub)
  exact DenseRange.comp (Function.Surjective.denseRange fun U =>
    ⟨_, A.iso.hom_epic.push_pull U⟩) (h _) A.iso.hom.continuous_push

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
