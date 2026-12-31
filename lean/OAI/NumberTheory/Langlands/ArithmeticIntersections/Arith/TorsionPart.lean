module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Maximal torsion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

variable (R) {X Y : R.C}

theorem sub_eq_bot (U : Sb X) : R.η.sub U = ⊥ ↔ IsTorsion U.obj := by
  rw [AF.sub, ← le_bot_iff, ← Mor.ker_aid, Mor.range_le_ker_iff, Mor.seq_aid,
    map_eq_zero_iff_range R.exact, Sb.range_incl]
  exact ⟨fun h => ⟨h⟩, fun h => h.zero⟩

theorem isBundle_of_sub {X : R.C} (h : ∀ U : Sb X, R.η.sub U = ⊥ → U = ⊥) :
    IsBundle X := by
  constructor
  intro Y f hf
  rw [← Mor.seq_aid f, ← Mor.range_le_ker_iff, Mor.ker_aid, le_bot_iff]
  exact h _ (by rw [R.exact.sub_range, hf, Mor.range_zero])

/-- The largest torsion subobject. -/
def tors (X : R.C) : Sb X := (R.tors_max' X).choose

instance (X : R.C) : IsTorsion (R.tors X).obj :=
  ⟨(R.tors_max' X).choose_spec.1⟩

theorem le_tors {U : Sb X} : U ≤ R.tors X ↔ IsTorsion U.obj :=
  ⟨fun h => IsTorsion.of_monic (Sb.ofLE_monic h),
    fun h => (R.tors_max' X).choose_spec.2 _ h.zero⟩

theorem sub_tors (X : R.C) : R.η.sub (R.tors X) = ⊥ :=
  (R.sub_eq_bot _).mpr inferInstance

instance (X : R.C) : IsBundle (R.tors X).quot := by
  apply R.isBundle_of_sub
  intro U hU
  apply le_bot_iff.mp
  rw [← (R.tors X).proj_epic.pull_le_pull, Mor.pull_bot, Sb.ker_proj,
    R.le_tors, ← R.sub_eq_bot, R.exact.sub_pull, hU, Mor.pull_bot,
    ← R.exact.sub_ker, Sb.ker_proj, R.sub_tors]

theorem push_tors_le (f : Mor X Y) : f.push (R.tors X) ≤ R.tors Y := by
  rw [R.le_tors, ← R.sub_eq_bot, R.exact.sub_push, R.sub_tors, Mor.push_bot]

/-- Kernels of arrows to bundles have bundle quotient. -/
theorem isBundle_quot_ker (f : Mor X Y) [IsBundle Y] : IsBundle f.ker.quot :=
  IsBundle.of_iso f.quotKerIsoRange

/-- Pullbacks of subobjects with bundle quotient have bundle quotient. -/
theorem isBundle_quot_pull (f : Mor X Y) (V : Sb Y) (h : IsBundle V.quot) :
    IsBundle (f.pull V).quot := by
  have e : (f ≫ₐ V.proj).ker = f.pull V := by
    rw [← Mor.pull_bot, Mor.seq_pull, Mor.pull_bot, Sb.ker_proj]
  rw [← e]
  exact R.isBundle_quot_ker _

theorem le_closed_iff (U V : Sb X) (h : IsBundle V.quot) :
    U ≤ V ↔ R.η.sub U ≤ R.η.sub V := by
  refine ⟨fun h => R.η.sub_mono h, ?_⟩
  intro h'
  have e : U.incl ≫ₐ V.proj = 0 := by
    apply IsBundle.detect
    rw [AF.map_seq, ← Mor.range_le_ker_iff, ← R.exact.sub_ker, Sb.ker_proj]
    exact h'
  simpa using Mor.range_le_ker_iff.mpr e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
