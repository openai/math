module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Saturation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} {A B : R.Bundle} {X : A.Cut} {U : Sb A.obj}

namespace IsSat

theorem rational (h : A.IsSat X U) : A.Rational X := ⟨U, h.1⟩

theorem le_iff (h : A.IsSat X U) {V : Sb A.obj} : V ≤ U ↔ A.fiber V ≤ X := by
  rw [← h.1, fiber, fiber, A.iso.hom_monic.push_le_push]
  exact R.le_closed_iff V U h.2

theorem unique (h : A.IsSat X U) {V : Sb A.obj} (k : A.IsSat X V) : U = V :=
  le_antisymm (k.le_iff.mpr h.1.le) (h.le_iff.mpr k.1.le)

end IsSat

theorem exists_isSat_iff : (∃ U, A.IsSat X U) ↔ A.Rational X := by
  refine ⟨fun ⟨_, h⟩ => h.rational, ?_⟩
  rintro ⟨U, rfl⟩
  refine ⟨U.proj.pull (R.tors _), ?_, R.isBundle_quot_pull _ _ inferInstance⟩
  rw [fiber, R.exact.sub_pull, R.sub_tors, Mor.pull_bot, ← R.exact.sub_ker, Sb.ker_proj]
  rfl

namespace Rational

variable (h : A.Rational X)
include h

theorem isSat : A.IsSat X (A.sat X) := by
  rw [sat, dite_eq_left (exists_isSat_iff.mpr h)]
  exact Exists.choose_spec _

theorem fiber_sat : A.fiber (A.sat X) = X := h.isSat.1

theorem le_sat_iff : U ≤ A.sat X ↔ A.fiber U ≤ X := h.isSat.le_iff

theorem sat_le_sat {Y : A.Cut} (k : A.Rational Y) : A.sat X ≤ A.sat Y ↔ X ≤ Y := by
  rw [k.le_sat_iff, h.fiber_sat]

/-- Saturated subbundle, generic object X.obj. -/
@[instance_reducible]
def subbundle : R.Bundle :=
  A.sub (A.sat X) X.incl X.incl_monic (by rw [h.fiber_sat, Sb.range_incl])

/-- Quotient bundle, generic object X.quot. -/
@[instance_reducible]
def quotBundle : R.Bundle :=
  A.quotient (A.sat X) h.isSat.2 X.proj X.proj_epic (by rw [h.fiber_sat, Sb.ker_proj])

@[simp] theorem subbundle_map : h.subbundle.map A (A.sat X).incl = X.incl :=
  sub_map ..

@[simp] theorem quotBundle_map : A.map h.quotBundle (A.sat X).proj = X.proj :=
  quotient_map ..

end Rational

theorem IsSat.sat_eq (h : A.IsSat X U) : A.sat X = U := h.rational.isSat.unique h

theorem rational_fiber (A : R.Bundle) (U : Sb A.obj) : A.Rational (A.fiber U) :=
  ⟨_, rfl⟩

theorem rational_range (A B : R.Bundle) (f : Mor A.obj B.obj) :
    B.Rational (A.map B f).range :=
  ⟨_, fiber_range ..⟩

theorem isSat_ker (A B : R.Bundle) (f : Mor A.obj B.obj) :
    A.IsSat (A.map B f).ker f.ker :=
  ⟨fiber_ker .., R.isBundle_quot_ker f⟩

theorem rational_ker (A B : R.Bundle) (f : Mor A.obj B.obj) :
    A.Rational (A.map B f).ker :=
  (isSat_ker ..).rational

@[simp] theorem sat_ker (A B : R.Bundle) (f : Mor A.obj B.obj) :
    A.sat (A.map B f).ker = f.ker :=
  (isSat_ker ..).sat_eq

@[simp] theorem rational_bot (A : R.Bundle) : A.Rational ⊥ :=
  ⟨⊥, A.fiber_bot⟩
@[simp] theorem rational_top (A : R.Bundle) : A.Rational ⊤ :=
  ⟨⊤, A.fiber_top⟩
@[simp] theorem sat_bot (A : R.Bundle) : A.sat ⊥ = ⊥ :=
  A.fiber_eq_bot.mp A.rational_bot.fiber_sat
@[simp] theorem sat_top (A : R.Bundle) : A.sat ⊤ = ⊤ :=
  top_unique (A.rational_top.le_sat_iff.mpr le_top)

namespace Rational

variable (h : A.Rational X)
include h

theorem push (B : R.Bundle) (f : Mor A.obj B.obj) : B.Rational ((A.map B f).push X) := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨_, fiber_push ..⟩

theorem isSat_pull (B : R.Bundle) (f : Mor B.obj A.obj) :
    B.IsSat ((B.map A f).pull X) (f.pull (A.sat X)) :=
  ⟨by rw [fiber_pull B A, h.fiber_sat], R.isBundle_quot_pull f _ h.isSat.2⟩

theorem pull (B : R.Bundle) (f : Mor B.obj A.obj) : B.Rational ((B.map A f).pull X) :=
  (h.isSat_pull ..).rational

theorem sat_pull (B : R.Bundle) (f : Mor B.obj A.obj) :
    B.sat ((B.map A f).pull X) = f.pull (A.sat X) :=
  (h.isSat_pull ..).sat_eq

variable {Y : A.Cut}

theorem sup (k : A.Rational Y) : A.Rational (X ⊔ Y) := by
  obtain ⟨U, rfl⟩ := h; obtain ⟨V, rfl⟩ := k
  exact ⟨_, fiber_sup ..⟩

theorem inf (k : A.Rational Y) : A.Rational (X ⊓ Y) := by
  obtain ⟨U, rfl⟩ := h; obtain ⟨V, rfl⟩ := k
  exact ⟨_, fiber_inf ..⟩

theorem sat_inf (k : A.Rational Y) : A.sat (X ⊓ Y) = A.sat X ⊓ A.sat Y := by
  apply eq_of_forall_le_iff
  intro V
  rw [(h.inf k).le_sat_iff, le_inf_iff, le_inf_iff, h.le_sat_iff, k.le_sat_iff]

end Rational

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
