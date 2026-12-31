module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalOverlap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Integral record of overlap

Collision object of saturated quotients. Its local trace is the overlap.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

namespace Arith

variable {R : Arith} {v : Place R}

/-- An object recording the overlap. -/
structure OverlapRecord (A : R.Bundle) (p q : A.Cut) (X : R.C) : Prop where
  left : A.Rational p
  right : A.Rational q
  iso : Nonempty (IsoA X (A.sat p ⊔ A.sat q).quot)

theorem OverlapRecord.of_iso {A : R.Bundle} {p q : A.Cut} {X Y : R.C}
    (h : OverlapRecord A p q X) (i : IsoA Y X) :
    OverlapRecord A p q Y :=
  ⟨h.left, h.right, ⟨i.trans h.iso.some⟩⟩

theorem OverlapRecord.isTorsion {A : R.Bundle} {p q : A.Cut} {X : R.C}
    (h : OverlapRecord A p q X) (ht : p ⊔ q = ⊤) : IsTorsion X := by
  have hm : IsTorsion (A.sat p ⊔ A.sat q).quot := by
    rw [← Bundle.fiber_eq_top, Bundle.fiber_sup, h.left.fiber_sat, h.right.fiber_sat, ht]
  exact ⟨hm.zero.of_iso (R.η.iso h.iso.some)⟩

/-- Specialization agrees on rational cuts. -/
def Specialization.Rat (s : Specialization v) : Prop :=
  ∀ a b (A : R.Bundle) (p : A.Cut), A.Rational p → s.sp a b A p = v.spRat a b A p

/-- The record has trace the overlap. -/
theorem OverlapRecord.trace {A : R.Bundle} {p q : A.Cut} {X : R.C}
    (h : OverlapRecord A p q X) (e : v.Eval) {s : Specialization v}
    (hs : s.Rat) (d : ℝ) :
    e.trace X d = e.overlap s d A p q := by
  let F := v.reduce (-d) 0
  have hF : F.RightExact := v.reduce_rightExact ..
  let P := A.sat p ⊔ A.sat q
  have i : IsoA (F.sub P).quot (F X) :=
    (hF.quotComp_isIso P).iso.trans (F.iso h.iso.some.symm)
  unfold Place.Eval.overlap Place.Eval.trace
  rw [hs _ _ A p h.left, hs _ _ A q h.right, Place.spRat, Place.spRat,
      ← (v.reduce_rightExact ..).sub_sup]
  rw [← e.len_iso_aux (v.isLocal_reduce ..) i]
  exact eq_sub_of_add_eq' (e.len_exact (v.isLocal_reduce ..) (F.sub P).short).symm

end Arith

namespace Tape.Label

variable {R : Arith} {P : PrimePlaces R} {r : ℝ} {t : Tape P r}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Integral tape record. -/
abbrev Record (l : t.Label G) (w : ℝ) (A B : Profile G) (X : R.C) :=
  Arith.OverlapRecord (t.T w) (l.kernel w A) (l.kernel w B) X

theorem trace_record {l : t.Label G} {w A B X}
    (h : l.Record w A B X)
    {v : R.Place} (e : v.Eval) {s : Arith.Specialization v}
    (hs : s.Rat) (d : ℝ) :
    e.trace X d = e.tapeOverlap s l w d A B :=
  h.trace e hs d

end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : Place R}

theorem loss_nonneg_iSup (e : v.Eval) (X : R.C) :
    e.loss X = ⨆ t ≥ 0, ENNReal.ofReal (e.trace X t) := by
  refine le_antisymm (iSup_le fun t => ?_) (iSup₂_le fun t _ => e.trace_le_loss ..)
  rcases le_total 0 t with ht|ht
  · exact le_iSup₂_of_le t ht le_rfl
  refine le_iSup₂_of_le 0 le_rfl (congrArg ENNReal.ofReal ?_).le
  exact e.len_iso_aux (v.isLocal_reduce ..)
    ((v.reduce_isZero (neg_nonneg.mpr ht) X).iso (v.reduce_isZero (by simp) X))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
