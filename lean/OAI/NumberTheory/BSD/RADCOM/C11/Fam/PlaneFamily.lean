module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Fine
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordMake
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Visible
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Reach
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordHull
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordMetric

/-!
# Gauged families for plane systems

A plane with scalar integrality over ℂ yields the chart geometries
for the lifting criterion.

Assuming visibility at primitive letter directions, minimal letter
operators are robust and, if also gauged, extend to rich word systems.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet C11EC Energy

variable {C : Sheet} [C.Tensor] {β : Beta} {W : C.Ob}
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

namespace Plane
variable (w : Plane β W)

abbrev wordShell (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :=
  (W.word I).columnShell.free (w.chart I).Reg

abbrev letterShell := W.columnShell.free (w.chart Unit).unword.Reg

abbrev wordShapes [C.Ab] (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (w.wordShell I).Shapes :=
  (w.chart I).famShapes

abbrev letterShapes [C.Ab] : w.letterShell.Shapes :=
  (w.chart Unit).unword.famShapes

abbrev wordChart (p : I → PProbe) : Chart (w.wordShell I) ℝ :=
  (w.words.chart p).free

abbrev letterChart (p : PProbe) : Chart w.letterShell ℝ :=
  (w.words.letter p).free

theorem free_degree_quad (q : I → UQuat) (A : (W.word I).columnShell.Free) (x : C.Cut) :
    ∃ D : SymMat (I × Fin 2), ∀ z,
      (w.wordChart (PProbe.arr q z)).deg A x = D.ev z z := by
  let d := (w.phase q).deg A.base
  refine ⟨d (A.slice.pull x) () - d A.slice.lo (), fun z => ?_⟩
  rw [wordChart, Chart.free_deg, map_sub]
  rfl

theorem letter_free_degree_quad (q : UQuat) (A : W.columnShell.Free) (x : C.Cut) :
    ∃ D : SymMat (Fin 2), ∀ z,
      (w.letterChart ⟨q,z⟩).deg A x = D.ev z z := by
  let d := (w.phase (fun _ : Unit => q)).deg A.base.asWord
  let g t := (letterSubst β).pull (d t)
  refine ⟨g (A.slice.pull x) () - g A.slice.lo (), fun z => ?_⟩
  rw [letterChart, Chart.free_deg, map_sub]
  have h t : (g t).quad z = (w.words.letter ⟨q,z⟩).deg A.base t := by
    dsimp only [g]
    rw [Subst.quad_pull, letterSubst_act]
    rfl
  rw [← h, ← h]
  rfl

variable {w}
variable [C.Ab] [C.Rectangle] [C.Length] [C.Linear ℂ]
variable [Chart.FreeTheory]
variable (hw : w.words.Law) (hs : w.words.Scalars ℂ)
include hw hs

theorem liftBase (q : I → UQuat) :
    Op.LiftBase (W.word I)
      (fun z => w.wordChart (PProbe.arr q z))
      (w.wordShapes I)
      (W.word I).familyBase where
  law _ := Chart.FreeTheory.law (hw.law _)
  full z := Chart.FreeTheory.full (hw.law (PProbe.arr q z))
  strict := Shell.freeStrict ..
  reg h := h
  quad _ := w.free_degree_quad ..
  scalar z _ ok := (hs (PProbe.arr q z)).free (hw.law _) ok
  ok := (Chart.FreeTheory.embed_ok (hw.law (PProbe.arr q 0))).mp trivial
  eta := rfl

theorem liftBase_letter (q : UQuat) :
    Op.LiftBase W (fun z => w.letterChart ⟨q,z⟩)
      w.letterShapes W.familyBase where
  law _ := Chart.FreeTheory.law (hw.law_letter _)
  full z := Chart.FreeTheory.full (hw.law_letter ⟨q,z⟩)
  strict := Shell.freeStrict ..
  reg h := h
  quad _ := w.letter_free_degree_quad ..
  scalar z _ ok := (hs.letter ⟨q,z⟩).free (hw.law_letter _) ok
  ok := (Chart.FreeTheory.embed_ok (hw.law_letter ⟨q,0⟩)).mp trivial
  eta := rfl

end Plane

variable [C.Linear KB] [C.Linear ℂ] {w : Plane β W} {P : GaugeOp W (Fin 2)}

namespace GaugeOp

/-- Minimality and letter visibility in all primitive directions. -/
structure ClearLetter (P : GaugeOp W (Fin 2)) (w : Plane β W) : Prop where
  minimal : P.Minimal
  visible (p : PProbe) (v : Fin 2 → ℤ) :
    IsCoprime (v 0) (v 1) → (∑ i, (v i : ℝ) * p.x i) = 0 →
    P.Visible (w.letterChart p) W.familyBase (row 0 v)

namespace ClearLetter

variable [C.Ab] [C.Rectangle] [C.Length] [Chart.FreeTheory]
variable (h : P.ClearLetter w) (hw : w.words.Law) (hs : w.words.Scalars ℂ)
include h hw

private theorem rows {r : RowActor P I} (hr : r.Smallest) (p : I → PProbe) :
    r.point.ClearRows (w.wordChart p) (W.word I).familyBase (PProbe.xs p) := by
  intro i v hv hz
  apply (h.visible (p i) v hv hz).map (r.rowMap i)
  intro a ha
  change (w.words.chart p).free.Integral _ _ (r.act (r.row i a)).arr
  rw [hr.act]
  exact (hw.law p).embed_integral.mpr
    (hw.slot_integral p i ((hw.law_letter (p i)).embed_integral.mp ha))

variable [C.Ranked] [C.Tower KB ℂ] [Op.LiftService]
include hs

theorem robust (p : PProbe) :
    P.Robust (w.letterChart p) w.letterShapes W.familyBase :=
  (h.minimal.liftable_pair (Plane.liftBase_letter hw hs p.q)
    (fun v hv z => h.visible ⟨p.q,z⟩ v hv)).robust p.x

theorem fine (p : PProbe)
    (hp : P.Gauged (w.letterChart p) w.letterShapes W.familyBase) :
    P.Fine (w.words.letter p) :=
  let hr := h.robust hw hs p
  ⟨hr.good,hr.rational,hp⟩

variable [C.Compatible ℂ]

private theorem word {r : RowActor P I} (hr : r.Smallest) (p : I → PProbe) :
    r.point.Robust (w.wordChart p) (w.wordShapes I) (W.word I).familyBase :=
  ((hr.minimal h.minimal).liftable_rows (Plane.liftBase hw hs (PProbe.qs p))
    (fun z => h.rows hw hr (PProbe.arr (PProbe.qs p) z))).robust (PProbe.xs p)

variable [C.Compatible KB] [C.Biexact] [C.ProductLength]

theorem extend (hp : ∀ p, P.Fine (w.words.letter p)) :
    ∃ Q : WordOps W, Q.Extends P ∧ Q.Rich w.words := by
  obtain ⟨r,hr⟩ := WordActor.exists_smallest h.minimal
  refine ⟨r.ops, r.extends_ops,
    r.extends_ops.valid hw hp (fun p => h.word hw hs (hr _) p),
    fun p => h.word hw hs (hr _) p, hr.generates, ?_⟩
  intro I _ _ _
  obtain ⟨s,hsplit⟩ := ((hr I).minimal h.minimal).splitter_rows (h.rows hw (hr I) 0)
  exact ⟨s, fun p => hsplit
    ((Plane.liftBase hw hs (PProbe.qs p)).regularBase (PProbe.xs p))
    (h.rows hw (hr I) p)⟩

end ClearLetter
end GaugeOp
end OAI.NumberTheory.BSD.RADCOM.C11
