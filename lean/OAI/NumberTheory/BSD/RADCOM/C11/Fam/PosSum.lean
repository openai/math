module

public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordOps
public import OAI.NumberTheory.BSD.RADCOM.C11.World.PSDTest

/-!
# Operator evaluation on positive sums of charts

`Op.Robust` passes to blends: reachability depends only on regularity,
and at any given reached state the `Good` and `Rational` predicates
pass, by the blend calculus of integrality and tightness.

Free chart extension commutes with probing or testing a matrix chart.
Thus even after free extension, PSD tests are blends of probes (given
chart laws as usual). Apply to `WordOps` on a `Plane`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Energy Sheet

variable {C : Sheet}

namespace Chart.Blend

open CategoryTheory C11 AG

variable {S : Shell C} {F : S.F}
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {c : Chart S ℝ} {cs : ι → Chart S ℝ}
variable (h : c.Blend w cs)
include h

section
variable {k : Type} [Field k] {X Y : Space k} [C.Linear k]
variable {W : C.Ob} {P : Op W X}

theorem op_rational_iff (i) : P.Rational c F ↔ P.Rational (cs i) F :=
  forall_congr' fun _ => h.rational_iff i

variable [Nonempty ι]

theorem op_integral (hs : ∀ i, P.Integral (cs i) F) : P.Integral c F :=
  fun a => h.integral fun i => hs i a

theorem op_pure {f : X ⟶ Y} {e : P.Edge f} (hs : ∀ i, P.Pure (cs i) F e) :
    P.Pure c F e :=
  fun a => h.integral fun i => hs i a

variable [C.Ab] {q : S.Shapes}

theorem op_good (hs : ∀ i, P.Good (cs i) q F) : P.Good c q F where
  presentable := (hs (Classical.arbitrary _)).presentable
  law := h.law
  full := h.full fun i => (hs i).full
  strict := (hs (Classical.arbitrary _)).strict
  ok := (hs (Classical.arbitrary _)).ok
  eta := (hs (Classical.arbitrary _)).eta
  isom_zero := h.isom fun i => (hs i).isom_zero
  integral s t u v f := h.integral fun i => (hs i).integral s t u v f
  tight s t u v f g := h.tight fun i => (hs i).tight s t u v f g

theorem op_robust (hs : ∀ i, P.Robust (cs i) q F) : P.Robust c q F := by
  intro V a G g
  have k (i) := hs i (g.mono fun _ _ => (h.reg i).mp)
  exact ⟨h.op_good fun i => (k i).1, (h.op_rational_iff (Classical.arbitrary _)).mpr (k _).2⟩

end

theorem op_gauged [Nonempty ι] [C.Linear KB] [C.Ab] {W : C.Ob} {I : Type} [Fintype I]
    {q : S.Shapes} {P : GaugeOp W I}
    (hs : ∀ i, P.Gauged (cs i) q F) : P.Gauged c q F :=
  fun t => h.isom fun i => hs i t

end Chart.Blend

namespace Chart

variable {S : Shell C} {B : Blocks} {v : Dims B} (c : Chart S (Form v))

theorem free_test (X) : (c.test X).free = c.free.test X :=
  (c.map_free _ (map_sub X.dot)).symm

theorem free_probe (p) : (c.probe p).free = c.free.probe p := by
  refine (c.map_free (fun g => g.ev p.idx p.vec p.vec) ?_).symm
  exact fun a b => by
    rw [← Form.sq_dot, ← Form.sq_dot _ _ a, ← Form.sq_dot _ _ b, map_sub]

theorem matrixLaw_free_iff :
    c.free.MatrixLaw ↔ ∀ p, (c.probe p).free.Law :=
  forall_congr' fun p => by rw [c.free_probe]

theorem MatrixLaw.free [FreeTheory] [C.Ab] {c : Chart S (Form v)} (h : c.MatrixLaw) :
    c.free.MatrixLaw :=
  c.matrixLaw_free_iff.mpr fun p => FreeTheory.law (h p)

end Chart

namespace C11
variable [C.Tensor] {W : C.Ob} {β : Beta} {w : Plane β W}
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

namespace Plane
variable (w)

theorem free_test (q : I → UQuat) (X) :
    (w.test q X).free = (w.phase q).free.test X :=
  (w.phase q).free_test X

theorem free_probe (q : I → UQuat) (x) :
    (w.probe q x).free = (w.phase q).free.probe (β.probe x) :=
  (w.phase q).free_probe (β.probe x)

variable {w} {q : I → UQuat} {X : β.Form (I × Fin 2)}

theorem free_blend (h : (w.phase q).free.MatrixLaw)
    {ι : Type*} [Fintype ι] {x : ι → I × Fin 2 → ℝ}
    (hX : X = ∑ i, β.sq (x i)) :
    (w.test q X).free.Blend 1 (fun i => (w.probe q (x i)).free) := by
  simp only [free_test, free_probe]
  exact h.blend hX

theorem exists_free_blend (h : (w.phase q).free.MatrixLaw) (hX : 0 ≤ X) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (x : ι → I × Fin 2 → ℝ),
      (w.test q X).free.Blend 1 (fun i => (w.probe q (x i)).free) := by
  obtain ⟨ι, f, ne, x, hx⟩ := Beta.exists_sum_sq_ne hX
  exact ⟨ι, f, ne, x, free_blend h hx⟩

end Plane

namespace WordOps

variable [C.Linear KB] [C.Ab]
variable {P : WordOps W} {X : β.Form (I × Fin 2)}

namespace Valid
variable (h : P.Valid w.words) (q : I → UQuat)
include h

theorem matrixLaw : (w.phase q).free.MatrixLaw :=
  (w.phase q).matrixLaw_free_iff.mpr fun p =>
    (h.good (PProbe.arr q p.vec)).law

theorem test_good (hX : 0 ≤ X) :
    (P.point I).Good (w.test q X).free (w.test q X).famShapes (W.word I).familyBase := by
  obtain ⟨_, _, _, x, b⟩ := Plane.exists_free_blend (h.matrixLaw q) hX
  exact b.op_good fun i => h.good (PProbe.arr q (x i))

theorem test_gauged (hX : 0 ≤ X) :
    (P.point I).Gauged (w.test q X).free (w.test q X).famShapes (W.word I).familyBase := by
  obtain ⟨_, _, _, x, b⟩ := Plane.exists_free_blend (h.matrixLaw q) hX
  exact b.op_gauged fun i => h.gauged (PProbe.arr q (x i))

theorem test_rational (hX : 0 ≤ X) :
    (P.point I).Rational (w.test q X).free (W.word I).familyBase := by
  obtain ⟨ι, _, _, x, b⟩ := Plane.exists_free_blend (h.matrixLaw q) hX
  let i := Classical.arbitrary ι
  exact (b.op_rational_iff i).mpr (h.rational (PProbe.arr q (x i)))

end Valid

theorem Rich.test_robust (h : P.Rich w.words) (q : I → UQuat) (hX : 0 ≤ X) :
    (P.point I).Robust (w.test q X).free (w.test q X).famShapes (W.word I).familyBase := by
  obtain ⟨_, _, _, x, b⟩ := Plane.exists_free_blend (h.matrixLaw q) hX
  exact b.op_robust fun i => h.robust (PProbe.arr q (x i))

end WordOps
end C11
end OAI.NumberTheory.BSD.RADCOM
