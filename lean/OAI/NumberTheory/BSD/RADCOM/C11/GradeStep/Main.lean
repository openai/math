module

public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Step
import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Fil
import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Construct
import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.VLim

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Energy MeasureTheory Filter

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem Plane.Law.all_integral
    {D : Sheet} [D.Tensor] [D.Length] [D.Rectangle] [D.Linear KB]
    {β : Beta} {W : D.Ob} {w : Plane β W}
    (hw : w.Law) {a b : (W.word I).Col} {f : D.Arr} (hf : f :ₒ a.total ⟶ b.total) :
    (∀ q x, (w.probe q x).Integral a b f) ↔
    (w.chart I).Reg (a.plus b) f.graph ∧ 0 ≤ (w.chart I).deg (a.plus b) f.graph := by
  have t (q x) : (w.probe q x).d a = 0 := hw.total (PProbe.arr q x) a
  constructor
  · intro h
    exact ⟨(h 1 0).reg, fun q => Form.nonneg_iff_quad.mpr fun x =>
      ((h q x).deg_graph.trans (t q x)).ge⟩
  · intro h q x
    exact Chart.Rational.integral_of_le ⟨trivial,trivial,hf,h.1⟩
      (hw.law.law (PProbe.arr q x))
      ((t q x).le.trans (Form.nonneg_iff_quad.mp (h.2 q) x))

namespace Sample.Graded

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Length] [C.Complete] {β : Beta} {s : Sample C β}

theorem selector [C.Rectangle] [C.Linear KB] (h : s.Graded) (law : s.cen.Law)
    (S : Set (I → s.chain.ι)) :
    let f := ((s.fil.power I).stack.selector S).arr
    let A := (s.gr.word I).oneCol.plus (s.gr.word I).oneCol
    (s.cen.chart I).Reg A f.graph ∧ 0 ≤ (s.cen.chart I).deg A f.graph :=
  (law.all_integral ((s.fil.power I).stack.selector S).on).mp fun q x =>
    (h.cen.link (PProbe.arr q x)).selector_integral (law.law.law _) S

theorem spots_shifted [C.Rectangle] [C.ProductLength]
    (h : s.Graded) (q : I → UQuat) (x : I × Fin 2 → ℝ)
    (hm : Measurable (fun y => quadM (GVal.wordG y) x)) (A : (s.gr.word I).Col) :
    ((s.spots.power I).column A).Shifted
      ((s.cen.probe q x).D A) ((s.unc.probe q x).D A) (fun y => quadM (GVal.wordG y) x) := by
  refine (h.cen.link (PProbe.arr q x)).shifted (h.unc.link _) (s.spots_power I) hm
    (fun i => ?_) A
  simp only [wordShift, Pi.zero_apply, Finset.sum_const_zero, shift, Finset.sum_neg_distrib,
    GVal.wordG, quadM_blocks]
  exact (neg_add_cancel _).symm

end Sample.Graded

namespace GradeData

noncomputable def probeEval (β : Beta) {R : Type} [Fintype R] [DecidableEq R] (x : R → ℝ) :
    β.Form R →ₗ[ℝ] ℝ where
  toFun g := g.quad x
  map_add' := by simp [Form.quad, -Form.bilin_self]
  map_smul' := by simp [Form.quad, -Form.bilin_self]

variable [UPTheory] {u : Ultrafilter ℕ} {C D : Sheet}
  [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]
  [D.Tensor] [D.Rectangle] [D.Length] [D.Complete]
  [C.Linear KB] [D.Linear KB] [D.Linear ℂ]
  {F : (UP u (fun _ => C)).Map D} [F.PP] [F.Sym]
  {β : Beta} {S : Finset TBin} {s : ℕ → Sample C β}
  {w : Step F β}
variable [D.ProductLength]
variable {L : Label w.l.tgt.End GVal} (h : GradeData S s w L)
include h

theorem ends (I : Type) [Fintype I] :
    (w.l.word I).Endpoints (fun n => (s n).gr.word I) (w.l.tgt.word I) :=
  ⟨(h.lim.power I).src, (h.lim.power I).tgt⟩

variable [F.LengthPreserving]

theorem integral [FreeUl u] (q : I → UQuat) (x) :
    (L.power I).Integral (w.cen.probe q x) (w.l.tgt.word I).oneCol := by
  have hcol := (h.ends I).col_one
  intro E
  refine (h.step.cen.toLaw.all_integral ((L.power I).on_proj E)).mpr ?_ q x
  obtain ⟨A,hA⟩ := h.internal_word I E
  exact h.step.link_cen.lower (hcol.plus hcol) hA.graph (.of_forall fun n =>
    (h.step.seq.graded n).selector (h.step.seq.cen.stage n).toLaw (A n))

variable [D.Ab] [F.Total]

theorem shifted (q : I → UQuat) (x) (A : (w.l.tgt.word I).Col) :
    ((L.power I).column A).Shifted ((w.cen.probe q x).D A) ((w.unc.probe q x).D A)
      (fun y => quadM (GVal.wordG y) x) := by
  let a (n) := ((s n).gr.word I).colsCol A.I
  obtain ⟨m,hc⟩ := (h.ends I).exists_col A
  have : BorelSpace (I → GVal) := Pi.borelSpace
  have bound (p : I × Fin 2 → ℝ) : WeakLimit.SqBound u
      (fun n => (((s n).spots.power I).column (a n)).law) (fun y => quadM (GVal.wordG y) p) := by
    have b := (h.bounds.word p).smul_measure (Nat.card A.I) (by simp)
    simp only [Label.law_column, Label.law_power]
    simp only [Nat.cast_smul_eq_nsmul] at b
    exact b
  refine ((h.lim.power I).column hc).shifted
    (fun p => (probeEval β p).toAddMonoidHom) ?_
    ((h.step.link_cen.phase q).relax hc) ((h.step.link_unc.phase q).relax hc)
    bound ?_ x
  · exact LinearMap.isClosedEmbedding_of_injective
      (f := LinearMap.pi (probeEval β (R := I × Fin 2)))
      (LinearMap.ker_eq_bot.mpr (fun _ _ e => Form.ext_quad (congrFun e)))
  · exact fun p n => (h.step.seq.graded n).spots_shifted q p (bound p).cont.measurable (a n)

theorem gradeStep [FreeUl u] [Nonempty S] : GradeStep S s w L where
  coupled :=
    { grade := h.grade
      integral := h.integral
      shifted := h.shifted }
  unary_euler := h.unary_euler
  euler := h.euler
  internal := h.internal
  sel := h.sel
  internal_word := h.internal_word

end GradeData

public theorem gradeStep_service : GradeStepTheorem where
  exists_label hu hs hw := by
    have := FreeUl.of_nat hu
    obtain ⟨L,h⟩ := GradeData.exists_label hs hw
    exact ⟨L,h.gradeStep⟩

end OAI.NumberTheory.BSD.RADCOM.C11
