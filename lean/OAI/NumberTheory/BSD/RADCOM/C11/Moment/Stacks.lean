module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Mosaic
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.GrSecBasic
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.GroupColsAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Linear
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack

/-!
# Cross-incidence cuts

The outer cuts of the mosaic are matched with their counterparts at
the stages, and have the transverse vanishing. This follows from
`OpStep` by taking finite stacks.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet C11EC

lemma C11.GrAssign.Valid.groupCols {Ω : Type*} {C : Ω → Sheet} {D : Sheet}
    [∀ k, (C k).Linear KB] [D.Linear KB]
    [∀ k, (C k).Length] [D.Length]
    {W : ∀ k, (C k).Ob} {V : D.Ob}
    {gr : GrAssign W V} (h : gr.Valid KB)
    {ι : Type} [Finite ι] (J : ι → Type) [∀ i, Finite (J i)]
    {U : ∀ k, ι → (C k).Cut} (hu : ∀ k i, U k i ≤ ((W k).cols (J i)).full) :
    gr.cut (Sigma J) (fun k => ((W k).groupCols J).box (U k)) =
      (V.groupCols J).box (fun i => gr.cut (J i) (fun k => U k i)) := by
  classical
  have hb (k) : ((W k).groupCols J).box (U k) ≤ ((W k).cols (Sigma J)).full :=
    Stack.box_le_full ..
  apply le_antisymm
  · refine ((V.groupCols J).le_box_iff (h.ok hb)).mpr fun i => ?_
    rw [Ob.groupCols_pr]
    refine h.picks hb (fun k => hu k i) _ fun k => ?_
    rw [← Ob.groupCols_pr, Stack.map_pr_box _ (hu k)]
  · rw [Sheet.Stack.box_le_iff]
    intro i
    rw [Ob.groupCols_inc, V.scatter_eq_mtrx KB]
    refine h.incl (fun k => hu k i) hb _ fun k => ?_
    rw [← Ob.scatter_eq_mtrx, ← Ob.groupCols_inc]
    exact Sheet.Stack.map_inc_le_box ..

namespace C11.Moment

variable [UPTheory] {u : Ultrafilter ℕ} {C D : Sheet}
  [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [D.Ab] [D.Tensor] [D.Rectangle] [D.Length] [D.Complete]
  [C.Linear KB] [D.Linear KB]
  {F : (UP u (fun _ => C)).Map D} [F.PP] [F.Sym]
  {β : Beta} {S : Finset TBin} [Nonempty S]
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {s : ℕ → Sample C β} {w : Step F β} {L : Label w.l.tgt.End GVal}
  {A : Assign s w} {P : ∀ n, WordOps (s n).W} {Q : WordOps w.l.tgt}

variable {v : I × Fin 2 → ℤ}

def woven (S : Finset TBin) [Nonempty S] {W : D.Ob} (L : Label W.End GVal)
    (Q : WordOps W) (z : C11EC.Stack v) : D.Cut :=
  ((L.wordSel S I).cols z.ambient).glue (fun t => z.sec (Q.point I) (wordBin t))

lemma woven_spec [Chart.FreeTheory] (h : OpStep S s w L A P Q)
    (hw : w.unc.Law) (ε : I → ℤ) (he : ∀ i, ε i ^ 2 = 1)
    {d : BVec} (hd : IsCoprime (d 0) (d 1))
    (z : C11EC.Stack ((rowProj ε).mulVec d))
    (h0 : z.ValidAt 0) (hz : ∀ t : I → S, z.ValidAt (wordBin t)) :
    (((corridor I s w).d.free.test (Chamber.half β d)).deg
      (std (w.l.tgt.word I) z.ambient) (woven S L Q z) = 0) ∧
    ((corridor I s w).l.cols z.ambient).Cut
      (fun k => (((corridor I s w).s k).fil.cols z.ambient).cut
        (z.sec ((P k).point I) 0))
      (woven S L Q z) := by
  let v := (rowProj ε).mulVec d
  have hv : PathRows v := Chamber.rows he hd
  have large (i) : Large (wordBin (S := S)) v (z.d i) (z.S i) :=
    ⟨by simpa only [z.deg_zero] using h0.pos i,
     by simpa only [z.deg_zero] using h0.lt i,
     fun t => (hz t).pos i, fun t => (hz t).lt i⟩
  let W := w.l.tgt.word I
  let J (i) := (z.S i : Type)
  let X k := z.sec ((P k).point I) 0
  let Y i := (A.word I).grSec (fun k => (P k).point I) (z.a i) v (z.L i) (z.d i) (z.S i)
  have hx (k) : X k ≤ (((s k).W.word I).cols z.ambient).full := Sheet.Stack.box_le_full ..
  have setup := h.assign.setup I
  have hay : (A.word I).cut z.ambient X = (W.groupCols J).box Y := by
    unfold X C11EC.Stack.sec
    simp only [z.twist_zero, z.deg_zero]
    exact setup.valid.groupCols J (fun k i => GaugeOp.sec_le_full ..)
  have hax : (A.word I).cut z.ambient X = woven S L Q z := by
    rw [← (setup.stable hx).glue_const, woven, Selector.glue_eq_glue_iff]
    intro t
    rw [hay, C11EC.Stack.sec, Selector.cols_event,
      Ob.Hom.map_cols_sigma, Ob.Hom.map_cols_sigma]
    exact congrArg (W.groupCols J).box
      (funext fun i => h.matchAt hv (z.a i) (h0.twist i) (large i) t)
  rw [← hax]
  refine ⟨?_, h.assign.actual I z.ambient hx⟩
  rw [hay]
  let p : I → PProbe := fun _ => ⟨1, Chamber.transverse d⟩
  have reg (i) : (w.unc.words.chart p).Reg (W.colsCol (J i)) (Y i) :=
    (h.nonneg (z.a i) v (h0.twist i) (large i) p).1
  have zero (i) : (w.unc.words.chart p).deg (W.colsCol (J i)) (Y i) = 0 :=
    (h.transverse (z.a i) hv (h0.twist i) (large i) (p := p) (Chamber.perp_row ε d)).1
  have hz' : ((probe I w.unc).free.test (β.sq (Chamber.transverse d))).deg
      (std W z.ambient) ((W.groupCols J).box Y) = 0 := by
    erw [Mosaic.probe_test_sq_free]
    have law := hw.law.law p
    have st := (hw.law.columns p).stable_groupCols law J
    exact (law.embed_deg (st.box law reg)).trans
      ((st.deg_box law reg).trans (Finset.sum_eq_zero fun i _ => zero i))
  change ((probe I w.unc).free.test _).deg (std W z.ambient) _ = _
  rw [Chamber.half, Chart.deg_test, map_smul, LinearMap.smul_apply,
    ← Chart.deg_test, hz', smul_zero]

end C11.Moment
end OAI.NumberTheory.BSD.RADCOM
