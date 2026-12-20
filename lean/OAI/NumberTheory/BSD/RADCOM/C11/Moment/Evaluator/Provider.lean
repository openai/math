module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Evaluator.Entries
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Integrality
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Reframe
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic

/-!
# Evaluating the ribbon

The maps are evaluated directly in specific frames. For the ambient
terms we reframe by the gauges. By `Entries`, the probe cuts are
then exactly the required stacked section cuts, and the coefficient
arrow is still the same scalar matrix.

All tightness is checked using evaluation in the free completion
and gauge isometry. When actors are integral, this pulls back to
tightness already in the column chart because evaluation is itself
isometrically standard.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet C11EC AG

variable {C : Sheet} [C.Linear KB] {W : C.Ob}
variable {I : Type} [Fintype I]

namespace GaugeOp.Comm

variable {P : GaugeOp W I} {e : W.End}
variable (hc : P.Comm e)
include hc

theorem arr_comm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (u : Matrix ι ι P.aff.Fn) (v : Matrix κ κ P.aff.Fn) (f) :
    (e.cols κ).arr ⊚ P.arr (W.colsStack _) (W.colsStack _) u v f =
      P.arr (W.colsStack _) (W.colsStack _) u v f ⊚ (e.cols ι).arr :=
  W.commute_opMat _ _ (fun _ _ => hc.act _)

theorem gaugeCols_comm {ι : Type} [Finite ι] (a : ι → I → Γ) :
    (e.cols ι).arr ⊚ P.gaugeCols a = P.gaugeCols a ⊚ (e.cols ι).arr := by
  rw [gaugeCols, Ob.Hom.arr_cols, Ob.colsMap,
    Sheet.Stack.diag_comp_diag _ _ _ (fun _ => Ob.Hom.on _),
    Sheet.Stack.diag_comp_diag _ _ _ (fun _ => Ob.Hom.on _)]
  congr 1
  funext i
  exact congrArg Ob.Hom.arr (hc.gauge (a i)).eq

theorem inv_gaugeCols_comm {ι : Type} [Finite ι] (a : ι → I → Γ) :
    (e.cols ι).arr ⊚ (P.gaugeCols a).inv = (P.gaugeCols a).inv ⊚ (e.cols ι).arr := by
  have h := P.iso_gaugeCols a
  refine h.mono.cancel (e.cols _).on.tgt (Arr.tgt_inv _) ?_
  erw [← Arr.comp_assoc, ← hc.gaugeCols_comm, Arr.comp_assoc, h.comp_inv,
    Arr.comp_id (e.cols _).on.src, ← Arr.comp_assoc, h.comp_inv, Arr.id_comp (e.cols _).on.tgt]

end GaugeOp.Comm

namespace Moment
namespace EvalHyp

variable [Chart.FreeTheory] [C.Ab] {P : GaugeOp W I}
  {d : Chart W.columnShell ℝ} (h : EvalHyp P d)
include h

theorem colStable (ι : Type) [Finite ι] :
    d.free.Stable (W.colsStack ι) (fun _ => W.familyBase)
      (W.columnShell.embed (W.colsCol ι)) :=
  h.law.embed_stable.mpr (h.columns.stable (W.colsCol ι))

theorem siteIsom [DecidableEq Γ] {w} (s : C11EC.Stack (I := I) w) :
    d.free.Isom (P.obj d.famShapes W.familyBase (W.colsStack _) s.Ambient (P.siteFrame s.site))
      (W.columnShell.embed (W.colsCol s.ambient)) (P.gaugeCols s.site) :=
  (h.good.stable_lines (fun _ => rfl) (fun i => P.base_spec (s.site i))).isom_diag h.good.law
    (h.colStable _) (fun i => h.gauged (s.site i))

theorem objIsom (hi : P.Integral d.free W.familyBase) {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Bundle (mp I) ι} {e} (he : P.Frame V e) :
    d.free.Isom (P.obj d.famShapes W.familyBase (W.colsStack _) V e)
      (W.columnShell.embed (W.colsCol ι)) (W.cols ι).id := by
  have hc := h.good.law
  exact (hi.obj hc h.good.full h.good.presentable (fun _ => rfl) he).change_tgt hc
    ((h.rat.amp hc h.good.full (fun _ => rfl)).isom_id hc (h.colStable _))

end EvalHyp

namespace BuildEvaluator

variable [DecidableEq Γ] {A : Matrix I (Fin 2) ℤ} {p q : Bool → BVec}
  {c : Incidence A p q} {B : BMat} {T : Matrix I I ℤ}
variable (r : Realization c B T) (P : GaugeOp W I)

private def quo (j : Bool) : C.Arr :=
  P.arr (W.colsStack _) (W.colsStack _) (P.siteFrame (c.neg j).site)
    (P.frame (r.Q j)) (r.π j)

private def raw : Ribbon C W.Col where
  P i := W.colsCol (c.pos i).ambient
  N j := W.colsCol (c.neg j).ambient
  S i := W.colsCol ((c.pos i).src T)
  Q j := W.colsCol ((c.neg j).target B (q j))
  Y := W.colsCol (middle B)
  a i := (c.pos i).secArr P T
  f i := P.arr (W.colsStack _) (W.colsStack _) ((c.pos i).srcFrame P T)
    (P.frame r.H) (r.f i)
  g j := P.arr (W.colsStack _) (W.colsStack _) (P.frame r.H)
    (P.frame (r.Q j)) (r.g j)
  b j := quo r P j ⊚ (P.gaugeCols (c.neg j).site).inv
  c i j := W.mtrx (c.coeff i j)

variable [PathFacts] (hs : T.IsSymm)
include hs

private theorem outer : (raw r P).Outer r P where
  cutP i := (c.pos i).im_secArr P T
  coeff _ _ := rfl
  cutN j := by
    have h : Sheet.Exact ((c.neg j).entry P T) (quo r P j) :=
      P.arr_exact (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        ((c.neg j).srcFrame_spec P T) ((c.neg j).siteFrame_spec P)
        (P.frame_spec _) ((r.valid_neg j).rows_mem hs) (r.π_mem j) (r.ses j)
    change (quo r P j ⊚ (P.gaugeCols (c.neg j).site).inv).ker = _
    rw [Arr.ker_comp, (P.iso_gaugeCols _).comap_inv, ← h.2, ← Arr.im_comp]
    · exact (c.neg j).im_secArr P T
    · exact Arr.tgt_inv _

private theorem incidence (i j : Bool) :
    (raw r P).g j ⊚ (raw r P).f i =
      (raw r P).b j ⊚ (raw r P).c i j ⊚ (raw r P).a i := by
  have col (ι : Type) [Finite ι] : ∀ i, (W.colsStack ι).part i = W := fun _ => rfl
  have hp := (c.pos i).srcFrame_spec P T
  have ha := (c.pos i).siteFrame_spec P
  have hb := (c.neg j).siteFrame_spec P
  have hy := P.frame_spec r.H
  have hq := P.frame_spec (r.Q j)
  have he := (r.valid_pos i).rows_mem hs
  simp only [raw, C11EC.Stack.secArr, C11EC.Stack.entry, quo]
  rw [← P.arr_mul (col _) (col _) (col _) hp hy hq (r.f_mem i) (r.g_mem j),
    r.eqn, Matrix.mul_assoc,
    P.arr_mul (col _) (col _) (col _) hp hb hq (Bundle.mul_mem (c.coeff_mem i j) he) (r.π_mem j),
    P.arr_mul (col _) (col _) (col _) hp ha hb he (c.coeff_mem i j),
    Incidence.coeffMat, P.arr_supported _ _ _ (c.coeff_zero i j), Arr.comp_assoc]
  congr 1
  rw [← Arr.comp_assoc (W.mtrx _), P.gaugeCols_supported _ _ _ (c.coeff_zero i j),
    Arr.comp_assoc, ← Arr.comp_assoc, (P.iso_gaugeCols _).inv_comp, Arr.id_comp]
  rfl

variable [C.Ab]

private def full (reg : W.Col → C.Cut → Prop) : Ribbon C W.columnShell.Free where
  P i := W.columnShell.embed ((raw r P).P i)
  N j := W.columnShell.embed ((raw r P).N j)
  S i := P.obj (W.columnShell.freeShapes reg) W.familyBase (W.colsStack _)
    ((c.pos i).Src T) ((c.pos i).srcFrame P T)
  Q j := P.obj (W.columnShell.freeShapes reg) W.familyBase (W.colsStack _)
    (r.Q j) (P.frame (r.Q j))
  Y := P.obj (W.columnShell.freeShapes reg) W.familyBase (W.colsStack _)
    r.H (P.frame r.H)
  a := (raw r P).a
  b := (raw r P).b
  c := (raw r P).c
  f := (raw r P).f
  g := (raw r P).g

variable [Chart.FreeTheory]

private theorem exact_full {d : Chart W.columnShell ℝ} (h : EvalHyp P d) :
    (full r P d.Reg).Exact d.free := by
  have col (ι : Type) [Finite ι] : ∀ i, (W.colsStack ι).part i = W := fun _ => rfl
  have hc := h.good.law
  have hp i := (c.pos i).srcFrame_spec P T
  have ha i := (c.pos i).siteFrame_spec P
  have hb j := (c.neg j).siteFrame_spec P
  have hy := P.frame_spec r.H
  have hq j := P.frame_spec (r.Q j)
  have he i := (r.valid_pos i).rows_mem hs
  have hm i := (r.valid_pos i).rows_mono hs
  have hπ j := (r.ses j).epi
  have ia i := h.siteIsom (c.pos i)
  have ib j := (h.siteIsom (c.neg j)).inv hc
  exact {
    mono_a i := (ia i).iso.mono.comp
      (P.arr_mono (col _) (col _) (hp i) (ha i) (he i) (hm i)) rfl
    epi_f i := P.arr_epi (col _) (col _) (hp i) hy (r.f_mem i) (r.epi i)
    mono_g j := P.arr_mono (col _) (col _) hy (hq j) (r.g_mem j) (r.mono j)
    epi_b j := (P.arr_epi (col _) (col _) (hb j) (hq j) (r.π_mem j) (hπ j)).comp
      (ib j).iso.epi (Arr.tgt_inv _)
    tight_a i := (ia i).comp_mono hc (ia i).iso.mono
      (h.good.tight_mono (col _) (col _) (hp i) (ha i) (he i) (hm i))
    tight_f i := h.good.tight_epi (col _) (col _) (hp i) hy (r.f_mem i) (r.epi i)
    tight_g j := h.good.tight_mono (col _) (col _) hy (hq j) (r.g_mem j) (r.mono j)
    tight_b j := (h.good.tight_epi (col _) (col _) (hb j) (hq j) (r.π_mem j) (hπ j)).comp_epi hc
      (ib j).toTight (ib j).iso.epi
    on_c _ _ := ⟨rfl,rfl⟩
    eq := incidence r P hs
  }

private theorem raw_spec (reg) : (raw r P).Raw r P reg where
  toOuter := outer r P hs
  P_eq _ := rfl
  N_eq _ := rfl
  Y_eq := rfl
  exact d _ h hi := by
    have hf := exact_full r P hs h
    have hc := h.good.law
    have hp i := h.objIsom hi ((c.pos i).srcFrame_spec P T)
    have hy := h.objIsom hi (P.frame_spec r.H)
    have hq j := h.objIsom hi (P.frame_spec (r.Q j))
    exact {
      mono_a := hf.mono_a
      epi_f := hf.epi_f
      mono_g := hf.mono_g
      epi_b := hf.epi_b
      tight_a i := h.law.embed_tight.mp ((hf.tight_a i).change_src hc (hp i))
      tight_f i := h.law.embed_tight.mp (((hf.tight_f i).change_src hc (hp i)).change_tgt hc hy)
      tight_g j := h.law.embed_tight.mp (((hf.tight_g j).change_src hc hy).change_tgt hc (hq j))
      tight_b j := h.law.embed_tight.mp ((hf.tight_b j).change_tgt hc (hq j))
      on_c := hf.on_c
      eq := hf.eq
    }

private theorem eval_spec (reg) : (full r P reg).Eval r P reg where
  cutP := (outer r P hs).cutP
  cutN := (outer r P hs).cutN
  coeff := (outer r P hs).coeff
  P_eq _ := rfl
  N_eq _ := rfl
  Y_eq := rfl
  S_obj _ := Op.eta_obj (W.columnShell.freeStrict reg)
  Q_obj _ := Op.eta_obj (W.columnShell.freeStrict reg)
  exact _ hd h := by
    subst reg
    exact exact_full r P hs h
  comm e hc := by
    refine ⟨fun i => ⟨?_, (hc.arr_comm _ _ _).symm⟩, fun j => ⟨(hc.arr_comm _ _ _).symm, ?_⟩⟩
    · simp only [full, raw, C11EC.Stack.secArr, C11EC.Stack.entry]
      rw [← Arr.comp_assoc (Ob.Hom.arr _), hc.gaugeCols_comm, Arr.comp_assoc (P.gaugeCols _),
        Arr.comp_assoc, hc.arr_comm]
    · simp only [full, raw, quo]
      rw [← Arr.comp_assoc (Ob.Hom.arr _), hc.arr_comm, Arr.comp_assoc, Arr.comp_assoc,
        hc.inv_gaugeCols_comm]

end BuildEvaluator

open BuildEvaluator

theorem evaluator [PathFacts] [Chart.FreeTheory] : Evaluator where
  evaluate r hs P reg := ⟨⟨_, raw_spec r P hs reg⟩, ⟨_, eval_spec r P hs reg⟩⟩

end Moment
end OAI.NumberTheory.BSD.RADCOM.C11
