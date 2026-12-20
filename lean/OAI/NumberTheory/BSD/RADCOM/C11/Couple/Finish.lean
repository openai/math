module
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Sections
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordMake
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Binary
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter

/-!
# Finishing OpStep from word families and primitive unary matching

* Uncentered validity by transfer.
* Event commutation by rationality.
* Word matching by product rule (requires commutation above and
  the unary matching, but no section-degree results).
* Apply section-degree results.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11.Assign.Valid
open Sheet Word GrAssign

variable [UPTheory] {u : Ultrafilter ℕ} {C D : Sheet}
  [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB]
  [D.Ab] [D.Tensor] [D.Rectangle] [D.Length] [D.Complete] [D.Linear KB] [D.Linear ℂ]
  {F : (UP u (fun _ => C)).Map D} [F.PP] [F.Sym]
  {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β}
  {w : Step F β} {L : Label w.l.tgt.End GVal} {A : Assign s w}

variable [D.ProductLength]
  [C.Biexact] [D.Biexact] [C.Compatible KB] [D.Compatible KB]
variable [CoupledPlane.API] [BinaryService]
variable (ha : A.Valid S s w L) (hl : GradeStep S s w L)
  {P : ∀ n, WordOps (s n).W} {Q : WordOps w.l.tgt}
  {p : ∀ n, GaugeOp (s n).W (Fin 2)} {q : GaugeOp w.l.tgt (Fin 2)}
  (xp : ∀ n, (P n).Extends (p n)) (xq : Q.Extends q)
  (m : ∀ v, IsCoprime (v 0) (v 1) →
    A.letter.MatchAt p (L.gradeSel S) (fun t => t.val) q v)
include ha hl xp xq m

omit [D.Linear ℂ] in
theorem match_words
    (comm : ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] E,
      (Q.point I).Comm (L.wordSel S I E)) :
    ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] {v}, PathRows v →
      (A.word I).MatchAt (fun n => (P n).point I) (L.wordSel S I) wordBin (Q.point I) v := by
  apply GoodSplit.induction_dec
  · intro I _ _ _ v hv
    let e := Equiv.ofUnique Unit I
    refine BinaryService.reindex (ha.setup I) ha.setup_letter
      (Equiv.uniqueProd _ I).symm ((unaryLabel S).symm.trans (renameLabel e S).symm)
      (ha.unique I) (fun n => (xp n I).some) (xq I).some ?_ ?_ (comm I) v ?_
    · intro t
      have h := hl.coupled.sel_rename e ((unaryLabel S).symm t)
      have id : (w.l.tgt.wordRename e).inv = w.l.tgt.id := by
        rw [Ob.wordRename_unique, Ob.word_unique]
        exact (Ob.iso_id _).inv_eq_of_left rfl (Arr.comp_id rfl)
      rw [id] at h
      rw [hl.coupled.sel_unary, Equiv.trans_apply, ← h]
      have f := (L.wordSel S Unit {(unaryLabel S).symm t}).on
      exact (Arr.comp_id (f.src.trans (Ob.word_unary _))).trans
        (Arr.id_comp (f.tgt.trans (Ob.word_unary _))).symm
    · intro t
      ext i j
      simp [wordBin, renameLabel_symm, unaryLabel_symm_apply]
    · rcases hv default with pv | pv
      · exact m _ pv
      · have e0 : v ∘ (Equiv.uniqueProd _ I).symm = 0 := funext pv
        rw [e0]
        exact BinaryService.zero ha.setup_letter
  · intro I J K _ _ _ _ _ _ _ _ _ ihj ihk e he v hv
    exact BinaryService.product (ha.setup I) (ha.setup J) (ha.setup K)
      (splitCoord e _) (splitLabel e S).symm
      (ha.product he) (fun n => (P n).product e) (Q.product e)
      (hl.coupled.sel_split e) (wordBin_split e)
      (comm I) v (ihj (fun j => hv (e (.inl j)))) (ihk (fun k => hv (e (.inr k))))

theorem opStep [Chart.FreeTheory] [GaugeOp.SecService] [C11EC.PathFacts] [Label.ColumnShift.API]
    (hw : w.Valid s)
    (pv : ∀ n, (P n).Valid (s n).plane.words)
    (pi : ∀ n, (P n).Integral (s n).plane.words)
    (qr : Q.Rich w.cen.words) :
    OpStep S s w L A P Q := by
  have comm (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (E) :
      (Q.point I).Comm ((L.power I).event E) :=
    (qr.toValid.fine (PProbe.arr 1 0)).comm_shift
      (hl.coupled.columnShift hw.cen.law hw.unc.law _ _) E
  have mets := ha.match_words hl xp xq m (fun I _ _ _ _ => comm I _)
  refine ⟨ha,pv,pi,WordOps.valid_of_fine ?_,qr,comm,fun hv => mets _ hv,?_,?_⟩
  · intro I _ _ _ x
    exact (qr.toValid.fine x).of_shift
      (hl.coupled.columnShift hw.cen.law hw.unc.law (PProbe.qs x) (PProbe.xs x))
  · intro I _ _ _ a v B d V ht h x
    exact ha.nonneg hw hl (fun n => (pv n).fine) (fun n y => pi n y) a v ht h x
  · intro I _ _ _ a v hv B d V ht h x perp
    exact ha.transverse hw hl (fun n => (pv n).fine) (fun n y => pi n y) (comm I)
      (mets I hv) a ht h perp

end OAI.NumberTheory.BSD.RADCOM.C11.Assign.Valid
