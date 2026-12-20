module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Cell
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Binary slot split

Binary version of the subdivision isomorphism.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

theorem Band.Bin.subdivision {I L R : Band} (s : I.Bin L R) :
    I.Subdivision (fun i => cond i R L) where
  disj := by
    rintro (_|_) (_|_) h
    · contradiction
    · exact s.disj
    · exact s.disj.symm
    · contradiction
  union_oc := by
    calc
      _ = L.oc ∪ R.oc := Set.ext fun _ => Set.mem_iUnion.trans Bool.exists_bool
      _ = _ := ?_
    unfold Band.oc
    rw [← s.lo, ← s.hi, s.mid,
      Set.Ioc_union_Ioc_eq_Ioc ((le_of_lt L.lo_lt_hi).trans s.mid.le) R.lo_lt_hi.le]

theorem Box.Bin.split {B L R : Box} (s : B.Bin L R) :
    B.Split (fun i => cond i R L) where
  part := by
    convert s.band.subdivision using 1
    funext i; cases i <;> rfl
  thick := by
    rintro (_|_)
    · exact s.h_left
    · exact s.h_right

namespace Sheet.Table

variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
  (h : F.PeriodRF P) {B L R : Box} (s : B.Bin L R) (w : ℝ)


open Coh.Place Arr

include h

theorem PeriodRF.localIso_res_pair {p} (hp : p ∈ P) (s : B.Bin L R) (w : ℝ) :
    (W.place p).LocalIso ((F.res B L w).pair (F.res B R w)) := by
  let A i := cond i R L
  let t := Stack.pair (F.S L w) (F.S R w)
  have ht : (F.slots A w).part = t.part := by funext i; cases i <;> rfl
  have e : (F.res B L w).pair (F.res B R w) =
      (F.slots A w).compare t ⊚ F.jointRes B A w := by
    refine t.pr_ext (X := F.S B w) (by unfold t; wt) (by wt) ?_
    intro i
    rwₒ [← comp_assoc, Stack.pr_compare _ _ ht, h.valid.pr_jointRes]
    cases i
    · exact fst_comp_pair (by wt) (by wt)
    · exact snd_comp_pair (by wt) (by wt) (by wt)
  rw [e]
  exact (LocalIso.of_iso _ (Stack.iso_compare _ _ ht)).comp
    (h.localIso_jointRes hp s.split w) (by wt)

include s

theorem PeriodRF.iso_eta_res_pair :
    (W.η.arr ((F.res B L w).pair (F.res B R w))).Iso := by
  obtain ⟨_,hp⟩ := P.exists_mem
  exact (h.localIso_res_pair hp s w).generic
    (by wt) (h.bundle_S B w) ((h.bundle_S L w).plus (h.bundle_S R w))

theorem PeriodRF.iso_res_pair :
    ((W.η.arr (F.res B L w)).pair (W.η.arr (F.res B R w))).Iso := by
  rwₒ [← W.η.arr_pairT]
  exact h.iso_eta_res_pair s w

end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
