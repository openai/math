module

public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Action
public import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Integral
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic

/-!
# Retracts of line actions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Arr Ob

/-- Endpoints in the square are recoverable from the inclusion arrows,
so the typing of the square is unique. -/
lemma Sheet.Retract.Sq.retype {C : Sheet} {X X' Y Y' A A' B B' : C.Ob}
    {i j p q f f' : C.Arr}
    {R : Retract X X' i p} {S : Retract Y Y' j q}
    {T : Retract A A' i p} {U : Retract B B' j q}
    (h : R.Sq S f f') : T.Sq U f f' := by
  have := R.left.src.symm.trans T.left.src
  have := R.left.tgt.symm.trans T.left.tgt
  have := S.left.src.symm.trans U.left.src
  have := S.left.tgt.symm.trans U.left.tgt
  subst_vars
  exact h

namespace Coh.LineAction
variable {X : AG.Space KB} {W : Coh}

/-- Generic retract compatible with a pair of line actions. -/
structure Retract (F F' : W.LineAction X) (i p : W.G.Arr) : Prop where
  obj (L) : W.IRetract (F.obj L) (F'.obj L) i p
  map (L M : AG.Line X) {s} : s ∈ (M-L).sects →
    (obj L).gen.Sq (obj M).gen (W.η.arr (F.map L M s)) (W.η.arr (F'.map L M s))

namespace Retract
variable {F F' : W.LineAction X} {i p : W.G.Arr}
  (R : F.Retract F' i p)
include R

theorem over : F.Over i.src := fun L => (R.obj L).inc.on.src.symm

theorem over' : F'.Over i.tgt := fun L => (R.obj L).inc.on.tgt.symm

theorem gen : Sheet.Retract i.src i.tgt i p :=
  R.over 0 ▸ R.over' 0 ▸ (R.obj 0).gen

theorem square (L M : AG.Line X) {s} (hs : s ∈ (M-L).sects) :
    R.gen.Sq R.gen (W.η.arr (F.map L M s)) (W.η.arr (F'.map L M s)) :=
  (R.map L M hs).retype

theorem lift (L M : AG.Line X) {s} (hs : s ∈ (M-L).sects) :
    (R.obj L).lift.Sq (R.obj M).lift (F.map L M s) (F'.map L M s) :=
  ((R.obj L).sq_iff (R.obj M) (F.map_on ..) (F'.map_on ..)).mpr (R.map L M hs)

theorem projector : F'.Acts (i ⊚ p) :=
  ⟨fun L => (R.obj L).projector, fun L M _ hs => (R.map L M hs).comm⟩

theorem acts {f f'} (h : R.gen.Sq R.gen f f') (hf : F'.Acts f') : F.Acts f :=
  ⟨fun L => (R.obj L).sub (R.obj L) (hf.integral L) h.retype, fun L M _ hs =>
    ((R.square L M hs).comp h).eq_of_eq (h.comp (R.square L M hs)) (hf.comm L M hs)⟩

theorem ex (h : F'.Ex) : F.Ex := by
  refine ⟨fun L => (R.obj L).left, ?_, ?_, ?_, ?_⟩
  · intro L
    have hm : 1 ∈ (L-L).sects := by rw [sub_self]; exact AG.Line.one_mem
    exact (R.lift L L hm).eq_of_eq (R.obj L).lift.sq_id (h.map_one L)
  · intro L M s t hs ht
    exact (R.lift L M (add_mem hs ht)).eq_of_eq
      ((R.lift L M hs).add (R.lift L M ht)) (h.map_add L M hs ht)
  · intro L M N s t hs ht
    have hm := AG.Line.mul_mem ht hs
    rw [sub_add_sub_cancel] at hm
    exact ((R.lift M N ht).comp (R.lift L M hs)).eq_of_eq
      (R.lift L N hm) (h.map_comp L M N hs ht)
  · intro L D s t hs ht hst
    have col (L : AG.Line X) {s} (h : s ∈ D.sects) : s ∈ (L+D-L).sects := by simpa
    exact (h.shortExact L D hs ht hst).retract
      ((R.lift L _ (col L hs)).pair (R.lift L _ (col L ht)))
      ((R.lift _ _ (col (L+D) ht)).neg.copair (R.lift _ _ (col (L+D) hs)))

theorem linear [W.C.Linear KB] (h : F'.Linear) : F.Linear := by
  constructor
  intro L a
  have hm : algebraMap KB X.Fn a ∈ (L-L).sects := by
    rw [sub_self, AG.Line.mem_zero]
    exact X.Reg.algebraMap_mem _
  refine (R.lift L L hm).eq_of_eq ?_ (h.map_sca L a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨src_sca .., tgt_sca ..⟩
  · exact ⟨src_sca .., tgt_sca ..⟩
  · rwₒ [comp_sca, sca_comp]
  · rwₒ [sca_comp, comp_sca]

attribute [local wt] src_map tgt_map

theorem amp [W.Strict] {A A' j q} (S : W.IRetract A A' j q) :
    (F.amp A).Retract (F'.amp A') (i*j) (p*q) := by
  refine ⟨fun L => (R.obj L).mul S, ?_⟩
  intro L M s hs
  change Sheet.Retract.Sq _ _ (W.η.arr (F.map L M s * A.id))
    (W.η.arr (F'.map L M s * A'.id))
  rwₒ [W.η.arr_mul, W.η.arr_mul, W.η.arr_idT, W.η.arr_idT]
  exact ((R.map L M hs).mul S.gen.sq_id).retype

end Retract
end Coh.LineAction
end OAI.NumberTheory.BSD.RADCOM
