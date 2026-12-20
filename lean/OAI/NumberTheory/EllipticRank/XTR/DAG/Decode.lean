module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Merge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

/-- `Reads x n a X` means the list, interpreted on the score range
`a` to `a+n`, passes as `X`. -/
structure Reads (x : ℤˢ → V.Sector) (n a : ℤˢ) (X : O.Flag) : Prop where
  ready : v.Ready n x
  clean : v.clean x
  box : X.ZOn a (a+n)
  cut (i) : v.pass (x i) = X.cut (a+i : ℤˢ)

variable {v} {m n a b : ℤˢ} {X Y : O.Flag}
variable {x y : ℤˢ → V.Sector}

theorem Reads.unique (r : v.Reads x m a X) (s : v.Reads x n a Y) : X = Y :=
  r.box.integral.ext s.box.integral fun t => by
    simpa using (r.cut (t-a)).symm.trans (s.cut (t-a))

namespace Ready

variable (h : v.Ready n x) (cx : v.clean x)
include h cx

theorem pass_steps : Flag.StepCuts (fun i => v.send _ (cx (i-a))) a (a+n) where
  anti _ _ e := v.pass_mono (cx _) (cx _) (h.anti (by linarith))
  full := by rw [send,h.below (by linarith),v.pass_north]
  empty _ e := by rw [send,h.above (by linarith),v.pass_south]

def decode (mn : FitsZ G n) (a : ℤˢ) (ma : G.Mod a) : O.Flag :=
  (h.pass_steps (a := a) cx).flag (by linarith [mn.nn]) ma
    (by push_cast; trop only [mn.mod,ma]) (by have lx : Legal x := h.leg; legal)

omit h cx in
@[legal] theorem legal_decode : Legal (@decode G H D κ C κ₂ E V O v) := by unfold decode; legal

theorem reads (mn : FitsZ G n) (a : ℤˢ) (ma : G.Mod a) :
    v.Reads x n a (h.decode cx mn a ma) where
  ready := h
  clean := cx
  box := Flag.StepCuts.zOn _
  cut i := by rw [decode,Flag.StepCuts.cut_int,send,add_sub_cancel_left]

end Ready

theorem reads_nil (v : Vertical D V O) : v.Reads v.nil 0 0 0 where
  ready := v.ready_nil
  clean := v.clean_nil
  box := by rw [add_zero]; exact Flag.zOn_zero
  cut i := by
    simp [nil,Flag.cut_zero, show (i:ℝˢ) ≤ 0 ↔ i ≤ 0 by norm_cast]
    split <;> simp_all

theorem Reads.merge (r : v.Reads x m a X) (s : v.Reads y n b Y) (mx : FitsZ G m) :
    v.Reads (v.merge mx x y) (m+n) (a+b) (X+Y) := by
  have lx : Legal x := r.ready.leg; have ly : Legal y := s.ready.leg
  have := mx.seg
  have := (mx.mono v.fine).seg
  have := mx.ne
  have c : v.clean (v.merge mx x y) := fun k =>
    v.tight_join (by legal) (fun _ => v.tight_inf (r.clean _) (s.clean _))
  refine ⟨ready_merge mx r.ready s.ready,c,?_,fun k => le_antisymm ?_ ?_⟩
  · rw [show a+b+(m+n) = (a+m)+(b+n) by ring]
    exact r.box.add s.box
  · refine v.pass_join_le (by legal) (fun i => v.tight_inf (r.clean _) (s.clean _)) ?_
    intro i
    rw [v.pass_inf (r.clean _) (s.clean _),r.cut,s.cut]
    exact Flag.le_cut_add (by push_cast; apply le_of_eq; ring)
  · have seg : G.Small (ZSeg a (a+m)) := by
      refine ⟨inferInstance,?_⟩
      rw [ZSeg.card,hintCast_add,show (a:ℝˢ)+m+1-a = (m:ℝˢ)+1 by ring]
      trop only [mx.mod]
    rw [r.box.add_cut (by linarith [mx.nn])]
    refine Sub.join_le ?_
    intro i
    let j := ZSeg.val i - a
    rw [show ZSeg.val i = a+j by unfold j; ring,
        show a+b+k-(a+j) = b+(k-j) by ring, ←r.cut,←s.cut,
        ← v.pass_inf (r.clean _) (s.clean _)]
    apply v.pass_mono (v.tight_inf (r.clean _) (s.clean _)) (c k)
    exact le_weave mx r.ready s.ready mx.nn le_rfl k j
      (sub_nonneg.mpr (ZSeg.lo i)) (by unfold j; linarith [ZSeg.hi i])

end OAI.NumberTheory.RankCircuits.XTR.Vertical
