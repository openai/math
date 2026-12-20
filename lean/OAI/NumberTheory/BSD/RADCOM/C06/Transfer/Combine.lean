module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Offset
public import OAI.NumberTheory.BSD.RADCOM.HMat.Span
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.PreRen

/-!
# Window for a stack
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet WallDom


theorem offset_image (s : Finset ℕ) {f : ℕ → ℕ} (inj : Function.Injective f) (A) :
    offset (s.image f) (A.ren f) = (offset s A).ren f := by
  simp [offset,HMat.ren_diagId inj.injOn]

namespace Lane

variable {g : Grid} (x : Lane g) {s : Finset ℕ} {A : HMat ℕ}

def win (s : Finset ℕ) := x.arity.axes ∪ s.image x.arity.up

def width := HMat.diagId x.arity.axes + x.dev

theorem width_valid : (rat x.arity.axes).Valid x.width :=
  (valid_diagId ..).add ⟨x.support,x.valid⟩

theorem width_on : x.width.On x.arity.axes := x.width_valid.on

def combine (A : HMat ℕ) := x.width + A.ren x.arity.up

theorem combine_valid (v : (rat s).Valid A) :
    (rat (x.win s)).Valid (x.combine A) :=
  valid_union x.width_valid (v.ren fun _ h => Finset.mem_image_of_mem _ h)

theorem offset_combine (s A) :
    offset (x.win s) (x.combine A) = x.stack (offset s A) := by
  have e : offset x.arity.axes x.width = x.dev := neg_add_cancel_left ..
  rw [win,combine,offset_union (x.arity.disjoint _),e,offset_image _ x.arity.up.injective]
  rfl

theorem tail_span (v : (rat s).Valid A) (pd : (x.combine A).PosDefOn (x.win s))
    {r : QRow ℕ} (hr : r.Cols s) :
    (x.combine A).span (x.win s) (r.renR x.arity.up) = A.span s r := by
  have on := v.on.ren x.arity.up
  have d := x.arity.disjoint s
  obtain ⟨pl,pr⟩ := (x.width_on.posDefOn_add_union on d).mp pd
  rw [combine, win, add_comm, Finset.union_comm,
    pr.span_add_union pl on x.width_on d.symm (hr.renR x.arity.up),
    HMat.span_ren _ _ _ x.arity.up.injective]

end Lane
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
