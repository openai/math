module
public import OAI.NumberTheory.BSD.C10.Match.SpanOps
public import OAI.NumberTheory.BSD.C10.Match.Tensor
public import OAI.NumberTheory.BSD.C09.Chart.SubquotTensorCut
public import OAI.NumberTheory.BSD.C09.Chart.SubquotSq

/-!
# Frame of a subquotient

Underlying interval endpoints, compatible with product and tensor.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.BSD.C10

variable {C : Stage} {A B X Y : C.Obj}

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

@[simps]
def frame (q : A.Subquot X) : BSD.C10.Span A where
  lo := q.pull ⊥
  hi := q.pull ⊤
  le := q.pull_mono bot_le

theorem frame_interval (s : BSD.C10.Span A) :
    (interval s.lo s.hi).frame = s := by
  apply BSD.C10.Span.ext
  · rw [frame_lo, pull_interval, Cut.pre_bot, inf_of_le_right s.le]
  · rw [frame_hi, pull_interval, Cut.pre_top]

theorem vol_frame (q : A.Subquot X) : q.frame.obj.vol = X.vol := q.intervalIso.vol_eq

theorem frame_refl (A : C.Obj) : (refl A).frame = .all A :=
  BSD.C10.Span.ext (refl_pull _) (refl_pull _)

theorem SqIso.map_frame {p : A.Subquot X} {q : B.Subquot Y}
    {e : A ≅ₒ B} {f : X ≅ₒ Y} (h : p.SqIso q e f) :
    p.frame.map e.hom = q.frame := by
  rw [h.eq_along]
  apply BSD.C10.Span.ext
  · rw [Span.map_lo, frame_lo, pull_along_bot, Hom.map_comap_of_surjective e.surjective, frame_lo]
  · rw [Span.map_hi, frame_hi, pull_along_top, Hom.map_comap_of_surjective e.surjective, frame_hi]

theorem frame_along (q : B.Subquot Y) (e : A ≅ₒ B) (f : X ≅ₒ Y) :
    (q.along e f).frame = q.frame.map e.symm.hom :=
  (q.sqIso_along e f).symm.map_frame.symm

section
variable {ι : Type} [Finite ι] {M N : ι → C.Obj}

theorem frame_pi (q : ∀ i, (M i).Subquot (N i)) :
    (pi q).frame = .direct (.pi M) (fun i => (q i).frame) :=
  BSD.C10.Span.ext (pi_pull_bot q) (pi_pull_top q)

theorem frame_pi_along (q : ∀ i, (M i).Subquot (N i))
    (d : Direct A M) (f : X ≅ₒ C.pi N) :
    ((pi q).along d.iso f).frame = .direct d (fun i => (q i).frame) := by
  apply BSD.C10.Span.ext
  · rw [frame_lo, pull_along_bot, pi_pull_bot]
    rfl
  · rw [frame_hi, pull_along_top, pi_pull_top]
    rfl
end

variable [C.Tensor] [C.TensorFlat]

theorem frame_tensor {ι : Type*} [Finite ι] {M N : ι → C.Obj} (q : ∀ i, (M i).Subquot (N i)) :
    (tensor q).frame = .tensor (fun i => (q i).frame) :=
  BSD.C10.Span.ext (tensor_pull_bot q) (tensor_pull_top q)

theorem frame_tens [C.TensorVol] [C.Strict] (q : A.Subquot X) (r : B.Subquot Y) :
    (q.tens r).frame = q.frame.tens r.frame := by
  apply BSD.C10.Span.ext
  · rw [frame_lo, Span.tens_lo, tens_pull_bot, frame_lo, frame_lo, frame_hi, frame_hi]
  · rw [frame_hi, Span.tens_hi, tens_pull_top, frame_hi, frame_hi]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
