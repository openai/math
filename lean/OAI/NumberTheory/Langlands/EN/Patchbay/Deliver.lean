module

public import OAI.NumberTheory.Langlands.EN.Patchbay.Mail
public import OAI.NumberTheory.Langlands.EN.Patchbay.PatchTracks
import OAI.NumberTheory.Langlands.EN.Socket.View

/-!
# Deliver posts to track arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Patchbay

open scoped Ac
open Arrows.Scene.Windows ALab WeightMonodromy

variable {I : Type} {F : LabelFamily I} {s : ULScale I} (B : Patchbay F s)
variable [Env] [SortTheorem] [UltraResults] [B.Mail]
variable (M : I → Type) (X Y Z : B.C)

theorem arrow_dial (f : B.Letters M X Y) :
    (B.tracks M).Arrow (fun p => B.S.boxDual Y.tgt X.tgt (B.dial M X Y p f)) := by
  rw [B.L.tracks_arrow_iff B.S X.tgt Y.tgt]
  intro h
  simp only [Socket.boxDual_def, eval_map_inc, Socket.state_view_graph]
  let A := X.rep.obj
  let D := Y.rep.obj
  let mic (i : I) (m : M i) :
      (X.rep.seq i × Y.rep.seq i) → (X.rep.seq i × Y.rep.seq i) :=
    fun z => (z.1 + - f i m z.2, z.2)
  have hx := B.L.stream_const (M := M)
    (anchor B.G A.lab (max 0 h) ⊗ₑ anchor B.G D.lab 0)
  refine hx.push_dynamic _ (fun i m => ⟨mic i m, Mail.all_map (B := B) i _ _ _⟩) ?_
  intro p z
  let x : ∀ i, X.rep.seq i := fun i => (z i).1
  let y : ∀ i, Y.rep.seq i := fun i => (z i).2
  rw [upperShear_symm_apply]
  refine Prod.ext ?_ rfl
  change X.rep.cls x + - B.dial M X Y p f (Y.rep.cls y) = X.rep.cls _
  rw [dial_cls, ← X.rep.cls_neg, ← X.rep.cls_add]
  rfl

theorem exists_deliver :
    ∃ T : B.Letters M X Y →+ Mor (B.port M X) (B.port M Y), ∀ p f,
      (B.path M p).map (T f) = B.S.boxDual Y.tgt X.tgt (B.dial M X Y p f) := by
  let t (f) : Mor (B.port M X) (B.port M Y) :=
    (B.tracks M).mkMor _ (B.arrow_dial M X Y f)
  have ev (p f) : (B.path M p).map (t f) = B.S.boxDual Y.tgt X.tgt (B.dial M X Y p f) :=
    (B.tracks M).path_map_mkMor ..
  refine ⟨.mk' t ?_, ev⟩
  intro f g
  apply B.path_ext M
  intro p
  rw [AF.map_add, ev, ev, ev, dial_add, map_add]

/-- Evaluate posts. -/
def deliver : B.Letters M X Y →+ Mor (B.port M X) (B.port M Y) :=
  (B.exists_deliver M X Y).choose

theorem path_deliver (p) (f) :
    (B.path M p).map (B.deliver M X Y f) = B.S.boxDual Y.tgt X.tgt (B.dial M X Y p f) :=
  (B.exists_deliver M X Y).choose_spec p f

theorem deliver_one : B.deliver M X X 1 = aid _ := by
  apply B.path_ext M
  intro p
  rw [path_deliver, dial_one, Socket.boxDual_id, AF.map_aid]
  rfl

theorem deliver_mul (f : B.Letters M Y Z) (g : B.Letters M X Y) :
    B.deliver M X Z (f.mul g) = B.deliver M X Y g ≫ₐ B.deliver M Y Z f := by
  apply B.path_ext M
  intro p
  rw [AF.map_seq, path_deliver, path_deliver, path_deliver, dial_mul,
    B.S.boxDual_comp _ Y.tgt]

theorem deliver_small {f : B.Letters M X Y} (hf : f.Small) :
    B.deliver M X Y f = 0 := by
  apply B.path_ext M
  intro p
  have h : Y.tgt.dual X.tgt (B.dial M X Y p f) = 0 := by
    rw [← map_zero (Y.tgt.dual X.tgt), Y.tgt.dual_eq]
    simpa only [Approx.zero_apply, sub_zero] using B.dial_small M X Y p hf
  rw [path_deliver, Socket.boxDual_def, h, AF.map_zero, AF.map_zero]

theorem deliver_congr {f g : B.Letters M X Y} (h : (f - g).Small) :
    B.deliver M X Y f = B.deliver M X Y g :=
  sub_eq_zero.mp ((map_sub _ f g).symm.trans (B.deliver_small M X Y h))

theorem deliver_static {f : B.Letters M X Y} (hf : f.Static) (p : ∀ i, M i) :
    (B.const M).map ((B.path M p).map (B.deliver M X Y f)) = B.deliver M X Y f := by
  apply B.path_ext M
  intro q
  rw [path_map_const, path_deliver, path_deliver, B.dial_static M X Y p hf q]

theorem deliver_typed [PatchTheorem] (f) :
    B.deliver M X Y (B.typed M X Y f) =
      B.load M X Y (fun i m => (B.Ss i).boxExact (Y.src i) (X.src i) (f i m)) := by
  apply B.path_ext M
  intro p
  rw [path_deliver, dial_typed, path_load, B.lift_boxExact X Y (fun i => f i (p i))]
  rfl

end OAI.NumberTheory.Langlands.EN.Patchbay
