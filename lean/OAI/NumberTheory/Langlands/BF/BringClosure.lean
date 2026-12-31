module

public import OAI.NumberTheory.Langlands.Plume
import OAI.NumberTheory.Langlands.Rack.Maximal

/-!
# Performing signed-positive images

Right padding of players; plumes of a padded wire are just
paddings up to the biproduct distributivity isomorphism.
Closure for `BringAPI`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BF

open CategoryTheory.Langlands

open Rack
open scoped Ac
universe u v

section

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]

private theorem map_whisker (D : FB C) {A B : FB C} (f : Mor A B) :
    (bd C).map ((tRight D).map f) =
      (tRight (bd C D)).map ((bd C).map f) := by
  simp [tRight, bd_tensor']

private theorem map_distrib (A B D : FB C) :
    (bd C).iso ((tRight D).bipIso A B) =
      (tRight (bd C D)).bipIso (bd C A) (bd C B) := by
  refine IsoA.ext (bip.ext_in ?_ ?_)
  · calc
      _ = (bd C).map (((tRight D).bipIso A B).hom ≫ₐ bip.fst) := (AF.map_seq ..).symm
      _ = _ := by rw [AF.bipIso_hom_fst, map_whisker, AF.bipIso_hom_fst]; rfl
  · calc
      _ = (bd C).map (((tRight D).bipIso A B).hom ≫ₐ bip.snd) := (AF.map_seq ..).symm
      _ = _ := by rw [AF.bipIso_hom_snd, map_whisker, AF.bipIso_hom_snd]; rfl

end

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]
  {A B : Row (FB C)}

omit [LMS.CompletionTheory] in
/-- As in LMS.Stable. -/
private theorem shear_map {C D : Ac} (F : AF C D) {X Y} (f : Mor X Y) :
    F.map (bip.shear f).hom ≫ₐ (F.bipIso X Y).hom =
    (F.bipIso X Y).hom ≫ₐ (bip.shear (F.map f)).hom := by
  simp [bip.shear, AF.bipIso_lift, bip.seq_lift, Mor.seq_add]

theorem plume_pad (f : Wire A B) (D : Row (FB C)) (n : ℝ) :
    (FB.system C).act (.sumMul (fbSame A B) D)
      ((FB.system C).mul (plume f n) 0) = plume (pad f D) n := by
  let d := (bd C).iso ((tRight D.obj).bipIso A.obj B.obj)
  have e :
      (btensorIso (bshear f) (.refl _)).trans d = d.trans (bshear (pad f D)) := by
    unfold d
    rw [map_distrib]
    exact IsoA.ext (shear_map (tRight (bd C D.obj)) f)
  unfold plume
  rw [← D.point_base, ← Row.point_tensor, ← Row.point_act]
  apply congrArg
  rw [← act_refl (BL.base D.obj), BL.tensor_act, ← act_trans]
  change act ((btensorIso _ _).trans d) _ = _
  rw [e, act_trans]
  apply congrArg
  refine (BL.tensor_sum_left (shift (BL.base A.obj) n) (shift (BL.base B.obj) (-n)) _).trans ?_
  simp only [BL.shift_eq_move, BL.tensor_move_left, BL.tensor_base]; rfl

variable {Ω : Type v} {U : Set Ω} {m : Gens (FB.system C) Ω} {f : Ω → Wire A B}

theorem Player.padded (h : Player U m f) (D : Row (FB C))
    (mark : ∀ {X Y} (i : (X * D).Iso Y) {x}, x ∈ m X →
      (fun z => (FB.system C).act i ((FB.system C).mul (x z) 0)) ∈ m Y) :
    Player U m (fun z => pad (f z) D) := by
  induction h with
  | fixed => exact .fixed _
  | plume b p =>
    obtain ⟨_, b⟩ := b
    refine .plume ⟨_, fun z hz => (b z hz).tensor (bound_aid D.obj)⟩ (fun n => ?_)
    simp only [← plume_pad]
    exact mark _ (p n)
  | @seq A B C a b _ _ i j =>
    have eq (z) : pad (a z ≫ₐ b z) D = pad (a z) D ≫ₐ pad (b z) D := by
      rw [pad, pad, pad, btensor_seq, Mor.aid_seq]
    simp only [eq]
    exact i.seq j

variable {J : JensenTest Ω} {T : NatTransfer J (FB.system C)}
  {g : Gens (FB.system C) Ω}
  {x : Ω → FB.system C A} {y : Ω → FB.system C B}

theorem CastMember.padded (h : CastMember J g f) (D : Row (FB C)) :
    CastMember J g (fun z => pad (f z) D) :=
  Player.padded h D (fun {_ _} i {_} hx => Mark.act (Mark.mul hx (Mark.const 0)) i)

theorem CastMember.laxTransfer (h : CastMember J g f) (hg : g ≤ m)
    (hm : Maximal (Joint J (FB.system C)) m) (ht : T.Sends m) : Lax T f :=
  Player.lax (h.pull id (fun _ => id) (fun _ _ hx =>
    ⟨hm.1.bounded (hx hg hm), ht (.var (hx hg hm))⟩))

theorem CastMember.signed (h : CastMember J g f)
    (hx : Signed J _ g .pos x) (hy : Signed J _ g .pos y) :
    Signed J _ g .pos (fun z => bring (f z) (x z) (y z)) := by
  intro m hg hm T ht
  specialize hx hg hm T ht
  specialize hy hg hm T ht
  obtain ⟨_, b⟩ := h.bounded
  refine ⟨hasBound_bring _ (fun z => b z trivial) hx.1 hy.1, fun D w hw => ?_⟩
  simp only [bring_mul]
  have PX := hx.2 hw
  have PY := hy.2 hw
  have h' := CastMember.padded h D
  obtain ⟨_, b'⟩ := h'.bounded
  refine ⟨hasBound_bring _ (fun z => b' z trivial) PX.bounded PY.bounded, ?_⟩
  rintro _ rfl
  exact (bring_mono _ (PX.le _ rfl) (PY.le _ rfl)).trans
    (h'.laxTransfer hg hm ht PX.bounded PY.bounded)

end OAI.NumberTheory.Langlands.BF

universe u v

theorem OAI.NumberTheory.Langlands.BF.BringAPI.proved : BringAPI.{u,v} where
  lax _ _ _ _ h := h.lax
  image := CastMember.signed
