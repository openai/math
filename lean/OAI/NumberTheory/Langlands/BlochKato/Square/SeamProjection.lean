module

public import OAI.NumberTheory.Langlands.BlochKato.Square.SeamKnee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpRules
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk

/-!
# Clipping and pitching
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {A : Slots G ι S}
variable [Zoom]

variable {P Q : Post G ι}

section

variable (h : A.Seams)
include h

theorem apart_zTab {α : Type*} [MulAction Sym α] {x : α} (d : Apart x Q) (F) :
    Apart x (zTab A Q F) :=
  d.map (fun q => zTab A q F) (fun g => (smul_zTab _ h g F).symm)

theorem ampOK_tab (d : Apart P Q) (F) : (P.box A).AmpOK (zTab A Q F) :=
  ⟨bare_zTab ..,(apart_zTab h d F).symm.boxP h⟩

theorem rk_ampTab (d : Apart P Q) (hq : Q.Pos) {F} (hf : weight F = Q.w) :
    ((P.box A).amp (zTab A Q F)).rk = ZRank.lead 2 (vol P.w) := by
  rw [(ampOK_tab h d F).rk,P.rk_box h,rk_zTab _ h hq hf,ZRank.std_mul_lead,mul_one]

variable (P Q)

theorem quot_zTab (F) : (zTab A Q F).IsQuot (zBox A Q) :=
  ⟨lo_le_lo_zTab _ h _,hi_zTab ..⟩

theorem quot_zBox (F) : (zBox A (P.cut F)).IsQuot (zBox A P) :=
  ⟨Cut.map_mono (zStd 2) (P.has_kernel h F).1,rfl⟩

theorem ampSub_kernel (c : Ivl (zoom S 2)) (F) :
    (P.box A).ampSub c (P.kernel A F) = (zBox A (P.cut F) ⊗ᵥ c).lo :=
  Ivl.cyl_eq ((P.has_kernel h F).map (zStd 2)) c

end

variable [T2Space G] [SecondCountableTopology G]
variable [ZoomGeometry]

theorem fwd_delta (A : Slots G ι S) (P Q) :
    (delta A P Q).Fwd (zBox A P ⊗ᵥ zBox A Q) :=
  ⟨le_rfl,(has_delta ..).2⟩

variable (h : A.Seams)
include h

section

variable (P Q)

theorem fwd_pitch (F) :
    (delta A P Q).Fwd ((P.box A).amp (zTab A Q F)) :=
  (fwd_delta ..).trans ((Ivl.Fwd.refl _).tensor (quot_zTab _ h F).fwd)

theorem pitch_eq (F) :
    pitch A P Q F = (delta A P Q).step ((P.box A).amp (zTab A Q F)) := by
  rw [pitch,(quot_zTab _ h F).wk_proj (bare_zBox ..),Ivl.tensor_comm]
  rfl

theorem hom_pitch (F) :
    (pitch A P Q F).Hom (delta A P Q) ((P.box A).amp (zTab A Q F)) := by
  rw [pitch_eq _ _ h]; exact (fwd_pitch _ _ h F).hom_step

variable {P Q}

theorem preimage_pitch {F x} (hx : ((P.box A).amp (zTab A Q F)).Has x) :
    (pitch A P Q F).rev.image x = (delta A P Q).hi ⊓ x := by
  rw [pitch_eq _ _ h,Ivl.rev_step,(fwd_pitch _ _ h F).image_step' hx,inf_comm]

omit h in
private theorem epic_of_cusp {a : Cut (zoom S 2)} {J : Ivl (zoom S 2)}
    (h : A.Seams) (d : Apart P Q) (hp : P.Pos) (hq : Q.Pos)
    (ha : a.Hom (delta A P Q) J)
    {F : Packets G ι} (hc : Cusp A P Q F a.ker)
    (hf : weight F ≤ P.w + Q.w)
    (r : J.rk = ZRank.lead 2 (vol (P.w + Q.w - weight F))) :
    a.Epic (delta A P Q) J := by
  refine ⟨ha,ha.rel.has_ran.size_eq_rk.mp ?_⟩
  rw [← ha.rel.image_hi,ha.size_image_eq_gap (Ivl.has_hi _),hc.gap h d hp hq hf,r]

variable (d : Apart P Q) (hp : P.Pos) (hq : Q.Pos)
variable {F : Packets G ι} (hf : weight F = Q.w)
include d hp hq hf

theorem cusp_ker_pitch : Cusp A P Q F (pitch A P Q F).ker := by
  have t : ∀ i, weight (0 : Packets G ι) i < P.w i := by
    rw [weight_zero]; exact hp
  rw [pitch_eq _ _ h,(fwd_pitch _ _ h F).ker_step,inf_comm]
  simpa only [zero_add,Post.cut_zero] using! cusp_rot h d hq t hf

theorem epic_pitch :
    (pitch A P Q F).Epic (delta A P Q) ((P.box A).amp (zTab A Q F)) := by
  refine epic_of_cusp h d hp hq (hom_pitch _ _ h F) (cusp_ker_pitch h d hp hq hf) ?_ ?_
  · rw [hf]; exact le_add_of_nonneg_left (fun i => (hp i).le)
  · rw [rk_ampTab h d hq hf,hf,add_sub_cancel_right]

end

variable (d : Apart P Q) [Infinite ι]
include d

theorem fwd_clip (F) : (delta A P Q).Fwd (delta A (P.cut F) Q) := by
  refine ⟨((quot_zBox P h F).tensor (Ivl.IsQuot.refl _)).lo_le,?_⟩
  simpa using delta_le_cut h d F 0

theorem clip_eq (F) :
    clip A P Q F = (delta A P Q).step (delta A (P.cut F) Q) := by
  unfold clip deltaAct Ivl.ampRel
  rw [Cut.map_ident,(quot_zBox P h F).wk_proj (bare_zBox ..)]
  have u := fwd_clip h d F
  change (delta A P Q).step (zBox A (P.cut F) ⊗ᵥ zBox A Q) = _
  rw [(u.trans (fwd_delta ..)).step_eq,u.step_eq,lo_delta A (P.cut F)]

theorem preimage_clip {F x} (hx : (delta A (P.cut F) Q).Has x) :
    (clip A P Q F).rev.image x = (delta A P Q).hi ⊓ x := by
  rw [clip_eq h d,Ivl.rev_step,(fwd_clip h d F).image_step' hx,inf_comm]

variable {F : Packets G ι} (hp : (P.cut F).Pos) (hq : Q.Pos)
include hp hq

theorem cusp_ker_clip : Cusp A P Q F (clip A P Q F).ker := by
  rw [clip_eq h d,(fwd_clip h d F).ker_step,lo_delta,inf_comm]
  have t : ∀ i, weight (0 : Packets G ι) i < Q.w i := by
    rw [weight_zero]; exact hq
  have f : ∀ i, weight F i < P.w i := by
    unfold Post.Pos at hp; rw [Post.w_cut] at hp; exact fun i => sub_pos.mp (hp i)
  simpa only [add_zero,Post.cut_zero] using cusp_fixed h d f t

theorem epic_clip :
    (clip A P Q F).Epic (delta A P Q) (delta A (P.cut F) Q) := by
  have hp' : P.Pos := fun i => (hp i).trans_le (P.w_cut_le F i)
  refine epic_of_cusp h d hp' hq ?_ (cusp_ker_clip h d hp hq) ?_ ?_
  · rw [clip_eq h d]; exact (fwd_clip h d F).hom_step
  · unfold Post.Pos at hp
    rw [Post.w_cut] at hp
    exact fun i => (sub_pos.mp (hp i)).le.trans (le_add_of_nonneg_right (hq i).le)
  · rw [rk_delta h (d.symm.cutP F).symm hp hq,Post.w_cut,sub_add_eq_add_sub]

end OAI.NumberTheory.Langlands.BlochKato.Square
