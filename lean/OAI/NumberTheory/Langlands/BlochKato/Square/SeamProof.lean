module

public import OAI.NumberTheory.Langlands.SeamTheory
public import OAI.NumberTheory.Langlands.BlochKato.Square.SeamProjection

/-!
# Binary seam laws from folded knees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Langlands

open Section Langlands.ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {P Q : Post G ι} {F : Packets G ι} {i : Bool} {X : MP G ι}

theorem cut_pos : (P.cut F).Pos ↔ ∀ i, weight F i < P.w i := by
  simp only [Post.Pos, Post.w_cut, Pi.sub_apply, sub_pos]

theorem wt_single_lt (hp : P.Pos) (hx : X.mass < P.w i) (j) :
    weight (Pi.single i X) j < P.w j := by
  obtain rfl | h := eq_or_ne j i
  · simpa [weight]
  · simpa [weight,h] using hp j

theorem wt_zero_lt (hp : P.Pos) : ∀ j, weight (0 : Packets G ι) j < P.w j := by
  rw [weight_zero]; exact hp

variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S} (h : A.Seams)
include h

section

variable (P Q i X)

omit [T2Space G] [SecondCountableTopology G] [ZoomGeometry] in
theorem ampSub_slot (c : Ivl (zoom S 2)) :
    (P.box A).ampSub c (P.slot A i X) =
      (zBox A (P.cut (Pi.single i X)) ⊗ᵥ c).lo := by
  rw [← P.kernel_single h,ampSub_kernel _ h]

theorem has_deltaSlot : (delta A P Q).Has (deltaSlot A P Q i X) :=
  ⟨le_inf (delta A P Q).le (((P.has_slot h i X).ampSub (zBox A Q)).1),inf_le_left⟩

end

variable (d : Apart P Q) (hq : Q.Pos)
include d hq

section

variable (hp : P.Pos)
include hp

theorem cusp_deltaSlot (hx : X.mass < P.w i) :
    Cusp A P Q (Pi.single i X) (deltaSlot A P Q i X) := by
  rw [deltaSlot, ampSub_slot _ _ _ h]
  simpa only [add_zero, Post.cut_zero] using
    cusp_fixed h d (wt_single_lt hp hx) (wt_zero_lt hq)

theorem cusp_pitch_slot (hf : weight F = Q.w) (hx : X.mass < P.w i) :
    Cusp A P Q (F + Pi.single i X)
      ((pitch A P Q F).rev.image ((P.box A).ampSub (zTab A Q F) (P.slot A i X))) := by
  rw [add_comm,preimage_pitch h ((P.has_slot h i X).ampSub _),ampSub_slot _ _ _ h]
  exact cusp_rot h d hq (wt_single_lt hp hx) hf

end

section

variable [Infinite ι] (hp : (P.cut F).Pos)
include hp

theorem cusp_clip_slot (hx : X.mass < (P.cut F).w i) :
    Cusp A P Q (F + Pi.single i X)
      ((clip A P Q F).rev.image (deltaSlot A (P.cut F) Q i X)) := by
  rw [preimage_clip h d (has_deltaSlot _ _ _ _ h),deltaSlot, ← inf_assoc,
    inf_of_le_left (fwd_clip h d F).hi_le,
    ampSub_slot _ _ _ h,Post.cut_cut]
  have t := cut_pos.mpr (wt_single_lt hp hx)
  rw [Post.cut_cut,cut_pos] at t
  simpa only [add_zero, Post.cut_zero] using cusp_fixed h d t (wt_zero_lt hq)

theorem cusp_clip_slot_right (hx : X.mass < Q.w i) :
    Cusp A P Q (F + Pi.single i X)
      ((clip A P Q F).rev.image (deltaSlot A Q (P.cut F) i X)) := by
  have t := has_deltaSlot Q (P.cut F) i X h
  rw [delta_comm] at t
  rw [preimage_clip h d t,deltaSlot, delta_comm A Q, ← inf_assoc,
    inf_of_le_left (fwd_clip h d F).hi_le, ampSub_slot _ _ _ h,Ivl.tensor_comm]
  exact cusp_fixed h d (cut_pos.mp hp) (wt_single_lt hq hx)

theorem stitch_laws (hf : weight F = Q.w) : StitchLaws A P Q F := by
  have hp' : P.Pos := fun i => (hp i).trans_le (P.w_cut_le F i)
  have t := epic_clip h d hp hq
  refine ⟨⟨epic_pitch h d hp' hq hf,t,?_⟩,?_,?_⟩
  · exact (cusp_ker_pitch h d hp' hq hf).uniq h d hp' hq (cusp_ker_clip h d hp hq)
  · intro i X hx
    have k := cusp_pitch_slot h d hq hp' hf (hx.trans_le (P.w_cut_le F i))
    rw [stitch,Cut.image_seq,k.uniq h d hp' hq (cusp_clip_slot h d hq hp hx)]
    exact t.image_rev_image (has_deltaSlot _ _ _ _ h)
  · intro i X hx
    have hx' : X.mass < P.w i := hx.trans (by rw [← hf]; exact cut_pos.mp hp i)
    have k := cusp_pitch_slot h d hq hp' hf hx'
    rw [stitch,Cut.image_seq,k.uniq h d hp' hq (cusp_clip_slot_right h d hq hp hx)]
    apply t.image_rev_image
    rw [delta_comm]
    exact has_deltaSlot _ _ _ _ h

end

variable (hp : P.Pos)
include hp

theorem theta_laws (hf : weight F = Q.w) (hf' : weight F = P.w) :
    ThetaLaws A P Q F := by
  have t := epic_pitch h d.symm hq hp hf'
  rw [delta_comm] at t
  have e := (cusp_ker_pitch h d hp hq hf).uniq h d hp hq
    (cusp_ker_pitch h d.symm hq hp hf').symm
  have j := Cut.Junction.mk (epic_pitch h d hp hq hf) t e
  refine ⟨j, ?_⟩
  intro i X
  have w := hf'.symm.trans hf
  rcases lt_or_ge X.mass (P.w i) with hx|hx
  · have hx' : X.mass < Q.w i := w ▸ hx
    have c := cusp_pitch_slot h d hq hp hf hx
    rw [theta,Cut.image_seq,c.uniq h d hp hq
      (cusp_pitch_slot h d.symm hp hq hf' hx').symm]
    exact t.image_rev_image ((Q.has_slot h i X).ampSub _)
  · have hx' : Q.w i ≤ X.mass := w ▸ hx
    rw [P.slot_full h hx,Q.slot_full h hx', Ivl.ampSub_hi,Ivl.ampSub_hi]
    exact j.iso.epic.image_hi

theorem seam_laws [Infinite ι] : SeamLaws A P Q where
  rank := rk_delta h d hp hq
  slot_comm _ _ h₁ h₂ :=
    (cusp_deltaSlot h d hq hp h₁).uniq h d hp hq (cusp_deltaSlot h d.symm hp hq h₂).symm
  epic_pitch := epic_pitch h d hp hq
  stitch hf hc := stitch_laws h d hq hc hf
  theta := theta_laws h d hq hp

omit h d hp hq in
theorem seamTheory : SeamTheory where
  seamLaws h _ _ d hp hq := seam_laws h d hq hp

end OAI.NumberTheory.Langlands.BlochKato.Square
