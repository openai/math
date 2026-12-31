module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Reel
public import OAI.NumberTheory.Langlands.PostBox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Replicate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameWk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameZip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Supports.FrameSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArrayBasic

/-!
# Fitting external boxes into the unit

To get the epi required in Reel, bound the number of axes by counting
all axes of a post (pack key pairs). Allocate equal shares of the unit
to each using P1 replication at a fresh wire.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Purity

open Langlands

open Langlands.ArithmeticIntersections.Packet
open Cut Ivl Set

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}

private theorem axis_of_post (A : Slots G ι S) (P : Post G ι) :
    ∃ K : Finset Key, K.Nonempty ∧ (↑K : Set Key) ⊆ Key.zone P.wires ∧
      (P.box A).hi = axis K := by
  let p := P.h.pack
  let q := P.v.pack
  let e := Frame.keys p.keys
  let f := Frame.keys q.keys
  have d : DirectKeys e.range f.range := by
    simp only [e, f, Frame.range_keys]
    exact (DirectKeys.zone (disjoint_singleton.mpr P.ne)).mono p.keys_zone
      (subset_inter q.keys_zone (fun _ => q.snd_of_mem_keys))
  refine ⟨d.frame.finite_range.toFinset, ?_, ?_, ?_⟩
  · let i : Idx (Mat.keys p.keys) := ⟨0, p.zero_mem_keys⟩
    let j : Idx (Mat.keys q.keys) := ⟨0, q.zero_mem_keys⟩
    exact ⟨_, (Finite.mem_toFinset _).mpr (d.frame.mem_range (Mat.pair i j))⟩
  · rw [Finite.coe_toFinset]
    rintro _ ⟨k, rfl⟩
    have m : e.across f k ∈ e.range ×ˢ f.range := by
      rw [← Frame.range_across]
      exact mem_range_self _
    simp only [e, f, Frame.range_keys] at m
    exact Key.zone_add
      (Key.zone_mono (singleton_subset_iff.mpr (P.wire_mem false)) (p.keys_zone m.1))
      (Key.zone_mono (singleton_subset_iff.mpr (P.wire_mem true)) (q.keys_zone m.2))
  · rw [Post.box, Slots.box, tensor_hi, A.obj_hi, A.obj_hi,
      axis, axis, tensor_place_of d, S.rect_top, S.cols_top]
    ext; rw [mem_place_top, mem_axis, Finite.coe_toFinset]

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [T2Space G] [Infinite ι] {A : Slots G ι S}

/-- Allocate equal shares. -/
private theorem shares (h : A.Seams) (κ : Type) [Fintype κ] [Nonempty κ] (p : Pack) :
    ∃ B : Ivl S, B.Bare ∧ Supports {p.wire} B ∧ 0 < B.rk ∧
      ∃ H : FrameSum S κ, H.Good Ivl.unit (fun _ => B) ∧ Supports {p.wire} H := by
  have c : 1 ≤ (Fintype.card κ : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card κ from Fintype.card_pos)
  have pos := zero_lt_one.trans_le c
  have a : 1 ≤ p.size := by
    unfold Pack.size
    exact_mod_cast (show 1 ≤ p.width from p.width_pos)
  obtain ⟨X, hX⟩ := MP.exists_mass G ι (sub_nonneg.mpr ((inv_le_one_of_one_le₀ c).trans a))
  let R : Chart G ι := ⟨p, X⟩
  have e : max R.width 0 = (Fintype.card κ : ℝ)⁻¹ := by
    change max (p.size - X.mass) 0 = _
    rw [hX, sub_sub_cancel, max_eq_left (inv_nonneg.mpr pos.le)]
  refine ⟨_, A.bare_obj R, h.mobile.supports_obj R, ?_, ?_⟩
  · rwa [h.mds.rk_obj, e, inv_pos]
  · apply h.mds.packing h.mobile R.pack (fun _ => R.base)
    change (∑ _ : κ, max R.width 0) = 1
    rw [Finset.sum_const, Finset.card_univ, e, nsmul_eq_mul, mul_inv_cancel₀ pos.ne']

theorem makeReel (h : A.Seams) (P : Post G ι) (p : Pack) (d : p.wire ∉ P.wires) :
    ∃ r : Reel (P.box A), Supports {p.wire} r.G ∧ Supports (insert p.wire P.wires) r.f := by
  obtain ⟨K, k, z, e⟩ := axis_of_post A P
  have : Nonempty (K : Type) := k.to_subtype
  obtain ⟨B, b, s, pos, H, hH, sH⟩ := shares h K p
  let I : Ivl S := (axis K).ivl
  have i : Supports P.wires I := (supports_axis z).ivlI
  have q : (P.box A).IsQuot I := ⟨bot_le, e⟩
  let F : FrameSum S K := FrameSum.axial Subtype.val K
  have sF : Supports P.wires F := .frame_axial (fun j => z j.prop) z
  have a : Apart B (I, (fun _ : K => (Ivl.unit : Ivl S)), F) :=
    ⟨_, _, Local.singleton _, P.wires_local, s,
      i.prod ((supports_pi.mpr (fun _ => Supports.unitK.ivlI)).prod sF),
      disjoint_singleton_left.mpr d⟩
  have good : F.Good I (fun _ => Ivl.unit) := FrameSum.good_axial_val _
  have g := good.wk b a
  rw [Ivl.unit_tensor] at g
  -- Identify the unit with axis(K) ⊗ B by matching direct sums; next
  -- descend along the quotient axis(K) → P.box.
  have iso := hH.iso_zipRel g (fun _ => iso_ident B)
  have ep : (P.box A ⊗ᵥ B).ident.Epic (I ⊗ᵥ B) (P.box A ⊗ᵥ B) :=
    ⟨(q.tensor (.refl _)).proj, ran_ident _⟩
  have sp := P.supports_box h
  have dt : Apart B (P.box A) :=
    ⟨_, _, Local.singleton _, P.wires_local, s, sp, disjoint_singleton_left.mpr d⟩
  refine ⟨⟨B, _, pos, iso.epic.seq ep, dt, b, P.bare_box A⟩, s, ?_⟩
  have l := subset_insert p.wire P.wires
  have m : {p.wire} ⊆ insert p.wire P.wires :=
    singleton_subset_iff.mpr (mem_insert ..)
  have t := s.mono m
  exact ((sH.mono m).zipRelK
    ((sF.mono l).frame_wk (i.mono l) (fun _ => Supports.unitK.ivlI) t)
    (fun _ => t.identK)).seqK ((sp.mono l).tensorI t).identK

end OAI.NumberTheory.Langlands.BlochKato.Square.Purity
