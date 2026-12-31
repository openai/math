module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Passive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Replicate

/-!
# Scalar shadows of a seam
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

open Langlands

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

variable [Zoom] {B C : Ivl (zoom S 1)}

omit [Zoom] [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
lemma apart_wire_aux {α β : Type} [MulAction Sym α] [MulAction Sym β] {x : α} {y : β}
    (d : Apart x P) (hy : Supports {P.wire} y) : Apart x y :=
  (apart_singleton.mpr (Chart.apart_right.mp d)).of_support (Local.singleton _) hy

lemma std_unit :
    (Ivl.unit : Ivl S).map (zStd 1) = Ivl.unit := by simp [Ivl.unit]

variable [T2Space G] [Infinite ι]

lemma Seams.cyl_of_projections (h : A.Seams) {K : Ivl (zoom S 1)}
    {X Y : Cut (zoom S 1)} (b : K.Bare) (d : Apart (K,X) P)
    (hx : K.Has X) (hy : (K ⊗ᵥ A.zObj 1 P).Has Y)
    (test : ∀ a : Cut (zoom S 1), a.Hom (A.zObj 1 P) Ivl.unit → Supports {P.wire} a →
      ((A.zObj 1 P).collapse K a).image Y ≤ X) :
    Y ≤ K.cyl (A.zObj 1 P) X := by
  obtain ⟨_, p, _, hp, _, sep⟩ := h.freeCover P
  rw [Ivl.tensor_comm] at hy
  have dz := h.mobile.dzo d
  have step (s : Finset (Fin P.pack.width)) :
      ∃ C : Cut S, (A.obj P).Has C ∧ Supports {P.wire} C ∧
        (∀ i ∈ s, C ≤ (p i).ker) ∧ Y ≤ (A.zObj 1 P).corect K (C.map (zStd 1)) X := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨_, (A.obj P).has_hi, (h.mobile.supports_obj P).hiK, by simp, ?_⟩
      change Y ≤ (A.zObj 1 P).corect K (A.zObj 1 P).hi X
      rw [Ivl.corect_hi_left _ hx]
      exact hy.2
    | @insert i s _ ih =>
      obtain ⟨C,hc,sc,hs,l⟩ := ih
      obtain ⟨m,w⟩ := hp i
      have k := m.rel.has_ker
      refine ⟨C ⊓ (p i).ker, hc.inf k, sc.infK w.kerK, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with (rfl | hj')
        · exact inf_le_right
        · exact inf_le_of_left_le (hs j hj')
      rw [Cut.map_inf, Ivl.corect_inf_left (hc.map _) (k.map _) hx b
        (dz.prod ((apart_wire_aux d sc).stdCut.prod (apart_wire_aux d w.kerK).stdCut)),
        Cut.map_ker]
      refine le_inf l ?_
      have hm := m.map (zStd 1)
      rw [std_unit] at hm
      have dw := (apart_wire_aux d w).stdCut (k := 1)
      rw [← hm.collapse_rev_image hx b dz dw, ←
        (hm.collapse b dz.symm.fst.symm dw.symm.fst.symm).image_le_iff hy hx]
      exact test _ hm (w.zStd _)
  obtain ⟨C,hc,_,hs,l⟩ := step Finset.univ
  have e := (sep C (fun i => hs i (Finset.mem_univ _))).antisymm hc.1
  rw [e] at l
  rwa [← Ivl.corect_lo_left (A.zObj 1 P) hx]

lemma Seams.zTab_epi (h : A.Seams) (hp : 0 < P.width) (hf : F.mass = P.width) :
    ∃ a : Cut (zoom S 1), a.Epic Ivl.unit (A.zTab 1 P F) ∧ Supports {P.wire} a := by
  obtain ⟨i,e⟩ := (ev_width_trim hp hf).exists
  have q : (A.zTab 1 P F).IsQuot (A.zObj 1 (P.cut (trim F i))) := by
    refine ⟨?_, A.hi_zTab 1 P F⟩
    apply (A.zRep_zObj ..).lo.le (A.zRep_zTab ..).lo
    filter_upwards [tendsto_zMass.eventually (ge_mem_nhds (zMass_pos i))] with j hj
    obtain ⟨c,hc⟩ := exists_add_of_le (Real.toNNReal_le_toNNReal
      (sub_le_sub_left (div_le_div_of_nonneg_right hj (MP.mass_nonneg F)) 1))
    exact h.mds.slot_mono P (show trim F i ≤ trim F j by rw [trim,trim,hc,add_smul]; exact le_self_add)
  obtain ⟨a,b,⟨m,s⟩,_,t⟩ := h.freeRetract (e.trans_le (zMass_le_one i))
  have epi : (a.map (zStd 1)).Epic Ivl.unit (A.zObj 1 (P.cut (trim F i))) := by
    refine ⟨std_unit ▸ m.map _, ?_⟩
    have r := Cut.ran_seq_le b a
    rw [t,Ivl.ran_ident] at r
    rw [← Cut.map_ran, m.rel.has_ran.2.antisymm r]
    rfl
  exact ⟨_, epi.seq ⟨q.proj, Ivl.ran_ident _⟩,
    (s.zStd _).seqK (h.mobile.supports_zTab 1 P F).identK⟩

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
