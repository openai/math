module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpZoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Supports.FrameSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameWk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PlaybackMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAxisRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRepRank

/-!
# Foil ranks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter

variable {S : Space} {k : ℕ} {r : Set Wire} {B : ZIdx → Ivl S}

lemma Foil.ev_rank (f : Foil k r B) :
    ∀ᶠ n in thinU.f, (B n).rk = zMass n ^ k := by
  filter_upwards [f.ev_frame] with n hn
  obtain ⟨_,F,h,_⟩ := hn
  have : Nonempty (Fin (zCount n ^ k)) := ⟨⟨0,pow_pos (zCount_pos n) k⟩⟩
  have e := h.rk_eq
  simp at e
  rw [zMass, inv_pow]
  exact (inv_eq_of_mul_eq_one_right e.symm).symm

lemma Foil.rank [Zoom] (f : Foil k r B) : (zIvl k B).rk = ZRank.lead k 1 := by
  rw [f.zRep.rk,ZRank.cls_eq_lead_iff f.zRep.bdd_rk]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [f.ev_rank] with n h
  rw [h, div_self (pow_pos (zMass_pos n) k).ne']

variable {l : ℕ} {s : Set Wire} {C : ZIdx → Ivl S}

lemma FramedI.tensor (h : FramedI B) (g : FramedI C) :
    FramedI (fun i => B i ⊗ᵥ C i) := by
  obtain ⟨_,hx⟩ := Framed.bdd h
  obtain ⟨_,hy⟩ := Framed.bdd g
  exact Framed.of_le fun i => Cut.tensor_mono (hx i) (hy i)

lemma Foil.weaken (h : Foil k r B) (hs : Local s) (hrs : r ⊆ s) : Foil k s B where
  loc := hs
  framed := h.framed
  supports i := (h.supports i).mono hrs
  ev_frame := h.ev_frame.mono fun _ ⟨b,_,g,f⟩ => ⟨b,_,g,f.mono hrs⟩

lemma Foil.tensor (h : Foil k r B) (g : Foil l s C) (d : Disjoint r s) :
    Foil (k+l) (r ∪ s) (fun i => B i ⊗ᵥ C i) where
  loc := h.loc.union g.loc
  framed := h.framed.tensor g.framed
  supports i := ((h.supports i).mono Set.subset_union_left).tensorI
    ((g.supports i).mono Set.subset_union_right)
  ev_frame := by
    filter_upwards [h.ev_frame,g.ev_frame] with i hi gi
    obtain ⟨b,F,hF,sF⟩ := hi
    obtain ⟨c,G,hG,sG⟩ := gi
    let e : Fin (zCount i ^ (k+l)) ≃ Fin (zCount i ^ k) × Fin (zCount i ^ l) :=
      Fintype.equivOfCardEq (by simp [pow_add])
    have : Nonempty (Fin (zCount i ^ l)) := ⟨⟨0,pow_pos (zCount_pos i) l⟩⟩
    have hG' := hG.wk' b ⟨r,s,h.loc,g.loc,h.supports i,
      .prod (.ivlI .unitK) (.prod (supports_pi.mpr fun _ => g.supports i) sG),d⟩
    rw [Ivl.tensor_unit] at hG'
    refine ⟨b.tensor c, _, (hF.comp fun _ => hG').reindex e, ?_⟩
    refine ((sF.mono Set.subset_union_left).frame_comp fun _ => ?_).frame_reindex _
    exact (sG.mono Set.subset_union_right).frame_wk (.ivlI .unitK)
      (fun _ => (g.supports i).mono Set.subset_union_right)
      ((h.supports i).mono Set.subset_union_left)

lemma Foil.z_tensor [Zoom] (h : Foil k r B) (g : Foil l s C) (n : ℕ) :
    zIvl n (fun i => B i ⊗ᵥ C i) = zIvl n B ⊗ᵥ zIvl n C :=
  ((h.framed.tensor g.framed).zRep _).uniq ((h.framed.zRep _).tensor (g.framed.zRep _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
