module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Bin
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.ArrMetric
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic

/-!
# The canonical frequency cutoff

For a period RF projector on generic slot for log-frequency above threshold.
It specializes, and intertwines restriction and radices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace Box

lemma split_through (B : Box) (t : ℝ) :
    B.hi ≤ t ∨ t ≤ B.lo ∨ ∃ L R, B.Bin L R ∧ L.hi = t := by
  rcases le_or_gt B.hi t with h|h
  · exact .inl h
  rcases le_or_gt t B.lo with k|k
  · exact .inr (.inl k)
  exact .inr (.inr
    ⟨B.withBand ⟨B.lo,t,k,(sub_le_sub_right h.le _).trans B.small⟩,
     B.withBand ⟨t,B.hi,h,(sub_le_sub_left k.le _).trans B.small⟩,
     ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩, rfl⟩)

lemma Bin.left_of_hi_le {A B L R : Box} (s : B.Bin L R) (ha : A ≤ B)
    (h : A.hi ≤ L.hi) : A ≤ L :=
  ⟨⟨s.band.lo.le.trans ha.1.1, h⟩, ha.2.trans s.h_left.ge⟩

lemma Bin.right_of_le_lo {A B L R : Box} (s : B.Bin L R) (ha : A ≤ B)
    (h : R.lo ≤ A.lo) : A ≤ R :=
  ⟨⟨h, ha.1.2.trans s.band.hi.ge⟩, ha.2.trans s.h_right.ge⟩

end Box

namespace Sheet.Table

open Ob Arr Coh.Place OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] (F : W.C.RF)

local notation "gR" B:arg A:arg w:arg => W.η.arr (F.res B A w)
local notation "gS" B:arg w:arg => W.η.ob (F.S B w)

/-- Defining property of the frequency cutoff:
observed to the left/right as zero/identity, expected rank, specializes
at good places. -/
structure FreqTail (B : Box) (w t : ℝ) (f : W.G.Arr) : Prop where
  on : f :ₒ gS B w ⟶ gS B w
  left {A : Box} : A ≤ B → A.hi ≤ t →
    gR B A w ⊚ f = (gS B w).zero (gS A w)
  right {A : Box} : A ≤ B → t ≤ A.lo →
    gR B A w ⊚ f = gR B A w
  rank : len f = F.ρ * B.h * max (B.hi - max B.lo t) 0
  spec {P : GoodSet} : F.PeriodRF P → ∀ {p}, p ∈ P → ∀ {d}, 0 ≤ d →
    (W.place p).Specializable d (F.S B w) (F.S B w) f

/-- Projector for log-frequency above t. -/
def freqTail (B : Box) (w t : ℝ) : (gS B w).End :=
  @Classical.epsilon _ ⟨0⟩ (fun f => F.FreqTail B w t f.arr)


namespace PeriodRF

variable {F} {P : GoodSet} (h : F.PeriodRF P)

include h

private theorem heightLeft {B : Box} {w t} (ht : B.hi ≤ t) :
    F.FreqTail B w t ((gS B w).zero (gS B w)) where
  on := by wt
  left _ _ := by rwₒ [comp_zero]; congr 1; wt
  right {A} ha h' := ((ha.1.2.trans (ht.trans h')).not_gt A.lo_lt_hi).elim
  rank := by
    rw [Ob.len_zero, max_eq_right (sub_nonpos.mpr (ht.trans (le_max_right ..))), mul_zero]
  spec _ _ _ _ hd := ((W.place _).specializes_zero hd (h.bundle_S ..) (h.bundle_S ..)).specializable

private theorem heightRight {B : Box} {w t} (ht : t ≤ B.lo) :
    F.FreqTail B w t (gS B w).id where
  on := by wt
  left {A} ha h' := ((h'.trans (ht.trans ha.1.1)).not_gt A.lo_lt_hi).elim
  right _ _ := by rwₒ [comp_id]
  rank := by
    rw [len_id, ← Coh.r, h.rank_S, Box.mass, Band.ell, max_eq_left ht,
      max_eq_left (sub_nonneg.mpr B.lo_lt_hi.le), mul_assoc]
  spec _ _ _ _ hd := ((W.place _).specializes_id hd (h.bundle_S ..)).specializable

private theorem gRcomp {B A D : Box} (ha : A ≤ B) (hd : D ≤ A) (w) :
    gR A D w ⊚ gR B A w = gR B D w := by
  rwₒ [← W.η.arr_compT, h.res_comp ha hd]

private theorem heightSplit {B L R : Box} (s : B.Bin L R) (w) :
    ∃ f, F.FreqTail B w L.hi f := by
  let e := (F.res B L w).pair (F.res B R w)
  let i := (F.S L w).inr (F.S R w) ⊚ F.res B R w
  have he : e :ₒ F.S B w ⟶ F.S L w ⊞ F.S R w := by unfold e; wt
  have hi : i :ₒ F.S B w ⟶ F.S L w ⊞ F.S R w := by unfold i; wt
  have iso : (W.η.arr e).Iso := h.iso_eta_res_pair s w
  let f := (W.η.arr e).inv ⊚ W.η.arr i
  have hf : f :ₒ gS B w ⟶ gS B w := by unfold f; wt
  have square :
      (gR B L w).pair (gR B R w) ⊚ f = (gS L w).inr (gS R w) ⊚ gR B R w := by
    unfold f
    rwₒ [← W.η.arr_pairT, ← comp_assoc, iso.comp_inv, id_comp]
    unfold i
    rwₒ [W.η.arr_compT, W.η.arr_inrT]
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · intro A ha ht
    have l := congrArg (fun k => (gS L w).fst (gS R w) ⊚ k) square
    clear_value f
    rwₒ [← comp_assoc, fst_comp_pair, ← comp_assoc, fst_inr, zero_comp] at l
    rwₒ [← h.gRcomp s.left (s.left_of_hi_le ha ht), comp_assoc, l, comp_zero]
    congr 1 <;> wt
  · intro A ha ht
    have r := congrArg (fun k => (gS L w).snd (gS R w) ⊚ k) square
    clear_value f
    rwₒ [← comp_assoc, snd_comp_pair, ← comp_assoc, snd_inr, id_comp] at r
    rwₒ [← h.gRcomp s.right (s.right_of_le_lo ha (s.band.mid.ge.trans ht)), comp_assoc, r]
  · rwₒ [← (h.iso_res_pair s w).mono.len_comp (f := f), square,
      (mono_inr ..).len_comp, (h.epi_eta_res s.right w).len_eq,
      show (gR B R w).tgt = gS R w by wt, ← Coh.r, h.rank_S, Box.mass,
      max_eq_right (s.band.lo.ge.trans L.lo_lt_hi.le), Band.ell, ← s.band.hi, s.band.mid,
      max_eq_left (sub_nonneg.mpr R.lo_lt_hi.le), s.h_right, mul_assoc]
  · intro _ h' p hp d hd
    have both := (h.bundle_S L w).plus (h.bundle_S R w)
    have se := (W.place p).specializes_arr hd (h.bundle_S B w) both he
    have si := (W.place p).specializes_arr hd (h.bundle_S B w) both hi
    exact ((se.inv (W.extended p) iso (h'.localIso_res_pair hp s w d hd)).comp si
      (W.extended p)).specializable

theorem freqSpec (B w t) : F.FreqTail B w t (F.freqTail B w t).arr := by
  have : ∃ f, F.FreqTail B w t f := by
    rcases B.split_through t with k|k|⟨_,_,s,rfl⟩
    · exact ⟨_, h.heightLeft k⟩
    · exact ⟨_, h.heightRight k⟩
    · exact h.heightSplit s w
  obtain ⟨f,hf⟩ := this
  exact Classical.epsilon_spec (p := fun k : (gS B w).End => F.FreqTail B w t k.arr)
    ⟨⟨f,hf.on⟩,hf⟩

omit h in
theorem cut_ext {C : Sheet} (B : Box) (X : C.Ob) (r : Box → C.Arr)
    (src : ∀ A, (r A).src = X) (self : r B = X.id)
    (split : ∀ {L R}, B.Bin L R → ((r L).pair (r R)).Mono)
    (t : ℝ) {f g : C.Arr} (hf : f.tgt = X) (hg : g.tgt = X)
    (left : ∀ A : Box, A ≤ B → A.h = B.h → A.hi ≤ t → r A ⊚ f = r A ⊚ g)
    (right : ∀ A : Box, A ≤ B → A.h = B.h → t ≤ A.lo → r A ⊚ f = r A ⊚ g) :
    f = g := by
  rcases B.split_through t with h|h|⟨_,_,s,rfl⟩
  · simpa only [self, id_comp hf, id_comp hg] using left B le_rfl rfl h
  · simpa only [self, id_comp hf, id_comp hg] using right B le_rfl rfl h
  · refine (split s).cancel (by wt) (by wt) ?_
    rwₒ [pair_comp, pair_comp, left _ s.left s.h_left le_rfl,
      right _ s.right s.h_right s.band.mid.le]

private theorem cut_ext' (B : Box) (w t : ℝ) {f g : W.G.Arr} (hf : f.tgt = gS B w)
    (hg : g.tgt = gS B w) (left : ∀ A : Box, A ≤ B → A.hi ≤ t →
      gR B A w ⊚ f = gR B A w ⊚ g)
    (right : ∀ A : Box, A ≤ B → t ≤ A.lo → gR B A w ⊚ f = gR B A w ⊚ g) :
    f = g :=
  cut_ext B (gS B w) (fun A => gR B A w) (fun _ => by wt)
    (by rwₒ [h.res_self, W.η.arr_idT]) (fun s => (h.iso_res_pair s w).mono) t
    hf hg (fun A ha _ => left A ha) (fun A ha _ => right A ha)

attribute [local wt] Ob.Hom.src_arr Ob.Hom.tgt_arr

theorem freqTail_res (B A : Box) (w t) :
    (F.freqTail A w t).arr ⊚ gR B A w = gR B A w ⊚ (F.freqTail B w t).arr := by
  by_cases ha : A ≤ B
  · apply h.cut_ext' A w t (by wt) (by wt) <;> intro D hd ht
    · rwₒ [← comp_assoc, (h.freqSpec ..).left hd ht, zero_comp, ← comp_assoc,
        h.gRcomp ha hd, (h.freqSpec ..).left (hd.trans ha) ht]
      congr 1; wt
    · rwₒ [← comp_assoc, (h.freqSpec ..).right hd ht, ← comp_assoc,
        h.gRcomp ha hd, (h.freqSpec ..).right (hd.trans ha) ht]
  · rwₒ [h.res_zero ha, W.η.arr_zeroT, comp_zero, zero_comp]
    simp only [Hom.src_arr, Hom.tgt_arr]

theorem freqTail_rad (B : Box) (p u v t) :
    (F.freqTail B v t).arr ⊚ W.η.arr ((F.slot B).rad p u v) =
      W.η.arr ((F.slot B).rad p u v) ⊚ (F.freqTail B u t).arr := by
  have sq (A) :
      gR B A v ⊚ W.η.arr ((F.slot B).rad p u v) =
        W.η.arr ((F.slot A).rad p u v) ⊚ gR B A u := by
    rwₒ [← W.η.arr_compT, ← W.η.arr_compT, (h.res_hom B A).rad]
  apply h.cut_ext' B v t (by wt) (by wt) <;> intro A ha ht
  · rwₒ [← comp_assoc, (h.freqSpec ..).left ha ht, zero_comp,
      ← comp_assoc, sq, comp_assoc, (h.freqSpec ..).left ha ht, comp_zero]
    congr 1 <;> wt
  · rwₒ [← comp_assoc, (h.freqSpec ..).right ha ht,
      ← comp_assoc, sq, comp_assoc, (h.freqSpec ..).right ha ht]

theorem freqTail_mul (B : Box) (w s t) :
    F.freqTail B w s * F.freqTail B w t = F.freqTail B w (max s t) := by
  refine Ob.Hom.ext (show (F.freqTail B w s).arr ⊚ (F.freqTail B w t).arr = _ from ?_)
  apply h.cut_ext' B w (max s t) (by wt) (by wt) <;> intro A ha ht
  · rw [(h.freqSpec ..).left ha ht]
    rcases le_max_iff.mp ht with hs|ht'
    · rwₒ [← comp_assoc, (h.freqSpec ..).left ha hs, zero_comp, Hom.src_arr]
    rwₒ [← comp_assoc, ← h.freqTail_res, comp_assoc, (h.freqSpec ..).left ha ht',
      comp_zero, Hom.tgt_arr]
  · rwₒ [(h.freqSpec ..).right ha ht, ← comp_assoc, (h.freqSpec ..).right ha
      ((le_max_left ..).trans ht), (h.freqSpec ..).right ha ((le_max_right ..).trans ht)]

end PeriodRF
end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
