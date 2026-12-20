module

public import OAI.NumberTheory.BSD.C07.Separator.Gate
import OAI.NumberTheory.BSD.C03.LabelSpec
import Mathlib.MeasureTheory.Measure.Support

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace OAI.NumberTheory.BSD.Masks
namespace Bands

variable {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
  {x : RDiag A pr} {V : PlaceEnv A pr} {G : PhaseGroup}
  {M : Masks x G} {R : Rot V G} {l : Ultrafilter ℝ}
  {H : ClosedSubgroup G} {s : Set G}
variable [GenericAPI] [SlotAPI] [PropagationAPI]
variable (h : M.Bands R l H) (hx : x.Full V)
include h hx

private theorem cross_sector (hs : Sector H s) (p : pr) {B C : Box} {d : ℝ}
    (hc : CrossSpec p d B C) (w : ℝ) :
    (x.cross (V.place p) d B C w).map (M.specPart (V.place p) d B w (Z.g ⁻¹' s)) =
      M.specPart (V.place p) d C w (Z.g ⁻¹' s) := by
  obtain ⟨f,hf⟩ := h.gate hs hx
  have e (D : Box) : M.specPart (V.place p) d D w (Z.g ⁻¹' s) =
      ((f.slot D w).red (V.place p) d).map ⊤ := by
    have hred := (V.place p).sync_map d (f.slot D w)
    rw [hf D w, Label.proj, AC.Place.sync_proj_iff] at hred
    rw [Hom.map_top]
    exact hred.1.range.symm
  have c := h.pre.hasCross p hc
  rw [e, e, ← Hom.comp_map, ← h.pre.natural_cross h.pre f c c w, Hom.comp_map,
    Hom.map_top, Hom.range_eq_top.mpr (h.pre.cross_surjective c w)]

private theorem mem (hr : 0 < x.rho) (p : pr) (e : (V.place p).Eval) : R.h p e ∈ H := by
  by_contra ha
  -- Test one crossing. Only the target box needs positive rank.
  obtain ⟨B,C,d,hd,hc⟩ : ∃ B C d, 0 < d ∧ CrossAt p 1 d B C := by
    let B : Box := ⟨default, 2, by norm_num⟩
    let C : Box := ⟨B.band.shift (logp p), 1, one_pos⟩
    have lt : C.h < B.h := by norm_num [B,C]
    refine ⟨B,C,_,?_,by simp [C],lt,le_rfl⟩
    exact mul_pos (mul_pos (logp_pos _) (lt_min B.band.lower_pos C.band.lower_pos)) (sub_pos.mpr lt)
  let w := (0 : ℝ)
  have hn : (M.label C w).mass ≠ 0 := by
    have hL : 0 < (M.label C w).mass Set.univ := by
      rw [← Label.ofReal_len_ev, Label.ev_univ, ENNReal.ofReal_pos]
      change 0 < (x.slot C w).rank
      rw [h.pre.slot_rank]
      exact mul_pos hr C.m_pos
    exact fun he => hL.ne' (by rw [he]; rfl)
  obtain ⟨z,hz⟩ := Measure.nonempty_support hn
  -- Sector s contains a neighborhood W of the target phase but misses W
  -- after rotating back to the source.
  have ha' : (R.h p e)⁻¹ ∉ H := by simpa using ha
  obtain ⟨W,s,op,hw,hs,hWs,hdis⟩ := Sector.separate ha' z.g
  let F := Z.g ⁻¹' W
  have oF : IsOpen F := op.preimage Z.continuous_g
  have pos : 0 < len (M.part C w F) := by
    have pos := (Measure.mem_support_iff_forall _).mp hz F (oF.mem_nhds hw)
    rw [← Label.ofReal_len_ev, ENNReal.ofReal_pos] at pos
    exact pos
  let F' := (· * R.α p e) ⁻¹' F
  have mf : MeasurableSet F' := oF.measurableSet.preimage (by fun_prop)
  have sub : Z.g ⁻¹' s ⊆ F'ᶜ := by
    intro y hy hy'
    have hh := hdis ((y * R.α p e).g) hy'
    rw [Z.g_mul, Rot.g_α, mul_inv_cancel_right] at hh
    exact hh hy
  -- Target W part lies in target s part; hence is covered by source s part.
  -- But crossing alignment says the latter maps into the W mask.
  let v := V.place p
  have le : M.specPart v d C w F ≤
      (x.cross v d B C w).map (M.specMask v d B w F') := by
    apply le_trans (b := M.specPart v d C w (Z.g ⁻¹' s))
      (v.spec_mono _ _ ((M.label C w).ev_mono (Set.preimage_mono hWs)))
    rw [← h.cross_sector hx hs p hc.spec]
    refine Hom.map_mono _ (v.spec_mono _ _ ?_)
    rw [mask, (M.label B w).no_cell mf]
    exact (M.label B w).ev_mono sub
  have al := h.align p hc w e oF.measurableSet
  rw [zpow_one] at al
  have small := (e.slice.gap_mono_left (v.isLocal_R _ _) le _).trans_eq al
  rw [e.slice.gap_eq, h.split_spec p C w d F oF.measurableSet,
    e.slice.len_bot, sub_zero, v.eval_len_spec, max_eq_left hd.le] at small
  exact (mul_pos hd pos).not_ge small

end Bands

public theorem cosetAPI [GenericAPI] [SlotAPI] [PropagationAPI] [C07.Haar] :
    CosetAPI where
  gate {A _ _ pr x V M R} h hx H hmem {s} hs := by
    let H' : ClosedSubgroup (⊤ : PhaseGroup) :=
      ⟨H.toSubgroup.comap (⊤ : PhaseGroup).toSubgroup.subtype,
        H.isClosed'.preimage continuous_subtype_val⟩
    let l := Ultrafilter.of (Filter.atTop (α := ℝ))
    have hl := Ultrafilter.of_le (Filter.atTop (α := ℝ))
    have hb : M.Bands R l H' := by
      refine ⟨h, hl, C07.Haar.cosetPNT_of_mem V.cofinite R.law l hl H' ?_⟩
      intro p
      rw [Rot.law_mu, Rot.mu, ae_map_iff (p := (· ∈ H'))
        (R.meas p).aemeasurable H'.isClosed'.measurableSet]
      exact Filter.Eventually.of_forall (hmem p)
    have hsector : Sector H' (H.factor ⁻¹' s) := by
      refine ⟨hs.preimage H.measurable_factor, fun g a ha => ?_⟩
      simp only [Set.mem_preimage, H.factor_mul g a ha]
    exact hb.gate hsector hx
  mem_of_cosetPNT h hx hr _ hl _ hpnt := Bands.mem ⟨h, hl, hpnt⟩ hx hr

end OAI.NumberTheory.BSD.Masks
