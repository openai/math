module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Natural
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic

/-!
# Slot reserves

A stable slot cut defined by passing all substrings of the given cost
in the early language. Strict across slots; equivalently the biggest stable
cut mapping into early at that width.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
set_option linter.unusedSectionVars false
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] (D : Drum W)

def trial (F : ℝ → Thread W) (t : ℝ) : Thread W :=
  fun B w => (D.ev B w).comap (D.tape.lang (D.early F) t w)

def reserve (F : ℝ → Thread W) (t : ℝ) : Thread W :=
  fun B => D.tie B (t+B.mass) (D.trial F t B (t+B.mass))

def eta (F : ℝ → Thread W) := D.tape.rate (D.early F)

variable [BackAPI] [BackLocal] [DrumAPI] [Reception] [FiniteSurvival] [Reel.Entropy]
variable {D} (h : D.Good) {F G : ℝ → Thread W}
variable {A B : Box} {t u w : ℝ}

namespace Bright
variable (f : D.Bright F)
include h f

theorem free_lang (t w) : W.Free (D.T w) (D.tape.lang (D.early F) t w) := by
  have n := h.neutral w
  refine pred_meets n.closed_free n.free_full fun a _ hz => hz.inf ?_
  rw [← h.Harr_read]
  exact (f.free h t).comap n (by wt)

@[wt] theorem regular_trial (t B w) :
    W.Regular (D.S B w) (D.trial F t B w) :=
  (f.free_lang h _ _).toRegular.comap (h.bundle_S ..) (h.bev_on ..)

theorem len_trial (ht : 0 ≤ t) (hw : t+B.mass ≤ w) :
    len (D.trial F t B w) = D.ρ * B.mass * D.eta F t := by
  have le := (le_add_of_nonneg_left ht).trans hw
  rw [trial, Arr.len_comap, (h.mono_ev le).ker, Cut.len_bot, add_zero]
  exact (f.sharp h B).lang_inf ht hw

@[wt] theorem pinned (t B) : D.Pinned B (D.reserve F t B) :=
  h.pinned_tie (f.regular_trial h ..)

theorem reserve_small (t B) :
    D.reserve F t B (t+B.mass) = D.trial F t B (t+B.mass) :=
  h.tie_eq (f.regular_trial h ..).le

theorem len_reserve (ht : 0 ≤ t) (B w) :
    len (D.reserve F t B w) = D.ρ * B.mass * D.eta F t := by
  rw [(f.pinned h t B).len_eq h _ (t+B.mass), f.reserve_small h]
  exact f.len_trial h ht le_rfl

theorem reserve_large (ht : 0 ≤ t) (hw : t+B.mass ≤ w) :
    D.reserve F t B w = D.trial F t B w := by
  symm
  apply eq_of_len
  · rw [← (f.pinned h t B).comap_q h hw, f.reserve_small h]
    rwₒ [trial, trial, ← Arr.comap_comp, ← h.pre_ev, Arr.comap_comp]
    apply Arr.comap_mono
    rwₒ [← Arr.map_le_iff_le_comap]
    exact (h.tape.lang_book ..).pre_le (add_nonneg ht B.mass_nonneg) hw
  · rw [f.len_trial h ht hw, f.len_reserve h ht]

theorem reserve_stable (ht : 0 ≤ t) (B) :
    D.Stable B (D.reserve F t B) := by
  apply h.stable_of_tail (f.pinned h _ _) (t+B.mass)
  intro u w hu l
  have := (f.pinned h t B).regular w
  apply eq_of_len
  · rwₒ [Arr.map_le_iff_le_comap]
    rw [f.reserve_large h ht hu, f.reserve_large h ht (hu.trans l)]
    rwₒ [trial, trial, ← Arr.comap_comp, ← h.suf_ev, Arr.comap_comp]
    apply Arr.comap_mono
    rwₒ [← Arr.map_le_iff_le_comap]
    exact (h.tape.lang_book ..).suf_le ((add_nonneg ht B.mass_nonneg).trans hu) l
  · rwₒ [(h.iso_del h.p_mem B l).mono.len_map,
      f.len_reserve h ht, f.len_reserve h ht]

theorem reserve_tight (ht : 0 ≤ t) : D.Tight (D.reserve F t) := by
  intro A B hab w
  have := (f.pinned h t A).regular w
  obtain ⟨v,hv⟩ := show ∃ v, max (max (t+A.mass) (t+B.mass)) w ≤ v from ⟨_,le_rfl⟩
  obtain ⟨⟨ha,hb⟩,l⟩ := (by simpa only [max_le_iff] using hv :
    ((t+A.mass ≤ v) ∧ (t+B.mass ≤ v)) ∧ w ≤ v)
  rwₒ [← (h.iso_del h.q_mem A l).epi.comap_inj, ← Arr.comap_comp, ← h.del_up,
    Arr.comap_comp, (f.pinned h _ _).comap_q h l, (f.pinned h _ _).comap_q h l,
    f.reserve_large h ht hb, f.reserve_large h ht ha,
    trial, trial, ← Arr.comap_comp, h.ev_up hab]

theorem reserve_stitched (ht : 0 ≤ t) :
    D.Stitched (D.reserve F t) (D.eta F t) where
  stable := f.reserve_stable h ht
  up {A B} l w := by
    have := (f.pinned h t A).regular w
    rwₒ [Arr.map_le_iff_le_comap, f.reserve_tight h ht l]
  len B w := by rw [h.rank_S, f.len_reserve h ht]

theorem ev_reserve (t B) :
    (D.ev B t).map (D.reserve F t B t) ≤ D.early F t := by
  have l : t ≤ t+B.mass := le_add_of_nonneg_right B.mass_nonneg
  rwₒ [← (f.pinned h t B).q l, f.reserve_small h, trial,
    ← Arr.map_comp, ← h.pre_ev, Arr.map_comp, Arr.map_comap]
  exact (Arr.map_mono _ inf_le_right).trans (h.tape.lang_pre _ l)

theorem le_reserve {X} (x : D.Stable B X)
    (l : (D.ev B t).map (X t) ≤ D.early F t) :
    X ≤ D.reserve F t B := by
  refine x.le_of_le (w := t+B.mass) h (f.pinned h _ _) ?_
  rwₒ [f.reserve_small h, trial, ← Arr.map_le_iff_le_comap]
  refine h.tape.le_lang (by wt) ?_
  intro a ha hat
  rwₒ [← Arr.map_comp, h.read_ev, Arr.map_comp, x.slice h ha hat]
  exact l

theorem reserve_anti (hu : 0 ≤ u) (l : u ≤ t) :
    D.reserve F t ≤ D.reserve F u := by
  intro B
  apply f.le_reserve h (f.reserve_stable h (hu.trans l) B)
  rwₒ [← (f.pinned h t B).q l, ← Arr.map_comp, ← h.pre_ev, Arr.map_comp]
  exact (Arr.map_mono _ (f.ev_reserve h _ _)).trans ((f.tree h).pre_le hu l)

theorem reserve_shift (g : D.Bright G) {c} (hc : 0 ≤ c) (l : F ≤ bump G c)
    (hu : 0 ≤ u) (ht : u+c ≤ t) :
    D.reserve F t ≤ D.reserve G u := by
  refine (f.reserve_anti h (add_nonneg hu hc) ht).trans ?_
  intro B
  have st := f.reserve_stable h (add_nonneg hu hc) B
  apply g.le_reserve h st
  rwₒ [← st.p (le_add_of_nonneg_right hc), ← Arr.map_comp,
    ← h.suf_ev, Arr.map_comp, Arr.map_le_iff_le_comap, ← g.early_bump h hc hu]
  exact (f.ev_reserve h _ _).trans (f.early_mono h (g.bumped hc) l _)

theorem reserve_full (ht : 0 ≤ t) (low : F t = D.full) :
    D.reserve F t = D.full := by
  funext B
  apply le_antisymm (f.pinned h _ _).le_full
  apply f.le_reserve h (h.stable_full _)
  rw [f.early_full h ht low]; wt

theorem reserve_catch (ht : 0 ≤ t) (hw : t+B.mass ≤ w) :
    (D.ev B w).comap (D.early F w) ≤ D.reserve F t B w := by
  have hw' := (add_nonneg ht B.mass_nonneg).trans hw
  rw [f.reserve_large h ht hw, trial]
  exact Arr.comap_mono _ ((f.tree h).le_lang h.tape ht hw')

end Bright

namespace Good

include h

variable {M N : W.C.Ob}

theorem stable_nat (n : W.Register N)
    {k} (hk : k :ₒ M.back ⟶ N.back) {X} (x : (D.extend M).Stable B X) :
    (D.extend N).Stable B (fun w => ((W.H (D.S B w)).id * W.Harr k).map (X w)) where
  regular w := by
    rw [← W.Harr_id, ← W.Harr_mul]
    exact (x.regular _).map ((h.extend n).bundle_S ..) (by wt)
  p l := by
    rwₒ [← Arr.map_comp, del_extend,
      ← turn (h.del_on ..) (W.Harr_on hk), Arr.map_comp, ← del_extend]
    rw [show (D.extend N).p = (D.extend M).p from rfl, x.p l]
  q l := by
    rwₒ [← Arr.map_comp, del_extend,
      ← turn (h.del_on ..) (W.Harr_on hk), Arr.map_comp, ← del_extend]
    rw [show (D.extend N).q = (D.extend M).q from rfl, x.q l]

theorem reserve_nat (m : W.Register M) (n : W.Register N)
    {k} (hk : k :ₒ M.back ⟶ N.back)
    (f : (D.extend M).Bright F) (g : (D.extend N).Bright G)
    (l : D.Sends F G k) (ht : 0 ≤ t) (B w) :
    ((W.H (D.S B w)).id * W.Harr k).map ((D.extend M).reserve F t B w) ≤
      (D.extend N).reserve G t B w := by
  have hm := h.extend m
  refine g.le_reserve (h.extend n) (h.stable_nat n hk (f.reserve_stable hm ht B)) ?_ w
  rwₒ [← Arr.map_comp, ev_extend,
    ← turn (h.ev_on ..) (W.Harr_on hk), Arr.map_comp, ← ev_extend]
  exact (Arr.map_mono _ (f.ev_reserve hm _ _)).trans (h.early_nat m n hk f g l _)

theorem read_extend (M w a t) :
    (D.extend M).tape.read w a t = D.tape.read w a t * (W.H M).id := by
  rwₒ [Reel.read, pre_extend, suf_extend, ← Arr.comp_mul_id]; rfl

theorem lang_cyl (m : W.Register M) (f : D.Bright F) (ht : 0 ≤ t) (w) :
    (D.extend M).tape.lang ((D.extend M).early (cyl F M)) t w =
      D.tape.lang (D.early F) t w * (W.H M).full := by
  have := f.free h t
  rwₒ [Reel.lang, Reel.lang,
    Cut.meets_mul_cut (X := W.H (D.T w)) (Y := W.H M),
    h.early_cyl f m ht]
  congr 1
  · rw [Reel.full, Reel.full, tape_obj, tape_obj, T_extend, W.H_mul, Ob.full_mul]
  · funext a
    rwₒ [h.read_extend, Arr.comap_mul_id]

theorem reserve_cyl (m : W.Register M) (f : D.Bright F) (ht : 0 ≤ t) :
    (D.extend M).reserve (cyl F M) t =
      rect (D.reserve F t) (W.H M).full := by
  funext B
  have g := f.cylinder h m
  have st := ((f.reserve_stitched h ht).cylinder h m).stable B
  apply (g.pinned (h.extend m) _ _).eq_of_eq (h.extend m) st.toPinned (w := t+B.mass)
  rwₒ [rect_apply, g.reserve_small (h.extend m), f.reserve_small h, trial, trial,
    h.lang_cyl m f ht, ev_extend, Arr.comap_mul_id]

end Good
end OAI.NumberTheory.BSD.RADCOM.C14.Drum
