module
public import OAI.NumberTheory.BSD.RADCOM.C14.Reel.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets

/-! # Tape languages -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Reel
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} (R : Reel C)

structure Calibrated [C.Length] : Prop extends R.Good where
  pos : 0 < R.ρ
  len_full {w} : 0 ≤ w → len (R.full w) = R.ρ * w

attribute [wt_fwd] Calibrated.toGood

/-- A substring-closed language. -/
structure Book (H : ℝ → C.Cut) : Prop where
  bound {w} : 0 ≤ w → H w ≤ R.full w
  pre_le {u w} : 0 ≤ u → u ≤ w → (R.pre w u).map (H w) ≤ H u
  suf_le {u w} : 0 ≤ u → u ≤ w → (R.suf w u).map (H w) ≤ H u

/-- Also projects onto on prefixes. -/
structure Tree (H : ℝ → C.Cut) : Prop extends R.Book H where
  pre_eq {u w} : 0 ≤ u → u ≤ w → (R.pre w u).map (H w) = H u

/-- Supported through width N. -/
def Stops (H : ℝ → C.Cut) (N : ℝ) : Prop :=
  ∀ ⦃d w⦄, 0 ≤ d → d ≤ w → N ≤ w-d → (R.suf w d).map (H w) = ⊥

/-- Words with every width t substring in H. -/
def lang (H : ℝ → C.Cut) (t w : ℝ) : C.Cut :=
  meets (R.full w) (fun a : {a | 0 ≤ a ∧ a+t ≤ w} => (R.read w a t).comap (H t))

attribute [wt_fwd] Tree.toBook Book.bound

variable {R} {H J : ℝ → C.Cut} {a d t u v w N : ℝ}

theorem tree_of (h : ∀ {w}, 0 ≤ w → H w ≤ R.full w)
    (hp : ∀ {u w}, 0 ≤ u → u ≤ w → (R.pre w u).map (H w) = H u)
    (hs : ∀ {u w}, 0 ≤ u → u ≤ w → (R.suf w u).map (H w) ≤ H u) :
    R.Tree H where
  bound := h
  pre_le hu huw := (hp hu huw).le
  suf_le := hs
  pre_eq := hp

theorem Book.read_le (h : R.Book H) (ha : 0 ≤ a) (hu : 0 ≤ u) (haw : a+u ≤ w) :
    (R.read w a u).map (H w) ≤ H u := by
  rw [read, Arr.map_comp]
  exact (Arr.map_mono _ (h.pre_le (add_nonneg ha hu) haw)).trans
    (h.suf_le hu (le_add_of_nonneg_left ha))

theorem Book.rev (h : R.Book H) : R.rev.Book H :=
  ⟨h.bound, h.suf_le, h.pre_le⟩

theorem Book.sup (h : R.Book H) (h' : R.Book J) : R.Book (H ⊔ J) where
  bound hw := sup_le (h.bound hw) (h'.bound hw)
  pre_le hu huw := by
    rw [Pi.sup_apply, Arr.map_sup]
    exact sup_le_sup (h.pre_le hu huw) (h'.pre_le hu huw)
  suf_le hu huw := by
    rw [Pi.sup_apply, Arr.map_sup]
    exact sup_le_sup (h.suf_le hu huw) (h'.suf_le hu huw)

theorem Tree.sup (h : R.Tree H) (h' : R.Tree J) : R.Tree (H ⊔ J) where
  toBook := h.toBook.sup h'.toBook
  pre_eq hu huw := by
    rw [Pi.sup_apply, Arr.map_sup, h.pre_eq hu huw, h'.pre_eq hu huw]; rfl

theorem Stops.mono (h : R.Stops H N) (hle : N ≤ u) : R.Stops H u :=
  fun _ _ hd hdw h' => h hd hdw (hle.trans h')

theorem Stops.sup (h : R.Stops H N) (h' : R.Stops J N) : R.Stops (H ⊔ J) N := by
  intro d w hd hdw hw
  rw [Pi.sup_apply, Arr.map_sup, h hd hdw hw, h' hd hdw hw, sup_idem]

theorem Good.last_suf_le (h : R.Good) (hd : 0 ≤ d) (hdw : d ≤ w) (U : C.Cut) :
    R.last d w U ≤ (R.suf w d).map U := by
  have hle : (R.put d w).map (R.last d w U) ≤ U := by
    rw [h.put_map_last hd hdw]; exact inf_le_left
  have := (R.suf w d).map_mono hle
  rw [← Arr.map_comp, h.suf_put hd hdw, Ob.map_id, inf_eq_left.mpr (by wt)] at this
  exact this

theorem Book.last_le (h : R.Book H) (hh : R.Good) (hd : 0 ≤ d) (hdw : d ≤ w) :
    R.last d w (H w) ≤ H d :=
  (hh.last_suf_le hd hdw _).trans (h.suf_le hd hdw)

theorem Book.last_anti (h : R.Book H) (hh : R.Good)
    (hd : 0 ≤ d) (hdu : d ≤ u) (huw : u ≤ w) :
    R.last d w (H w) ≤ R.last d u (H u) :=
  hh.last_shorter hd hdu huw (h.suf_le (hd.trans hdu) huw)

theorem Stops.last (h : R.Stops H N) (hh : R.Good)
    (hd : 0 ≤ d) (hdw : d ≤ w) (hw : N ≤ w-d) : R.last d w (H w) = ⊥ :=
  bot_unique ((hh.last_suf_le hd hdw _).trans_eq (h hd hdw hw))

variable [C.Length]

theorem Good.len_split (h : R.Good) (hu : 0 ≤ u) (huw : u ≤ w)
    {U : C.Cut} (hU : U ≤ R.full w) :
    len ((R.pre w u).map U) + len (R.last (w-u) w U) = len U := by
  have hd := sub_nonneg.mpr huw
  have hdw := sub_le_self w hu
  rwₒ [← (h.put_mono hd hdw).len_map (U := R.last ..), h.put_map_last hd hdw,
    sub_sub_cancel]
  exact Arr.len_map_add _ (by wt)

theorem Book.len_step (h : R.Book H) (hh : R.Good)
    (hd : 0 ≤ d) (hdw : d ≤ w) :
    len (H w) ≤ len (H (w-d)) + len (R.last d w (H w)) := by
  have e := hh.len_split (sub_nonneg.mpr hdw) (sub_le_self w hd) (h.bound (hd.trans hdw))
  rw [sub_sub_cancel] at e
  exact e.symm.le.trans (add_le_add (len_mono (h.pre_le (by linarith) (by linarith))) le_rfl)

theorem Book.len_subadd (h : R.Book H) (hh : R.Good) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    len (H (u+v)) ≤ len (H u) + len (H v) := by
  have hw := le_add_of_nonneg_left (a := v) hu
  have hstep := h.len_step hh hv hw
  rw [add_sub_cancel_right] at hstep
  exact hstep.trans (add_le_add le_rfl (len_mono (h.last_le hh hv hw)))

theorem Tree.len_mono (h : R.Tree H) (hu : 0 ≤ u) (huw : u ≤ w) :
    len (H u) ≤ len (H w) := by
  rw [← h.pre_eq hu huw]
  exact Arr.len_map_le _ _

theorem Tree.len_last (h : R.Tree H) (hh : R.Good) (hd : 0 ≤ d) (hdw : d ≤ w) :
    len (R.last d w (H w)) = len (H w) - len (H (w-d)) := by
  have hu := sub_nonneg.mpr hdw
  have huw := sub_le_self w hd
  have e := hh.len_split hu huw (h.bound (hd.trans hdw))
  rw [h.pre_eq hu huw, sub_sub_cancel] at e
  linarith

theorem Stops.len_eq (h : R.Stops H N) (ht : R.Tree H) (hh : R.Good)
    (hN : 0 ≤ N) (hw : N ≤ w) : len (H w) = len (H N) := by
  have hd := sub_nonneg.mpr hw
  have hdw := sub_le_self w hN
  have e := ht.len_last hh hd hdw
  rw [h.last hh hd hdw (by linarith), Cut.len_bot, sub_sub_cancel] at e
  linarith

theorem Calibrated.rev (h : R.Calibrated) : R.rev.Calibrated where
  toGood := h.toGood.rev
  pos := h.pos
  len_full := h.len_full

theorem Book.len_le (h : R.Book H) (hh : R.Calibrated) (hw : 0 ≤ w) :
    len (H w) ≤ R.ρ * w :=
  (len_mono (h.bound hw)).trans_eq (hh.len_full hw)

theorem Calibrated.zero [C.Ranked] (h : R.Calibrated) : R.full 0 = ⊥ := by
  rw [← Cut.len_eq_zero, h.len_full le_rfl, mul_zero]

theorem Book.zero [C.Ranked] (h : R.Book H) (hh : R.Calibrated) : H 0 = ⊥ :=
  bot_unique ((h.bound le_rfl).trans_eq hh.zero)

variable [C.Complete] {U : C.Cut}

theorem le_lang_iff : U ≤ R.lang H t w ↔ U ≤ R.full w ∧
    ∀ a, 0 ≤ a → a+t ≤ w → U ≤ (R.read w a t).comap (H t) := by
  simp only [lang, le_meets_iff, Subtype.forall, Set.mem_ofPred, and_imp]

@[wt] theorem lang_bound (R : Reel C) (H : ℝ → C.Cut) (t w) :
    R.lang H t w ≤ R.full w := (le_lang_iff.mp le_rfl).1

theorem lang_mono (R : Reel C) (w) (hle : H t ≤ J t) : R.lang H t w ≤ R.lang J t w :=
  meets_mono le_rfl fun _ => Arr.comap_mono _ hle

namespace Good
variable (h : R.Good)
include h

theorem le_lang (hle : U ≤ R.full w)
    (hp : ∀ a, 0 ≤ a → a+t ≤ w → (R.read w a t).map U ≤ H t) :
    U ≤ R.lang H t w :=
  le_lang_iff.mpr ⟨hle, fun a ha haw => (Arr.map_le_iff_le_comap (by wt)).mp (hp a ha haw)⟩

theorem lang_read (H) (ha : 0 ≤ a) (haw : a+t ≤ w) :
    (R.read w a t).map (R.lang H t w) ≤ H t :=
  (Arr.map_le_iff_le_comap (by wt)).mpr ((le_lang_iff.mp le_rfl).2 a ha haw)

theorem lang_pre (H) (htw : t ≤ w) :
    (R.pre w t).map (R.lang H t w) ≤ H t := by
  rw [← h.read_zero]
  exact h.lang_read H le_rfl (by simpa)

theorem lang_suf (H) (htw : t ≤ w) :
    (R.suf w t).map (R.lang H t w) ≤ H t := by
  rw [← h.read_end]
  exact h.lang_read H (sub_nonneg.mpr htw) (sub_add_cancel ..).le

theorem lang_self_le (H) (t) : R.lang H t t ≤ H t := by
  have hh := h.lang_pre H (le_refl t)
  rwa [h.pre_self, Ob.map_id, inf_eq_left.mpr (by wt)] at hh

theorem lang_of_full (w) (he : H t = R.full t) : R.lang H t w = R.full w :=
  (R.lang_bound ..).antisymm (h.le_lang le_rfl (by intros; rw [he]; wt))

theorem lang_read_le (H) (t) (ha : 0 ≤ a) (haw : a+u ≤ w) :
    (R.read w a u).map (R.lang H t w) ≤ R.lang H t u := by
  refine h.le_lang (by wt) (fun b hb hbu => ?_)
  rw [← Arr.map_comp, h.read_read ha haw hb hbu]
  exact h.lang_read H (add_nonneg ha hb) (by linarith)

theorem lang_book (H) (t) : R.Book (R.lang H t) where
  bound _ := R.lang_bound ..
  pre_le _ huw := by rw [← h.read_zero]; exact h.lang_read_le H t le_rfl (by simpa)
  suf_le _ huw := by
    rw [← h.read_end]
    exact h.lang_read_le H t (sub_nonneg.mpr huw) (sub_add_cancel ..).le

end Good

namespace Book
variable (h : R.Book H) (hh : R.Good)
include h hh

theorem le_lang (ht : 0 ≤ t) (hw : 0 ≤ w) : H w ≤ R.lang H t w :=
  hh.le_lang (h.bound hw) fun _ ha haw => h.read_le ha ht haw

theorem lang_self (ht : 0 ≤ t) : R.lang H t t = H t :=
  (hh.lang_self_le ..).antisymm (h.le_lang hh ht ht)

theorem lang_anti (hu : 0 ≤ u) (hut : u ≤ t) (htw : t ≤ w) :
    R.lang H t w ≤ R.lang H u w := by
  refine hh.le_lang (by wt) fun a ha haw => ?_
  rcases le_total (a+t) w with h'|h'
  · rw [← hh.pre_read ha h' hut, Arr.map_comp]
    exact (Arr.map_mono _ (hh.lang_read H ha h')).trans (h.pre_le hu hut)
  · have hb := sub_nonneg.mpr htw
    have hbw := (sub_add_cancel w t).le
    have hc : 0 ≤ a-(w-t) := by linarith
    have hct : a-(w-t)+u ≤ t := by linarith
    have e := hh.read_read hb hbw hc hct
    rw [add_sub_cancel] at e
    rw [← e, Arr.map_comp]
    exact (Arr.map_mono _ (hh.lang_read H hb hbw)).trans (h.read_le hc hu hct)

end Book

theorem Tree.lang_pre_eq (h : R.Tree H) (hh : R.Good) (ht : 0 ≤ t) (htw : t ≤ w) :
    (R.pre w t).map (R.lang H t w) = H t :=
  (hh.lang_pre H htw).antisymm ((h.pre_eq ht htw).symm.trans_le
    (Arr.map_mono _ (h.toBook.le_lang hh ht (ht.trans htw))))

end OAI.NumberTheory.BSD.RADCOM.C14.Reel
