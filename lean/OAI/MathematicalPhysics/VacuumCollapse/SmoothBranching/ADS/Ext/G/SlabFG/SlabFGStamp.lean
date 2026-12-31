module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Unfolding by stamps

Tools for the unfolded slabs of `SlabFG`. We locate slabs in time
using the nearest stamp; this works for wide plates `[-200,200]`.
General rule `liftsOn_of_nearest` can be used when gluing
between stamps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped KArith

open ZoomCalc AxK
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open Set Ultra

/-! ## Local choice near an integer -/
section

/-- y is a nearest integer to x, no convention at half-integers. -/
structure Nearest (x y : K) : Prop where
  int : IntK y
  abs : |x - y| ≤ 1/2

private theorem nearest_read {x : K} {v : Hy ℝ} (h : Reads x v) :
    ∃ y, Nearest x y ∧ Reads y (Int.cast (R := ℝ) (round v)) := by
  have m : Moderate (v - round v) :=
    (Moderate.const (1/2)).of_bound (.of_abs_le
      (.of_forall ((abs_sub_round _).trans (le_abs_self _))))
  obtain ⟨r, hr⟩ := m.exists_value
  have hy : Reads (x-r) (Int.cast (R := ℝ) (round v)) :=
    (h.sub hr).congr (.of_forall (sub_sub_cancel ..))
  exact ⟨x-r, ⟨⟨round v, hy⟩,
    (h.sub hy).abs.le (.div .one (.ofNat _) two_ne_zero) (.of_forall (abs_sub_round _))⟩, hy⟩

theorem exists_nearest (x : K) : ∃ y, Nearest x y :=
  (nearest_read (.rep x)).imp (fun _ => And.left)

theorem Nearest.eq {x y z : K} (hy : Nearest x y) (hz : IntK z) (h : |x-z| < 1/2) : y = z := by
  have ⟨h₁,h₂⟩ := abs_le.mp hy.abs
  obtain ⟨h₃,h₄⟩ := abs_lt.mp h
  rcases lt_trichotomy y z with h|h|h
  · karith [h₂,h₃,hy.int.add_one_le hz h]
  · exact h
  · karith [h₁,h₄,hz.add_one_le hy.int h]

/-- A useful lifting criterion for gluing over slabs.
Read a point, use a raw nearest integer to present it. If this can
be done more than one way, note that the values must all agree. -/
theorem liftsOn_of_nearest {A R B S : Type} [Reps A R] [Reps B S]
    {f : A → B} {s : Set A} {p : A → K} (hp : LiftsOn p s)
    (h : LiftsOn (fun x : A × K => f x.1) {x | x.1 ∈ s ∧ Nearest (p x.1) x.2}) :
    LiftsOn f s := by
  obtain ⟨p',hp'⟩ := hp
  obtain ⟨f',hf⟩ := h
  refine ⟨fun x => f' (x,(round (p' x) : ℝ)), ?_⟩
  intro a ha x hx
  obtain ⟨n, hn, rn⟩ := nearest_read (hp' ha hx)
  exact hf (a := (a,n)) ⟨ha,hn⟩ (hx.pair rn)

end

/-! ## Stamps -/
variable {d : Day} {i j k : K}

/-- Width between stamps. -/
@[expose] def stride (d : Day) : K :=
  d.booth.step + 100 * d.booth.period

theorem stamp_eq (d : Day) (j : K) :
    stamp d j = d.booth.start + j * stride d := by
  unfold stamp Ticks.center stride
  karith

theorem lifts_stamp (d : Day) : Lifts (stamp d) :=
  (LiftsOn.add (.const _) (.mul .id (.const _))).congr (fun _ _ => (stamp_eq ..).symm)

section

variable [Bell.WindowTheory] (h : d.Sound)
include h

private theorem wins : d.booth.Windows :=
  Bell.WindowTheory.rules h.good.ticks

theorem period_ge : 6 ≤ d.booth.period :=
  calc 6 = (3 : K) * 2 := by karith
       _ ≤ _ := (wins h).step_beats ▸
         mul_le_mul (wins h).step_mem.1 h.good.ticks.beats_ge (by karith)
           (by karith [(wins h).step_mem.1])

theorem stride_ge : 600 ≤ stride d := by
  unfold stride
  karith [(wins h).step_mem.1, period_ge h]

theorem stride_pos : 0 < stride d := by karith [stride_ge h]

theorem book_eq : book d = stride d * d.booth.beats := by
  unfold book stride
  karith [(wins h).step_beats]

theorem book_ge : 1200 ≤ book d :=
  calc 1200 = (600 : K) * 2 := by karith
       _ ≤ _ := (book_eq h).symm ▸
         mul_le_mul (stride_ge h) h.good.ticks.beats_ge (by karith) (stride_pos h).le

theorem stamp_period (j i : K) :
    stamp d (j + i*d.booth.beats) = stamp d j + i*book d := by
  rw [stamp_eq, stamp_eq, book_eq h]
  karith

theorem stamp_sep (hi : IntK i) (hj : IntK j) (hlt : i < j) :
    stamp d i + 600 ≤ stamp d j := by
  rw [stamp_eq, stamp_eq]
  karith [stride_ge h, hi.add_one_le hj hlt * stride_pos h]

omit [Bell.WindowTheory] h in
theorem low_of_one_le {x : K} (hx : 1 ≤ x) : Low 0 x :=
  ExactPrice.one.low.of_abs_le (abs_one.le.trans (hx.trans (le_abs_self _)))

theorem stride_exact : ExactPrice 0 (stride d) := by
  refine ⟨.add ?_ ?_, low_of_one_le (by karith [stride_ge h])⟩
  · exact (Price.ofNat 4).of_abs_le ((abs_le.mpr
      ⟨by karith [(wins h).step_mem.1],(wins h).step_mem.2⟩).trans (le_abs_self _))
  · have a : Price 0 d.booth.period := h.good.frugal.data.apply 2
    exact add_zero (0 : ℝ) ▸ (Price.ofNat _).mul a

theorem book_exact : ExactPrice 0 (book d) := by
  have a : Price 0 d.booth.beats := h.good.frugal.data.apply 8
  exact ⟨(book_eq h).symm ▸ add_zero (0 : ℝ) ▸ (stride_exact h).price.mul a,
    low_of_one_le (by karith [book_ge h])⟩

theorem stamp_price (hj : Price 0 j) : Price 0 (stamp d j) :=
  (stamp_eq d j).symm ▸
    Price.add (h.good.frugal.data.apply 12) (add_zero (0 : ℝ) ▸ hj.mul (stride_exact h).price)

/-- A slide by the original period. -/
theorem slide_book : Slides d.booth.period (book d) :=
  ⟨_, .add .one (.mul (by simpa using IntK.natCast 100) (wins h).beats_int), rfl⟩

theorem slide_bookPer : Slides d.booth.trueSpace (bookPer d) :=
  .vec4 (slide_book h) .zero .zero .zero

end

/-! ## Windows -/
variable {a b a' b' t t' : K}

theorem window_iff :
    t ∈ window d j a b ↔
      Haze 0 a (t - stamp d j) ∧ Haze 0 (t - stamp d j) b := by
  constructor
  · rintro ⟨δ,h,l,r⟩
    exact ⟨.err h (by karith [l]),.err h r⟩
  · rintro ⟨l,r⟩
    obtain ⟨δ,h,l⟩ := l.exists_err
    obtain ⟨δ',h',r⟩ := r.exists_err
    rcases le_total δ δ' with H|H
    · exact ⟨_, h', by karith [l,H], r⟩
    · exact ⟨_, h, by karith [l], by karith [r,H]⟩

theorem window_mono (ha : a' ≤ a) (hb : b ≤ b') :
    window d j a b ⊆ window d j a' b' :=
  fun _ h =>
    let ⟨l,r⟩ := window_iff.mp h
    window_iff.mpr ⟨.trans (.inl ha) l, r.trans (.inl hb)⟩

theorem window_seg {v : K} (ht : t ∈ window d j a b) (hv : v ∈ window d j a b) :
    uIcc t v ⊆ window d j a b := by
  rw [window_iff] at ht hv
  rintro w hw
  rw [window_iff]
  rcases mem_uIcc.mp hw with h|h
  · exact ⟨ht.1.trans (.inl (by karith [h.1])), .trans (.inl (by karith [h.2])) hv.2⟩
  · exact ⟨hv.1.trans (.inl (by karith [h.1])), .trans (.inl (by karith [h.2])) ht.2⟩

theorem mem_window (h : t - stamp d j ∈ Icc a b) : t ∈ window d j a b :=
  window_iff.mpr ⟨.inl h.1,.inl h.2⟩

theorem disc_window (ht : t ∈ window d j a b) : disc 0 t ⊆ window d j a b := by
  obtain ⟨l,r⟩ := window_iff.mp ht
  intro t' h
  rw [window_iff]
  refine ⟨l.trans (.inr ?_), .trans (.inr ?_) r⟩
  · rw [sub_sub_sub_cancel_right]
    exact High.sub_symm h
  · rwa [sub_sub_sub_cancel_right]

theorem window_bound (ht : t ∈ window d j a b) :
    t - stamp d j ∈ Ioo (a-1) (b+1) := by
  obtain ⟨δ,h,l,r⟩ := ht
  have u : δ < 1 := by simpa only [mon_zero] using (abs_lt.mp h.abs_lt_mon).2
  exact ⟨by karith [l,u], by karith [r,u]⟩

theorem abs_wide_window (ht : t ∈ window d j (-200) 200) :
    |t - stamp d j| < 201 :=
  abs_lt.mpr ⟨by karith [(window_bound ht).1], by karith [(window_bound ht).2]⟩

theorem plate_mono (ha : a' ≤ a) (hb : b ≤ b') : plate d a b ⊆ plate d a' b' := by
  rintro _ ⟨j,h,g⟩
  exact ⟨j,h, window_mono ha hb g⟩

theorem disc_plate (ht : t ∈ plate d a b) : disc 0 t ⊆ plate d a b := by
  obtain ⟨j,h,g⟩ := ht
  exact fun _ h' => ⟨j,h,disc_window g h'⟩

/-! ## Looking up a page -/

/-- A page number, chosen by rounding in the stride coordinate.
We'll only use this near windows (no convention at half points). -/
def page (d : Day) (t : K) : K :=
  (exists_nearest ((t - d.booth.start) / stride d)).choose

theorem nearest_page (d : Day) (t : K) :
    Nearest ((t - d.booth.start) / stride d) (page d t) :=
  (exists_nearest _).choose_spec

theorem page_int (d : Day) (t : K) : IntK (page d t) :=
  (nearest_page d t).int

/-- Where the page is liftable and locally constant. -/
@[expose] def pages (d : Day) : Set K := plate d (-200) 200

theorem plate_pages (ha : -200 ≤ a) (hb : b ≤ 200) :
    plate d a b ⊆ pages d :=
  plate_mono ha hb

section
variable [Bell.WindowTheory] (h : d.Sound)
include h

private theorem near_eq (hk : Nearest ((t - d.booth.start) / stride d) k)
    (hj : IntK j) (ht : t ∈ window d j (-200) 200) : k = j := by
  apply hk.eq hj
  rw [div_sub' (by exact (stride_pos h).ne'), abs_div, abs_of_pos (stride_pos h)]
  apply (div_lt_iff₀ (stride_pos h)).mpr
  have ht' := abs_wide_window ht
  rw [stamp_eq] at ht'
  obtain ⟨l,r⟩ := abs_lt.mp ht'
  exact abs_lt.mpr ⟨by karith [l,stride_ge h], by karith [r,stride_ge h]⟩

theorem page_eq (hj : IntK j) (ht : t ∈ window d j (-200) 200) :
    page d t = j :=
  near_eq h (nearest_page ..) hj ht

theorem page_window (ha : -200 ≤ a) (hb : b ≤ 200) (ht : t ∈ plate d a b) :
    t ∈ window d (page d t) a b := by
  obtain ⟨j,hj,g⟩ := ht
  rwa [page_eq h hj (window_mono ha hb g)]

theorem plate_iff (ha : -200 ≤ a) (hb : b ≤ 200) :
    t ∈ plate d a b ↔ t ∈ window d (page d t) a b :=
  ⟨page_window h ha hb, fun g => ⟨_,page_int ..,g⟩⟩

theorem page_wide (ht : t ∈ pages d) :
    t ∈ window d (page d t) (-200) 200 :=
  page_window h le_rfl le_rfl ht

theorem page_disc (ht : t ∈ pages d) (g : High 0 (t'-t)) :
    page d t' = page d t :=
  page_eq h (page_int ..) (disc_window (page_wide h ht) g)

theorem lifts_page : LiftsOn (page d) (pages d) :=
  liftsOn_of_nearest (.div (.sub .id (.const d.booth.start)) (.const _)
    (fun _ _ => (stride_pos h).ne')) <|
  LiftsOn.id.snd.congr fun _ g => near_eq h g.2 (page_int ..) (page_wide h g.1)

theorem window_period (j i : K) :
    t + i*book d ∈ window d (j + i*d.booth.beats) a b ↔ t ∈ window d j a b := by
  rw [window_iff, window_iff, stamp_period h, add_sub_add_right_eq_sub]

theorem page_period (ht : t ∈ pages d) (hi : IntK i) :
    page d (t + i*book d) = page d t + i*d.booth.beats :=
  page_eq h ((page_int ..).add (hi.mul (wins h).beats_int))
    ((window_period h ..).mpr (page_wide h ht))

private theorem plate_translate {s : K} (ht : t ∈ plate d a b)
    (hs : Slides (book d) s) : t + s ∈ plate d a b := by
  obtain ⟨i,hi,rfl⟩ := hs
  obtain ⟨j,hj,g⟩ := ht
  exact ⟨_, hj.add (hi.mul (wins h).beats_int), (window_period h ..).mpr g⟩

theorem plate_slide {s : K} (hs : Slides (book d) s) :
    t + s ∈ plate d a b ↔ t ∈ plate d a b :=
  ⟨fun g => (add_neg_cancel_right t s) ▸ plate_translate h g hs.neg,
    fun g => plate_translate h g hs⟩

end

/-! ## Time shifts -/

/-- Period in time alone. -/
@[expose] def line (t : K) : KV 4 := vec4 t 0 0 0

theorem shift_eq (t : K) (x : KV 4) : shiftT t x = x + line t := by
  funext i
  fin_cases i
  · rfl
  all_goals exact (add_zero _).symm

theorem slide_line {v : KV 4} {p : K} :
    Slides (line p) v ↔ Slides p (v 0) ∧ v = line (v 0) := by
  constructor
  · intro h
    refine ⟨h 0,funext fun i => ?_⟩
    fin_cases i
    · rfl
    · exact (h 1).eq_zero
    · exact (h 2).eq_zero
    · exact (h 3).eq_zero
  · rintro ⟨h,k⟩
    exact k.symm ▸ Deck.Slides.vec4 h .zero .zero .zero

theorem add_slide {v : KV 4} {p : K} (hv : Slides (line p) v) (x : KV 4) :
    x + v = shiftT (v 0) x := by
  rw [shift_eq]
  exact congrArg _ (slide_line.mp hv).2

variable {x v : KV 4} {e : K}

theorem srad_shift (t : K) (x : KV 4) : srad (shiftT t x) = srad x := by rfl
theorem z_shift (t : K) (x : KV 4) : z (shiftT t x) = z x := by rfl

theorem ice_shift (t : K) {b : Ticks K} :
    shiftT t x ∈ b.Ice e ↔ x ∈ b.Ice e := by rfl

section
variable [Bell.WindowTheory] (h : d.Sound)
include h

theorem tube_shift (ht : Slides (book d) t) :
    shiftT t x ∈ tube d e a b ↔ x ∈ tube d e a b :=
  and_congr (ice_shift t) (plate_slide h ht)

theorem tube_slide (hv : Slides (bookPer d) v) :
    x + v ∈ tube d e a b ↔ x ∈ tube d e a b := by
  rw [add_slide hv]; exact tube_shift h (hv 0)

theorem surface_slide (hv : Slides (bookPer d) v) :
    x + v ∈ surface d e ↔ x ∈ surface d e := by
  rw [add_slide hv]
  exact and_congr (tube_shift h (hv 0)) Iff.rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG
