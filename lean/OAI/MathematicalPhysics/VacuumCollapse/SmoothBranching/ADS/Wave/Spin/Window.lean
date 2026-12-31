module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinPlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifGrid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeHull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Creating vacant windows for spin averaging

Reflecting proof, nonlinear slowness. To slide sites by reindexing,
we need room at the ends with zero packets. We create such windows
by amplitude interpolation.

* Fix some sectors of interest (the theater).
* We want accuracy roughly through price M. Take windows where
  the taper has price M. Toward the middle it is larger; toward
  the wings it is smaller.
* For k = 1, ..., N, allocate nonoverlapping windows. They are all
  so close together as to have taper at the same price.
  Modify amplitudes by an affine factor
  `1 - a * sum_k bump_k / k`.
* At a=k we have a vacancy. Kill sites in smaller windows,
  preserving a vacancy margin. The core can now slide by a shift,
  keeping the wings fixed. We use a permutation which may do
  something else on sites we are killing (their amplitudes remain zero).
* Later we interpolate back to a=0.

Here we just build the geometry. Result: `vacancies`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Spin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Angle Script Motif

variable [Request] [Design] [Block] [Loom] [Script]

structure Theater (E : Site → Prop) : Prop where
  patch : Patch Set.univ E
  ne {i} : E i → i ≠ 0
  jump {i j : Site} : E i → lo i ≤ j → (j : K) ≤ hi i → E j

/-- Action on live sites:
translate on the core, identity on the wings. -/
structure Shift (E core live : Site → Prop) (mask : Site → K)
    (n : K) (e : Site ≃ Site) : Prop where
  lifts : Lifts e
  symm : Lifts e.symm
  keep (i) : core (e i) ↔ core i
  sector (i) : E (e i) ↔ E i
  vacant {i} : ¬ live i → mask (e i) = 0
  fixed {i} : ¬ core i → e i = i
  add {i} : core i → live i → (e i : K) = (i : K) + n
  distortion {i j} : live i → live j → (e i).steps (e j) ≤ 2 * i.steps j

abbrev faster : ℝ := 0.40 * Jj

structure Vacancy (E : Site → Prop) (M : ℝ) where
  core : Site → Prop
  live : Site → Prop
  mask : Site → K
  patch : Patch Set.univ core
  patch_live : Patch Set.univ live
  lifts : Lifts mask
  price : Price 0 mask
  sub {i} : core i → E i
  outside {i} : ¬ E i → live i
  low {i} : core i → Low M (t i)
  deep {i} : E i → ¬Price M (t i) → core i ∧ live i
  plays {i} : core i → PlaysAt slowRate i mask
  shift {n} : IntK n → High (-faster) n → ∃ e, Shift E core live mask n e

variable {E : Site → Prop} {M : ℝ}

theorem theater_all [ScriptOK] : Theater (fun i => i ≠ 0) where
  ne := id
  patch :=
    ((Patch.eq Site.lifts_val (.const ((0 : Site) : K)) (fun i _ => i.int) (fun _ _ => .zero)).congr
      (fun _ _ => Site.coe_injective.eq_iff)).not
  jump {i j} hi l _ e := ((ScriptOK.sector i hi).1.trans_le l).ne (by rw [e]; rfl)

theorem theater_one [ScriptOK] {k : Site} (hk : k ≠ 0) :
    Theater (fun i => lo k ≤ i ∧ (i : K) ≤ hi k) where
  patch :=
    (Patch.const_le _ Site.lifts_val (fun i _ => i.int)).and
    (Patch.le_const Site.lifts_val (fun i _ => i.int) _)
  ne h := theater_all.jump hk h.1 h.2
  jump {i j} h := by
    obtain ⟨a, b, _⟩ := ScriptOK.sector_fixed k i hk h.1 h.2
    rw [a, b]
    exact And.intro

namespace Window

/-! ## Placing the windows -/

omit [Script] in
open Ultra in
/-- Round on the site array (not necessarily the exact floor at a tie). -/
theorem posts {f : Site → K} (hf : Lifts f) :
    ∃ g, Lifts g ∧ ∀ i, IntK (g i) ∧ g i ≤ f i ∧ f i ≤ g i + 1 := by
  obtain ⟨F, hF⟩ := hf
  suffices h : ∀ i : Site, ∃ b, (IntK b ∧ b ≤ f i ∧ f i ≤ b + 1) ∧
      ∀ ⦃y : Hy ℝ⦄, Reads i y → Reads b ↑⌊F (round y)⌋ by
    choose g h using h
    exact ⟨g, ⟨fun y => ↑⌊F (round y)⌋, fun i _ => (h i).2⟩, fun i => (h i).1⟩
  intro i
  obtain ⟨z, hz⟩ := exists_reads i
  let x : Hy ℝ := F (round z)
  have hx : Reads (f i) x := hF trivial (round_reads i.int hz)
  have : Moderate (x - ↑⌊x⌋) :=
    (Moderate.const 1).of_bound (.of_le
      (.of_forall (sub_nonneg.mpr (Int.floor_le _)))
      (.of_forall (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)))
  obtain ⟨b, hb⟩ := (show Moderate ↑⌊x⌋ by simpa only [sub_sub_cancel] using hx.moderate.sub this).exists_value
  exact ⟨b, ⟨⟨_, hb⟩, hb.le hx (.of_forall (Int.floor_le _)),
    hx.le (hb.add .one) (.of_forall (Int.lt_floor_add_one _).le)⟩, fun y hy =>
    hb.congr (((Site.eq_ev hz hy).mp rfl).mono fun h => by dsimp only [x]; rw [h])⟩

omit [Script] [Loom] in
section

def width : K := (mon (-0.5 * Jj)).floor

theorem width_exact : ExactPrice (-0.5 * Jj) width :=
  floor_exact (by zprice []) (by price [])

theorem width_int : IntK width := .floor _

theorem width_pos : 0 < width :=
  ((IntK.zero.le_floor_iff.mpr (mon_pos _).le).lt_of_ne width_exact.ne_zero.symm)

theorem one_le_width : 1 ≤ width := by
  simpa using IntK.zero.add_one_le width_int width_pos

theorem short {n : K} (h : High (-faster) n) : |n| ≤ width := by
  zprice +sign [width_exact, width_pos, h]

end

structure Cut (M : ℝ) (b : Site → K) : Prop where
  lifts : Lifts b
  int (i) : IntK (b i)
  same {i j} : lo i = lo j → b i = b j
  margin {i} : i ≠ 0 → width ≤ b i
  room {i} : i ≠ 0 → 2 * (b i + 6 * width) ≤ hi i - lo i
  leading {i} : i ≠ 0 → b i ≤ inset i → Low M (t i)
  trailing {i} : i ≠ 0 → inset i ≤ b i + width → Price M (t i)

variable [ScriptOK]

omit [Loom] [Script] [ScriptOK] in
section

def pad (k : ℕ) : K := ((k : K) + 1) * (20 * width)

theorem pad_ge (k : ℕ) : 20 * width ≤ pad k :=
  le_mul_of_one_le_left (mul_nonneg (by norm_num) width_pos.le) (le_add_of_nonneg_left k.cast_nonneg)

theorem pad_int (k) : IntK (pad k) :=
  .mul (.add (.natCast _) .one) (.mul (intK_num _) width_int)

theorem pad_sep {k l} (h : k < l) : 20 * width ≤ pad l - pad k := by
  rw [pad, pad, ← sub_mul, add_sub_add_right_eq_sub]
  exact le_mul_of_one_le_left (mul_nonneg (by norm_num) width_pos.le)
    (le_sub_iff_add_le'.mpr (by exact_mod_cast h))

theorem pad_price (k) : Price (-0.5 * Jj) (pad k + 6*width) := by
  unfold pad
  zprice [width_exact]

end

theorem head_post {x : K} :
    ∃ a : Site → K, Lifts a ∧
      (∀ {i j}, lo i = lo j → a i = a j) ∧
      (∀ i, IntK (a i)) ∧ ∀ i, i ≠ 0 →
      a i ≤ (x+1)*scale i ∧ (x+1)*scale i ≤ a i+1 := by
  obtain ⟨a, al, h⟩ := posts ((LiftsOn.const (x+1)).mul ScriptOK.lifts_scale)
  let f i := Site.pick (lo i)
  have hl : Lifts f :=
    Site.liftsOn_pick.comp ScriptOK.lifts_lo (fun i _ => ScriptOK.lo_int i)
  refine ⟨_, al.comp hl (Set.mapsTo_univ _ _),
    (fun e => congrArg (a <| Site.pick ·) e), (fun i => (h _).1), fun i hi => ?_⟩
  obtain ⟨l, m, n, _⟩ := ScriptOK.sector i hi
  have e : (f i : K) = lo i :=
    Site.pick_coe_ok (ScriptOK.lo_int _) l.le (m.trans i.le_N)
  rw [← (ScriptOK.sector_fixed i (f i) hi e.ge (e.le.trans (m.trans n))).2.2.1]
  exact (h _).2

theorem centers [GridLaw] (hM : 0 < M) :
    ∃ a : Site → K, ∀ k, Cut M (fun i => a i + pad k) := by
  obtain ⟨x, ⟨x0, x1⟩, hx⟩ := GridLaw.taper_level hM
  obtain ⟨a, al, ae, ai, ab⟩ := head_post (x := x)
  have wp := one_le_width
  have pos i (h : i ≠ 0) : 0 < scale i :=
    (mon_pos _).trans_le (ScriptOK.scale_large i h)
  have scale_low i (h : i ≠ 0) : Low (-0.95 * Jj) (scale i) := by
    have l : Low (-0.95 * Jj) (mon (-0.95 * Jj)) := by zprice []
    apply l.of_abs_le
    rw [abs_of_pos (mon_pos _), abs_of_pos (pos i h)]
    exact ScriptOK.scale_large _ h
  refine ⟨a, fun k => ?_⟩
  have kp := pad_ge k
  have kc := pad_price k
  refine ⟨al.add (.const _), fun i => (ai i).add (pad_int k),
    fun e => congrArg (· + pad k) (ae e), ?_, ?_, ?_, ?_⟩
  · intro i h
    have : 0 ≤ (x+1)*scale i := mul_nonneg (by positivity) (pos i h).le
    linarith only [(ab i h).2, kp, wp, this]
  · intro i h
    have : pad k + 6 * width ≤ scale i := by
      zprice +sign [kc, scale_low i h, pos i h]
    linarith only [this, (ab i h).1, kp, wp, ScriptOK.sector_length i h,
      mul_le_mul_of_nonneg_right x1 (pos i h).le]
  · intro i h d
    refine hx.low.of_abs_le ?_
    rw [t, abs_of_nonneg (K.smoothTransition.nonneg _), abs_of_nonneg (K.smoothTransition.nonneg _)]
    apply K.smoothTransition.monotone
    rw [le_sub_iff_add_le, le_div_iff₀ (pos i h)]
    linarith only [d, kp, wp, (ab i h).2]
  · intro i h d
    let r := (pad k + 6 * width) / scale i
    have pc : Price 1 r := by dsimp only [r]; zprice [kc, scale_low i h]
    obtain ⟨w, p, e⟩ := GridLaw.relative (a := x) (by zprice [pc]) pc
    have pc' : Price M (x+r).smoothTransition := by rw [e]; zprice [p, hx]
    refine pc'.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.monotone ?_)
    rw [sub_le_iff_le_add, div_le_iff₀ (pos i h)]
    have er : r * scale i = pad k + 6 * width := div_mul_cancel₀ _ (pos i h).ne'
    linarith only [er, (ab i h).1, wp, d]

/-! ## Sliding through vacancies

For `n` a short integer use the reflection of an interval,
translated by `n`. Do it only if both endpoints are in the core;
this is an involution. Compose two such reflections to obtain a shift.
-/

section
variable {i : Site}

def core (E : Site → Prop) (b : Site → K) (i : Site) : Prop :=
  E i ∧ b i ≤ inset i

def live (E : Site → Prop) (b : Site → K) (i : Site) : Prop :=
  ¬ (E i ∧ |inset i - b i| ≤ width)

structure Here (i j : Site) : Prop where
  left : lo j = lo i
  right : hi j = hi i
  mem : lo i ≤ j ∧ (j : K) ≤ hi i

theorem visit (h : i ≠ 0) {x : K} (hx : IntK x) (l : lo i ≤ x) (u : x ≤ hi i) :
    (Site.pick x : K) = x ∧ Here i (Site.pick x) := by
  obtain ⟨y, _, _, z⟩ := ScriptOK.sector i h
  have v := Site.pick_coe_ok hx (y.le.trans l) (u.trans z)
  obtain ⟨p, q, _⟩ := ScriptOK.sector_fixed i (Site.pick x) h
    (l.trans v.ge) (v.le.trans u)
  exact ⟨v, p, q, l.trans v.ge, v.le.trans u⟩

theorem inset_int (i : Site) : IntK (inset i) := by
  rcases min_choice (run i) (hi i - i) with h|h <;> rw [inset, h]
  · exact run_intK i
  · exact (ScriptOK.hi_int i).sub i.int

theorem visit_offset {n} (hn : IntK n) (h : i ≠ 0) (a : |n| ≤ inset i) :
    (i.offset n : K) = i+n ∧ Here i (i.offset n) := by
  unfold inset run at a
  obtain ⟨l, r⟩ := le_min_iff.mp a
  exact visit h (i.int.add hn)
    (by linarith only [(abs_le.mp l).1])
    (by linarith only [(abs_le.mp r).2])

def mirror (n : K) (i : Site) : Site :=
  Site.pick (lo i + hi i - i + n)

theorem visit_mirror {n} (hn : IntK n) (h : i ≠ 0) (a : |n| ≤ inset i) :
    (mirror n i : K) = lo i + hi i - i + n ∧ Here i (mirror n i) := by
  unfold inset run at a
  obtain ⟨l, r⟩ := le_min_iff.mp a
  exact visit h ((((ScriptOK.lo_int i).add (ScriptOK.hi_int i)).sub i.int).add hn)
    (by linarith only [(abs_le.mp r).1])
    (by linarith only [(abs_le.mp l).2])

omit [ScriptOK] in
theorem Here.lip {j} (h : Here i j) : |inset j - inset i| ≤ |(j : K) - i| := by
  unfold inset run
  rw [h.left, h.right]
  exact (abs_min_sub_min_le_max ..).trans (max_le
    (by rw [sub_sub_sub_cancel_right]) (by rw [sub_sub_sub_cancel_left, abs_sub_comm]))

open Classical in
def reflect (E : Site → Prop) (b : Site → K) (n : K) (i : Site) : Site :=
  if core E b i ∧ core E b (mirror n i) then mirror n i else i

variable {b : Site → K} {n : K}

omit [ScriptOK] in
section

theorem live_depth (c : core E b i) (a : live E b i) :
    width < inset i - b i := by
  rw [← abs_of_nonneg (sub_nonneg.mpr c.2)]
  exact lt_of_not_ge fun l => a ⟨c.1, l⟩

theorem reflect_off (n : K) (c : ¬ core E b i) :
    reflect E b n i = i := ite_eq_right (fun h => c h.1)

theorem reflect_keeps (i : Site) :
    core E b (reflect E b n i) ↔ core E b i := by
  unfold reflect
  split
  · rename_i h; exact iff_of_true h.2 h.1
  exact Iff.rfl

end

variable (th : Theater E) (cut : Cut M b)
include th cut

theorem patch_core : Patch Set.univ (core E b) :=
  th.patch.and (Patch.le cut.lifts lifts_inset (fun i _ => cut.int i) (fun i _ => inset_int i))

theorem patch_live : Patch Set.univ (live E b) := by
  have l := lifts_inset.sub cut.lifts
  have k (i) (_ : i ∈ Set.univ) := (inset_int i).sub (cut.int i)
  exact (th.patch.and (((Patch.const_le (-width) l k).and
    (Patch.le_const l k width)).congr (fun _ _ => abs_le.symm))).not

theorem lifts_reflect (hn : IntK n) : Lifts (reflect E b n) := by
  classical
  have m : Lifts (mirror n) :=
    Site.liftsOn_pick.comp
      (((ScriptOK.lifts_lo.add ScriptOK.lifts_hi).sub Site.lifts_val).add (.const n))
      (fun i _ => (((ScriptOK.lo_int i).add (ScriptOK.hi_int i)).sub i.int).add hn)
  have p := patch_core th cut
  exact (p.and (p.comp m (Set.mapsTo_univ _ _))).ite (m.mono (Set.subset_univ _)) .id

omit [ScriptOK] in
theorem shield (c : core E b i) : width ≤ inset i :=
  (cut.margin (th.ne c.1)).trans c.2

variable (hn : IntK n) (hw : |n| ≤ width)
include hn hw

theorem involutive : Function.Involutive (reflect E b n) := by
  intro i
  by_cases c : core E b i ∧ core E b (mirror n i)
  swap
  · have e : reflect E b n i = i := ite_eq_right c
    rw [e, e]
  obtain ⟨v, p⟩ := visit_mirror hn (th.ne c.1.1) (hw.trans (shield th cut c.1))
  have id : mirror n (mirror n i) = i := by
    rw [mirror, v, p.left, p.right]
    ring_nf
    exact i.pick_val
  unfold reflect
  rw [ite_eq_left c, id, ite_eq_left ⟨c.2, c.1⟩]

theorem mirror_depth (c : core E b i) :
    b (mirror n i) = b i ∧ |inset (mirror n i) - inset i| ≤ |n| := by
  obtain ⟨v, p⟩ := visit_mirror hn (th.ne c.1) (hw.trans (shield th cut c))
  refine ⟨cut.same p.left, ?_⟩
  unfold inset run
  rw [p.left, p.right, v, min_comm]
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_) <;> ring_nf <;> simp

theorem depth (i : Site) :
    b (reflect E b n i) = b i ∧ |inset (reflect E b n i) - inset i| ≤ |n| := by
  unfold reflect
  split
  · rename_i h; exact mirror_depth th cut hn hw h.1
  simp

theorem offset_core (c : core E b i) (a : live E b i) : core E b (i.offset n) := by
  obtain ⟨v, p⟩ := visit_offset hn (th.ne c.1) (hw.trans (shield th cut c))
  refine ⟨th.jump c.1 p.mem.1 p.mem.2, ?_⟩
  have l := p.lip
  rw [v, add_sub_cancel_left] at l
  rw [cut.same p.left]
  linarith only [(abs_le.mp (l.trans hw)).1, live_depth c a]

theorem translate (c : core E b i) (a : live E b i) :
    ((reflect E b n (reflect E b 0 i)) : K) = i + n := by
  have hw0 : |(0 : K)| ≤ width := by simpa using width_pos.le
  obtain ⟨v, p⟩ := visit_mirror .zero (th.ne c.1) (hw0.trans (shield th cut c))
  have dep := mirror_depth th cut .zero hw0 c
  have c0 : core E b (mirror 0 i) :=
    ⟨th.jump c.1 p.mem.1 p.mem.2, by
      rw [dep.1, show inset (mirror 0 i) = inset i from by simpa [sub_eq_zero] using dep.2]; exact c.2⟩
  have e : mirror n (mirror 0 i) = i.offset n := by
    rw [mirror, Site.offset, v, p.left, p.right]
    congr 1
    ring
  have z : reflect E b 0 i = mirror 0 i := ite_eq_left ⟨c, c0⟩
  rw [z, reflect, e, ite_eq_left ⟨c0, offset_core th cut hn hw c a⟩]
  exact (visit_offset hn (th.ne c.1) (hw.trans (shield th cut c))).1

omit hn hw in
theorem separation (c : core E b i) (a : live E b i)
    {j : Site} (d : ¬ core E b j) :
    width ≤ i.steps j := by
  have u := shield th cut c
  unfold inset run at u
  obtain ⟨l, r⟩ := le_min_iff.mp u
  refine le_min ?_ ?_
  · rw [abs_sub_comm]
    refine le_of_not_gt fun h => d ?_
    exact i.offset_sub j ▸ offset_core th cut (j.int.sub i.int) h.le c a
  · obtain ⟨hl, _, _, hr⟩ := ScriptOK.sector i (th.ne c.1)
    rw [le_sub_comm, abs_le]
    constructor
    · linarith only [l, hl, j.le_N]
    · linarith only [r, hr, j.nonneg]

omit hn in
theorem mixed (c : core E b i) (a : live E b i)
    {k : Site} (v : (k : K) = i+n) {j : Site} (d : ¬ core E b j) :
    k.steps j ≤ 2 * i.steps j := by
  have e := abs_abs_sub_abs_le_abs_sub ((k : K)-j) ((i : K)-j)
  rw [sub_sub_sub_cancel_right, v, add_sub_cancel_left] at e
  have g := separation th cut c a d
  have : |k.steps j - i.steps j| ≤ width := by
    unfold Site.steps
    rw [v]
    refine (abs_min_sub_min_le_max ..).trans (max_le (e.trans hw) ?_)
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact e.trans hw
  linarith only [g, (abs_le.mp this).2]

omit hn hw in
theorem shift {m : Site → K}
    (h : ∀ i, E i → |inset i - b i| ≤ 2 * width → m i = 0)
    (hn : IntK n) (hw : |n| ≤ width) :
    ∃ e, Shift E (core E b) (live E b) m n e := by
  have hw0 : |(0 : K)| ≤ width := by simpa using width_pos.le
  let e := ((involutive th cut .zero hw0).toPerm _).trans
    ((involutive th cut hn hw).toPerm _)
  have keep (i) : core E b (e i) ↔ core E b i :=
    (reflect_keeps _).trans (reflect_keeps i)
  have fix {i} (c : ¬ core E b i) : e i = i := by
    change reflect E b n (reflect E b 0 i) = i
    rw [reflect_off _ c, reflect_off _ c]
  have se i : E (e i) ↔ E i := by
    by_cases c : core E b i
    · exact iff_of_true ((keep i).mpr c).1 c.1
    rw [fix c]
  have move {i} (c : core E b i) (a : live E b i) :
      (e i : K) = i + n :=
    translate th cut hn hw c a
  refine ⟨e, (lifts_reflect th cut hn).comp
    (lifts_reflect th cut .zero) (Set.mapsTo_univ _ _),
    (lifts_reflect th cut .zero).comp (lifts_reflect th cut hn)
      (Set.mapsTo_univ _ _), keep, se, ?_, fix, move, ?_⟩
  · intro i a
    obtain ⟨ie, d⟩ := not_not.mp a
    refine h _ ((se _).mpr ie) ?_
    have h₀ := depth th cut .zero hw0 i
    have h₁ := depth th cut hn hw (reflect E b 0 i)
    have eb : b (e i) = b i := h₁.1.trans h₀.1
    have z : inset (reflect E b 0 i) = inset i := by simpa [sub_eq_zero] using h₀.2
    rw [z] at h₁
    rw [eb, two_mul]
    exact (abs_sub_le _ (inset i) _).trans (add_le_add (h₁.2.trans hw) d)
  · intro i j a a'
    have sym (i j : Site) : i.steps j = j.steps i := by
      unfold Site.steps; rw [abs_sub_comm]
    have nn : 0 ≤ i.steps j := by
      refine le_min (abs_nonneg _) (sub_nonneg.mpr (abs_le.mpr ?_))
      constructor <;> linarith only [i.nonneg, j.nonneg, i.le_N, j.le_N]
    have twice : i.steps j ≤ 2 * i.steps j := by linarith only [nn]
    by_cases c : core E b i <;> by_cases d : core E b j
    · apply le_trans _ twice
      unfold Site.steps
      rw [move c a, move d a', add_sub_add_right_eq_sub]
    · rw [fix d]; exact mixed th cut hw c a (move c a) d
    · rw [fix c, sym, sym i j]
      exact mixed th cut hw d a' (move d a') c
    · rw [fix c, fix d]
      exact twice

end

/-! ## The mask profile -/

omit [Loom] [Script] [ScriptOK] in
section

def bump (x : K) : K :=
  (3 + x / width).smoothTransition * (3 - x / width).smoothTransition

theorem price_bump (x : K) : Price 0 (bump x) := by
  simpa only [add_zero, bump] using (Price.smoothTransition _).mul (Price.smoothTransition _)

theorem bump_one {x} (h : |x| ≤ 2 * width) : bump x = 1 := by
  have : |x / width| ≤ 2 := by rwa [abs_div, abs_of_pos width_pos, div_le_iff₀ width_pos]
  obtain ⟨l, r⟩ := abs_le.mp this
  rw [bump, K.smoothTransition.one_of_one_le (by linarith only [l]),
    K.smoothTransition.one_of_one_le (by linarith only [r]), one_mul]

theorem bump_zero {x} (h : 3 * width ≤ |x|) : bump x = 0 := by
  have : 3 ≤ |x / width| := by rwa [abs_div, abs_of_pos width_pos, le_div_iff₀ width_pos]
  unfold bump
  rcases le_abs.mp this with d|d
  · exact mul_eq_zero_of_right _ (K.smoothTransition.zero_of_nonpos (by linarith only [d]))
  · exact mul_eq_zero_of_left (K.smoothTransition.zero_of_nonpos (by linarith only [d])) _

theorem lifts_bump : Lifts bump := by
  have d : Lifts (fun x => x / width) := by
    simp only [div_eq_mul_inv]; exact .mul .id (.const _)
  exact ((LiftsOn.const _).add d).smoothTransition.mul
    ((LiftsOn.const _).sub d).smoothTransition

theorem plays_bump [ElemTheory] (x v : K) (hv : Price 0 v) :
    Plays slowRate (fun n => bump (x + v*n)) := by
  let c := v / width / mon slowRate
  have p (t) (h : t ∈ delta) : Price 0 (c*t) := by
    dsimp only [c]; zprice [width_exact, hv, h]
  have a (y d : K) (pc : ∀ t ∈ delta, Price 0 (d*t)) :
      Arc (fun t => (y + d*t).smoothTransition) := by
    refine ((Arc.const y).add ((Arc.const d).mul .id)).smoothTransition (fun t h => ?_)
    simpa using pc t h
  refine ⟨_, (a (3 + x/width) c p).mul
    (a (3 - x/width) (-c) (fun t h => by simpa using (p t h).neg)), ?_⟩
  intro n _ _
  have e : c * (mon slowRate * n) = v*n/width := by
    dsimp only [c]
    rw [← mul_assoc, div_mul_cancel₀ _ (mon_pos _).ne']
    ring
  dsimp only
  rw [bump, neg_mul, e, add_div, sub_add_eq_sub_sub, ← add_assoc, ← sub_eq_add_neg]

end

/-- On either end of the sector. -/
def pair (b : Site → K) (i : Site) : K := bump (inset i - b i)

omit [ScriptOK] in
theorem split {b} (h : Cut M b) {i : Site} (h0 : i ≠ 0) :
    pair b i = bump (run i - b i) + bump (hi i - i - b i) := by
  unfold pair inset run
  have w := width_pos
  have r := h.room h0
  rcases le_total ((i : K) - lo i) (hi i - i) with e|e
  · have z : 3 * width ≤ hi i - i - b i := by linarith only [w, r, e]
    rw [min_eq_left e, bump_zero (z.trans (le_abs_self _)), add_zero]
  · have z : 3 * width ≤ (i : K) - lo i - b i := by linarith only [w, r, e]
    rw [min_eq_right e, bump_zero (z.trans (le_abs_self _)), zero_add]

theorem plays_pair [ElemTheory] {b} (h : Cut M b)
    {i : Site} (h0 : i ≠ 0) (d : width ≤ inset i) :
    PlaysAt slowRate i (pair b) := by
  apply ((plays_bump (run i - b i) _ Price.one).add
    (plays_bump (hi i - i - b i) _ Price.one.neg)).congr
  intro n hn hs
  obtain ⟨v, p⟩ := visit_offset hn h0 ((short (hs.mono (by price []))).trans d)
  have he : i.offset n ≠ 0 := theater_all.jump h0 p.mem.1 p.mem.2
  rw [split h he, h.same p.left]
  unfold run
  rw [p.left, p.right, v]
  ring_nf

def curtain (a : Site → K) (N : ℕ) (i : Site) : K :=
  ∑ k : Fin N, ((k.val : K) + 1)⁻¹ * pair (fun j => a j + pad k.val) i

omit [ScriptOK] in
theorem curtain_hit (a : Site → K) (N : ℕ) (k : Fin N) (i : Site)
    (h : |inset i - (a i + pad k.val)| ≤ 2 * width) :
    curtain a N i = ((k.val : K) + 1)⁻¹ := by
  unfold curtain pair
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k), bump_one h, mul_one]
  intro j _ ne
  have hp := width_pos
  refine mul_eq_zero_of_right _ (bump_zero ?_)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with l|l
  · exact le_abs.mpr (.inl (by linarith only [pad_sep l, (abs_le.mp h).1, hp]))
  · exact le_abs.mpr (.inr (by linarith only [pad_sep l, (abs_le.mp h).2, hp]))

end Window

open Window

/-- Installing vacancies by affine amplitude modification at as many
standard nodes as required for interpolation. -/
theorem vacancies [ScriptOK] [GridLaw] [ElemTheory]
    (th : Theater E) (hM : 0 < M) (N : ℕ) :
    ∃ f : Site → K, Price 0 f ∧ Lifts f ∧
      ∀ k : Fin N, ∃ v : Vacancy E M, v.mask = fun i => 1 - (k.val + 1 : K) * f i := by
  obtain ⟨a, cuts⟩ := centers hM
  have fp : Price 0 (curtain a N) :=
    fun i => Price.sum fun k _ => by
      unfold pair
      have p : Price 0 ((k.val : K) + 1)⁻¹ :=
        Price.one.of_le (by positivity)
          (inv_le_one_of_one_le₀ (le_add_of_nonneg_left k.val.cast_nonneg))
      simpa only [add_zero] using p.mul (price_bump (inset i - (a i + pad k.val)))
  have fl : Lifts (curtain a N) := LiftsOn.sum fun k _ =>
    (LiftsOn.const _).mul
      (lifts_bump.comp (lifts_inset.sub (cuts k.val).lifts) (Set.mapsTo_univ _ _))
  refine ⟨_, fp, fl, fun k => ?_⟩
  let b i := a i + pad k.val
  have c : Cut M b := cuts _
  refine ⟨{
    core := core E b
    live := live E b
    mask := fun i => 1 - (k.val + 1 : K) * curtain a N i
    patch := patch_core th c
    patch_live := patch_live th c
    lifts := (LiftsOn.const _).sub ((LiftsOn.const _).mul fl)
    price := fun i => by zprice [fp i]
    sub := fun h => h.1
    outside := fun h j => h j.1
    low := fun h => c.leading (th.ne h.1) h.2
    deep := ?_
    plays := ?_
    shift := fun hn hs => shift th c (fun i _ h => by
      rw [curtain_hit a N k i h, mul_inv_cancel₀ (by positivity), sub_self]) hn (short hs)
  }, rfl⟩
  · intro i e p
    have r : Window.width < inset i - b i := by
      rw [lt_sub_iff_add_lt']
      exact lt_of_not_ge fun h => p (c.trailing (th.ne e) h)
    refine ⟨⟨e, sub_nonneg.mp (width_pos.trans r).le⟩, fun h => ?_⟩
    exact r.not_ge (abs_le.mp h.2).2
  · intro i e
    exact (Plays.const _).sub ((Plays.const _).mul
      (Plays.sum fun l _ => (Plays.const _).mul
        (plays_pair (cuts l.val) (th.ne e.1) (shield th c e))))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Spin
