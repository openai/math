module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG.SlabFGJoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
Combining everything for the soft Einstein correction.
First we work modulo ray solves. Then we supply those solves
and the remaining auxiliary properties via the pencil geometry.
This completes the slab interface (`Foundry.Slab`).

# Turning on the unfolded source and combining the stages

We work with hypotheses on two ray solves and on the weak slab passage.

The unfolded source has two transitions per slab. We put both
in early and late pulse windows respectively, and use an exact
divergence solve there to remove the extra divergence from cutting
off. This gives an unfolded source on whole ice, not just near slabs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith RealLinear

section
namespace SlabFG

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

/-! ## RaySolve -/

variable {B : Type}

/-- Windows inside which we can solve. May have larger period than
the metric, as when solving on unfolded slabs. -/
structure Window (d : Day) (b : K) (A : Set K) : Prop where
  period : Slides d.booth.period b
  pos : 0 < b
  active : ∀ i, Slides b i → ∀ q ∈ A, q + i ∈ A
  mosaic : Mosaic A
  narrow : ∀ q ∈ A, ∃ j, IntK j ∧ d.booth.Near j 0.1 q

def Repeat (b : K) (s : Set (KV 4)) (f : KV 4 → B) :=
  ∀ ⦃a⦄, Slides b a → EqOn (f ∘ shiftT a) f s

structure Signal [Zero B] [Prices B] [Arcs B] {R : Type} [Reps B R]
    (d : Day) (e : K) (r : ℝ) (b : K) (A : Set K) (p : ℝ) (f : KV 4 → B) : Prop where
  fr : Fringe ((wall r).pad (d.booth.Ice e)) p f
  repeats : Repeat b (d.booth.Ice e) f
  hush : Hush (d.booth.Ice e) r f
  mute : ∀ x ∈ d.booth.Ice e, label d x ∉ A → f x = 0

structure Pulse (d : Day) (e : K) (r : ℝ) (b : K) (A : Set K) (p : ℝ) (f : Field4) : Prop
    extends Signal d e r b A p f where
  symm : ∀ x ∈ d.booth.Ice e, (f x).IsSymm

structure RaySolve (d : Day) : Prop where
  pay {e r b A p f} : Weather d e r → Window d b A →
    Signal d e r b A p f → ∃ g, Pulse d e r b A (p-1000) g ∧
      EqOn (drain d g) f (d.booth.Ice e)
  kill {e r b A p f} : Weather d e r → Window d b A →
    Pulse d e r b A p f → ∃ h, Pulse d e r b A (p-1000) h ∧
      ∀ x ∈ d.booth.Ice e, ClearRay d d.pencil true x (f x + vary d h x)

/-! ## Turn-on and turn-off in narrow windows -/

def swath (d : Day) := 20*d.booth.step
def inset (d : Day) := swath d - 2*hemWidth d

def span (d : Day) (a : K) := plate d (-a) a

def glow (d : Day) := span d (swath d) \ span d (inset d)

def slope (d : Day) (a : K) := K.smoothTransition ((swath d - a)/hemWidth d)

def shutter (d : Day) (i t : K) :=
  slope d (stamp d i - t) * slope d (t - stamp d i)

def flash (d : Day) (t : K) := shutter d (page d t) t

def lamp (d : Day) := flash d ∘ label d

variable {d : Day} {p q r ℓ : ℝ} {e e' a b i t : K} {x : KV 4} {s : Set (KV 4)}

theorem Mosaic.compl {A : Set K} (g : Mosaic A) : Mosaic Aᶜ :=
  fun _ h _ n ht => h (g ht (High.sub_symm n))

theorem span_mosaic (d : Day) (a : K) : Mosaic (span d a) := plate_mosaic ..

variable [Bell.WindowTheory]

namespace Sheet

variable (h : Sheet d)
include h

theorem swage : swath d ∈ Icc 60 80 := by
  unfold swath
  exact ⟨by karith [h.bell.step_mem.1], by karith [h.bell.step_mem.2]⟩

theorem inset_width : inset d ∈ Icc 58 (swath d) := by
  have b : hemWidth d ≤ 1 := by unfold hemWidth; karith [h.good.ticks.pitch_le]
  unfold inset
  exact ⟨by karith [h.swage.1, b], by karith [h.hem_pos]⟩

theorem span_page (a80 : a ≤ 80) (m : t ∈ span d a) :
    |t - stamp d (page d t)| ≤ a + hemWidth d := by
  obtain ⟨δ, hδ, l, r⟩ := page_window h.toSound (by karith [a80]) (by karith [a80]) m
  have g := hδ.abs_lt h.hem_low
  rw [abs_of_pos h.hem_pos] at g
  have k := (abs_lt.mp g).2
  exact abs_le.mpr ⟨by karith [l, k], by karith [r, k]⟩

omit [Bell.WindowTheory] in
theorem stamp_near {n : K} (hi : IntK i) (hn : IntK n)
    (loc : |t - stamp d i - n*d.booth.step| ≤ 2*hemWidth d) :
    ∃ j, IntK j ∧ d.booth.Near j 0.1 t := by
  refine ⟨_, hi.add hn, _, hi.mul (show IntK (100:K) by simpa using IntK.natCast 100), ?_⟩
  rw [show t-d.booth.center (i+n)-i*100*d.booth.period =
    t-stamp d i-n*d.booth.step by unfold stamp Ticks.center; karith]
  exact loc.trans (by unfold hemWidth; karith [h.good.ticks.pitch_pos])

theorem glow_window : Window d (book d) (glow d) where
  period := slide_book h.toSound
  pos := by karith [book_ge h.toSound]
  active i hi t m := ⟨(plate_slide h.toSound hi).mpr m.1,
    fun k => m.2 ((plate_slide h.toSound hi).mp k)⟩
  mosaic _ m _ ht := ⟨span_mosaic _ _ m.1 ht, (span_mosaic ..).compl m.2 ht⟩
  narrow t m := by
    obtain ⟨l, r⟩ := abs_le.mp (h.span_page h.swage.2 m.1)
    have ne : ¬ |t-stamp d (page d t)| ≤ inset d :=
      fun k => m.2 ⟨_, page_int .., mem_window (abs_le.mp k)⟩
    have u : IntK (20:K) := by simpa using IntK.natCast 20
    unfold inset swath at ne
    unfold swath at l r
    rw [abs_le, not_and_or] at ne
    rcases ne with k|k
    · exact h.stamp_near (page_int d t) u.neg (abs_le.mpr
        ⟨by karith [l, h.hem_pos], by karith [k]⟩)
    · exact h.stamp_near (page_int d t) u (abs_le.mpr
        ⟨by karith [k], by karith [r, h.hem_pos]⟩)

omit [Bell.WindowTheory] in
theorem shutter_off (hi : IntK i) (m : t ∉ span d (swath d)) :
    shutter d i t = 0 := by
  by_contra ne
  have k {a} (ne : slope d a ≠ 0) : a ≤ swath d :=
    le_of_not_gt fun lt => ne (K.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lt.le) h.hem_pos.le))
  obtain ⟨l, r⟩ := mul_ne_zero_iff.mp ne
  exact m ⟨_, hi, mem_window ⟨by karith [k l], k r⟩⟩

omit [Bell.WindowTheory] in
theorem flash_off (m : t ∉ span d (swath d)) : flash d t = 0 :=
  h.shutter_off (page_int ..) m

theorem flash_on (m : t ∈ span d (inset d)) : flash d t = 1 := by
  obtain ⟨l, r⟩ := abs_le.mp (h.span_page (h.inset_width.2.trans h.swage.2) m)
  unfold inset at l r
  have k {a} (le : hemWidth d ≤ swath d - a) : slope d a = 1 :=
    K.smoothTransition.one_of_one_le ((one_le_div h.hem_pos).mpr le)
  rw [flash, shutter, k (by karith [l]), k (by karith [r]), mul_one]

theorem swath_pages : span d (swath d) ⊆ pages d :=
  plate_pages (by karith [h.swage.2]) (by karith [h.swage.2])

theorem flash_period (hi : Slides (book d) i) (t : K) :
    flash d (t+i) = flash d t := by
  by_cases m : t ∈ span d (swath d)
  · obtain ⟨n, hn, rfl⟩ := hi
    rw [flash, page_period h.toSound (h.swath_pages m) hn, shutter, stamp_period h.toSound,
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    rfl
  · rw [h.flash_off m, h.flash_off (fun k => m ((plate_slide h.toSound hi).mp k))]

omit [Bell.WindowTheory] in
theorem lift_shutter : Lifts (Function.uncurry (shutter d)) := by
  have k : Lifts (slope d) :=
    (((LiftsOn.const _).sub .id).div (.const _) (fun _ _ => h.hem_pos.ne')).smoothTransition
  exact .mul (k.comp ((((lifts_stamp d).comp LiftsOn.id.fst (fun _ _ => trivial))).sub
    LiftsOn.id.snd) (fun _ _ => trivial)) (k.comp (LiftsOn.id.snd.sub ((lifts_stamp d).comp
      LiftsOn.id.fst (fun _ _ => trivial))) (fun _ _ => trivial))

theorem lift_flash : Lifts (flash d) := by
  refine liftsOn_of_nearest (.div (.sub .id (.const d.booth.start)) (.const _)
    (fun _ _ => (stride_pos h.toSound).ne')) <|
    (h.lift_shutter.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ _ => trivial)).congr ?_
  rintro ⟨t, i⟩ ⟨_, g⟩
  change shutter d i t = flash d t
  by_cases m : t ∈ span d (swath d)
  · have e : i = page d t := by
      apply g.eq (page_int ..)
      rw [div_sub' (stride_pos h.toSound).ne', abs_div, abs_of_pos (stride_pos h.toSound)]
      apply (div_lt_iff₀ (stride_pos h.toSound)).mpr
      rw [sub_sub, mul_comm (stride d), ← stamp_eq]
      exact (abs_wide_window (page_wide h.toSound (h.swath_pages m))).trans
        (by karith [stride_ge h.toSound])
    rw [e]
    rfl
  · rw [h.flash_off m, h.shutter_off g.int m]

omit h [Bell.WindowTheory] in
theorem flash_price (d : Day) (t : K) : Price 0 (flash d t) :=
  add_zero (0:ℝ) ▸ Price.mul (.smoothTransition _) (.smoothTransition _)

variable [Tools]

omit [Bell.WindowTheory] in
theorem arc_slope {f : K → K} (hf : Arc f)
    (g : ∀ t ∈ delta, High 0 (f t-f 0)) : Arc (slope d ∘ f) :=
  (((Arc.const _).sub hf).div (.const _)
    (fun _ _ => by unfold hemWidth; zprice [h.pitch]) h.hem_low).smoothTransition
      fun t ht => by
        rw [← sub_div, sub_sub_sub_cancel_left]
        exact sub_zero (0:ℝ) ▸ ((g t ht).sub_symm.div h.hem_low).price

theorem arc_flash {f : K → K} (hf : Arc f)
    (g : ∀ t ∈ delta, High 0 (f t-f 0)) : Arc (flash d ∘ f) := by
  by_cases m : f 0 ∈ span d (swath d)
  · let c := stamp d (page d (f 0))
    have a := h.arc_slope ((Arc.const c).sub hf)
      (fun t ht => by rw [sub_sub_sub_cancel_left]; exact (g t ht).sub_symm)
    have b := h.arc_slope (hf.sub (Arc.const c))
      (fun t ht => by rw [sub_sub_sub_cancel_right]; exact g t ht)
    exact (a.mul b).congr (fun t ht => by
      change _ = flash d (f t)
      rw [flash, page_disc h.toSound (h.swath_pages m) (g t ht)]
      rfl)
  · exact (Arc.const 0).congr fun t ht =>
      (h.flash_off ((span_mosaic ..).compl m (g t ht))).symm

end Sheet

variable [Tools]
namespace Weather
variable (w : Weather d e r)
include w

omit [Bell.WindowTheory] in
theorem label_high {y : KV 4} (g : y ∈ disc r x) :
    High 0 (label d y - label d x) :=
  ((High.apply ((w.ground.report.chart .flat true).discQ x w.rate g) 0).mono w.width.ok.1)

theorem fr_lamp : Fringe ((wall r).pad (d.booth.Ice e)) 0 (lamp d) :=
  ⟨w.lift_flash.comp w.lift_label (fun _ _ => trivial), fun _ => Sheet.flash_price d _,
    fun {g} m => w.arc_flash (f := label d ∘ g)
      (((w.texture .flat true).Q.path m).plot.1.apply 0)
      (fun _ ht => w.label_high (m.plot.2 ht).high)⟩

omit [Tools] in
theorem repeat_lamp : Repeat (book d) (d.booth.Ice e) (lamp d) := by
  intro a ha x _
  obtain ⟨m, hm, rfl⟩ := (slide_book w.toSound).trans ha
  change flash d (label d _) = _
  rw [w.label_period hm, w.flash_period ha]
  rfl

theorem central (hx : x ∈ path d e) :
    label d x ∉ glow d ∧ lamp d x = 1 := by
  obtain ⟨j, hj, m⟩ := hx.2
  have k := w.label_diff (w.reach.sub hx.1)
  have i : label d x ∈ span d (inset d) :=
    ⟨j, hj, mem_window ⟨by karith [w.inset_width.1, k.1, (window_bound m).1],
      by karith [w.inset_width.1, k.2, (window_bound m).2]⟩⟩
  exact ⟨fun g => g.2 i, w.flash_on i⟩

theorem dark (hx : x ∈ tube d e (-100) (-90)) :
    label d x ∉ glow d ∧ lamp d x = 0 := by
  obtain ⟨j, hj, m⟩ := hx.2
  have k := w.label_diff (w.reach.sub hx.1)
  obtain ⟨l, r⟩ := window_bound m
  have eq : page d (label d x) = j := page_eq w.toSound hj
    (mem_window ⟨by karith [k.1, l], by karith [k.2, r]⟩)
  have no : label d x ∉ span d (swath d) := by
    intro h
    have j := w.span_page w.swage.2 h
    rw [eq] at j
    have e : hemWidth d ≤ 1 := by unfold hemWidth; karith [w.good.ticks.pitch_le]
    karith [r, k.2, (abs_le.mp j).1, w.swage.2, e]
  exact ⟨fun g => no g.1, w.flash_off no⟩

theorem lamp_constant (hx : label d x ∉ glow d) :
    EqOn (lamp d) (fun _ => lamp d x) (disc r x) := by
  intro y hy
  by_cases m : label d x ∈ span d (swath d)
  · have k : label d x ∈ span d (inset d) := by_contra fun a => hx ⟨m, a⟩
    exact (w.flash_on (span_mosaic _ _ k (w.label_high hy))).trans (w.flash_on k).symm
  · exact (w.flash_off ((span_mosaic ..).compl m (w.label_high hy))).trans (w.flash_off m).symm

end Weather

/-! ## Paying the turn-on cost -/

variable {f g h : Field4} {A : Set K} {l : Lace}

section
omit [Bell.WindowTheory]

omit [Tools] in
theorem Pulse.roll (m : Pulse d e r b A p f) : Roll (wall r) (d.booth.Ice e) p f :=
  ⟨m.fr, m.symm⟩

omit [Tools] in
theorem Hush.mask [AddCommGroup B] [Module K B] {f : KV 4 → B} (h : Hush s r f) (a : Dye) :
    Hush s r (mask a f) := by
  intro x hx
  rw [SlabFG.mask, h hx, Pi.zero_apply, smul_zero]

namespace Repeat
section
omit [Tools]

variable {σ τ : KV 4 → B}

theorem add [Add B] (k : Repeat b s σ) (v : Repeat b s τ) : Repeat b s (σ+τ) :=
  fun _ ha _ hx => congrArg₂ (· + ·) (k ha hx) (v ha hx)

theorem sub [Sub B] (k : Repeat b s σ) (v : Repeat b s τ) : Repeat b s (σ-τ) :=
  fun _ ha _ hx => congrArg₂ (· - ·) (k ha hx) (v ha hx)

theorem mask [SMul K B] (k : Repeat b s σ) {a : Dye} (v : Repeat b s a) :
    Repeat b s (mask a σ) := fun _ ha _ hx => congrArg₂ (· • ·) (v ha hx) (k ha hx)

end

theorem drain_field (m : Repeat b s f)
    (w : Reach d l s) (hb : Slides d.booth.period b) (hf : Roll l s p f) :
    Repeat b s (drain d f) :=
  fun _ ha x hx => ((w.drain_eq hf (m ha).symm hx).trans
    (w.drain_shift (hb.trans ha) f x)).symm

end Repeat
end

structure Opened (d : Day) (e : K) (r p q : ℝ) (f g : Field4) : Prop where
  roll : Roll (wall r) (d.booth.Ice e) p g
  hush : Hush (d.booth.Ice e) r g
  loops : Repeat (book d) (d.booth.Ice e) g
  central : EqOn g f (path d e)
  early : EqOn g 0 (tube d e (-100) (-90))
  paid : Paid d (d.booth.Ice e) q g

theorem Weather.ignite (w : Weather d e r) (ray : RaySolve d)
    (hf : Freight d e r p q f) :
    ∃ g, Opened d e r (p-1001) q f g := by
  let k := mask (lamp d) f
  have hk : Roll (wall r) (d.booth.Ice e) p k := hf.roll.mask w.fr_lamp
  have z := hf.hush.mask (lamp d)
  have per := slide_book w.toSound
  have l : Repeat (book d) (d.booth.Ice e) f := fun _ ha => hf.loops (per.trans ha)
  have lk := l.mask w.repeat_lamp
  have fee : Signal d e r (book d) (glow d) (p-1)
      (mask (lamp d) (drain d f) - drain d k) := by
    refine {
      fr := (((w.fr_lamp.smul (w.reach.fr_drain hf.roll.fr)).zleft).sub
        (w.reach.fr_drain hk.fr)).mono (by rw [w.fee]; rlinear (expand := [Width]) [w.width])
      repeats := ((l.drain_field w.reach per hf.roll).mask w.repeat_lamp).sub
        (lk.drain_field w.reach per hk)
      hush := ?_
      mute := ?_ }
    · have p {u : Field4} (h : Hush (d.booth.Ice e) r u) :=
        h.through (fun _ => locally_drain d) w.zone.toBrim w.width.ok.2
      exact ((p hf.hush).mask _).sub (p z)
    · intro x hx ne
      have v := w.reach.crop (w.zone.clip x) inter_subset_left
      have eq : EqOn k (lamp d x • f) (d.booth.Ice e ∩ disc r x) :=
        fun _ hy => congrArg (· • _) (w.lamp_constant ne hy.2)
      rw [Pi.sub_apply, v.drain_eq (hk.crop inter_subset_left) eq ⟨hx, mem_disc_self⟩,
        (locally_drain d).smul (hf.roll.hol w.zone.toBrim hx), mask, sub_self]
  obtain ⟨h, m, b⟩ := ray.pay w w.glow_window fee
  refine ⟨k+h, ⟨(hk.mono (by rlinear)).add (m.roll.mono (by rlinear)), z.add m.hush,
    lk.add m.repeats, ?_, ?_, ?_⟩⟩
  · intro x hx
    rw [Pi.add_apply, m.mute x hx.1 (w.central hx).1, add_zero]
    rw [show k x = lamp d x • f x from rfl, (w.central hx).2, one_smul]
  · intro x hx
    rw [Pi.add_apply, m.mute x hx.1 (w.dark hx).1, add_zero]
    rw [show k x = lamp d x • f x from rfl, (w.dark hx).2, zero_smul]; rfl
  · intro x hx
    rw [w.reach.drain_add hk m.roll hx, Pi.add_apply, b hx, Pi.sub_apply, add_sub_cancel]
    exact ((w.fr_lamp.price hx).smul (hf.paid hx)).mono (by rw [zero_add])

/-! ## Retreat and wrapping a field globally -/

structure Route (d : Day) (e : K) (r : ℝ) (e' : K) (r' : ℝ) : Prop where
  start : Weather d e r
  finish : Weather d e' r'
  lt : e < e'
  gap : Low 0 (e'-e)
  rise : r < r'

variable {r' : ℝ}

namespace Route

omit [Bell.WindowTheory]
variable (R : Route d e r e' r')
include R

omit [Tools] in
theorem split : ∃ i t, Route d e r i t ∧ Route d i t e' r' := by
  obtain ⟨t, l, m⟩ := exists_between R.rise
  let i := (e+e')/2
  have a : e < i := by dsimp [i]; karith [R.lt]
  have b : i < e' := by dsimp [i]; karith [R.lt]
  have w : Weather d i t := ⟨R.start.toSheet, ⟨R.start.ap.1.trans a.le,
    b.le.trans R.finish.ap.2⟩, R.start.width.1.trans l.le, m.le.trans R.finish.width.2⟩
  have k : Low 0 ((e'-e)/2) := by zprice [R.gap]
  exact ⟨_, _, ⟨R.start, w, a, (show i-e = (e'-e)/2 by dsimp [i]; karith).symm ▸ k, l⟩,
    w, R.finish, b, (show e'-i = (e'-e)/2 by dsimp [i]; karith).symm ▸ k, m⟩

omit [Tools] in
theorem sub : d.booth.Ice e' ⊆ d.booth.Ice e := doors_step R.start.toSheet R.lt.le

omit [Tools] R in
theorem taper_shift (d : Day) (e e' a : K) (x : KV 4) :
    d.booth.iceTaper e e' (shiftT a x) = d.booth.iceTaper e e' x := rfl

omit [Tools] R in
theorem room (w : Weather d e r) : e ∈ Icc (-1) 1 :=
  ⟨by karith [w.ap.1, w.ground.mem.1], w.ap.2⟩

theorem wrap (hf : Roll (wall r) (d.booth.Ice e) p f)
    (z' : Hush (d.booth.Ice e) r f)
    (l : Repeat b (d.booth.Ice e) f) :
    ∃ g : Field4, Stored p r' (line b) g ∧ (∀ x, (g x).IsSymm) ∧
      (∀ x, z x ≤ mon r' → g x = 0) ∧
      EqOn f g (d.booth.Ice e') ∧
      (∀ x, g x ≠ 0 → x ∈ d.booth.Ice e ∧ f x ≠ 0) := by
  have hem := hem_iceTaper R.start.good.ticks R.start.good.frugal
    (room R.start) (room R.finish) R.lt R.gap R.start.width.ok
  rw [pad_wall] at hem
  let g := mask (d.booth.iceTaper e e') f
  have ne (x) (n : g x ≠ 0) : x ∈ d.booth.Ice e ∧ f x ≠ 0 :=
    ⟨by_contra fun hx => n (by simp [g, mask, hem.vanish (mem_univ _) hx]),
      fun hz => n (by simp [g, mask, hz])⟩
  have fr : Fringe ((wall r).pad univ) p g :=
    (hem.smul_cut (hf.crop inter_subset_right).fr (R.start.zone.sat _).still).toFringe.zleft
  have hole (x) (hx : x ∈ d.booth.Ice e) (hz : z x ≤ mon r') : f x = 0 := by
    apply z'.here hx
    rcases R.start.pos R.start.width hx with k|k
    · exact ((Price.mon r').of_abs_le
        ((abs_of_pos k).le.trans (hz.trans (le_abs_self _)))).high R.rise
    · exact k
  have z₁ (x) (hz : z x ≤ mon r') : g x = 0 := by
    by_contra k
    exact (ne _ k).2 (hole _ (ne _ k).1 hz)
  have z₂ : Hush univ r' g :=
    fun _ h => z₁ _ (abs_lt.mp (High.abs_lt_mon h.2)).2.le
  refine ⟨_, (z₂.upgrade fr R.rise.le).toStored ?_, ?_, z₁, ?_, ne⟩
  · intro v hv x
    rw [add_slide hv]
    simp only [g, mask, taper_shift]
    by_cases hx : x ∈ d.booth.Ice e
    · exact congrArg _ (l (hv 0) hx)
    · rw [hem.vanish (mem_univ _) hx, zero_smul, zero_smul]
  · intro x
    by_cases h : g x = 0
    · rw [h]; exact Matrix.isSymm_zero
    · exact (hf.sym (ne _ h).1).smul _
  · intro x hx
    rcases le_total (z x) (mon r') with hz|hz
    · rw [hole _ (R.sub hx) hz, z₁ _ hz]
    have one := iceTaper_one R.start.good.ticks R.start.good.frugal
      (room R.finish) R.lt R.gap hx (le_trans (neg_nonpos.mpr (mon_pos _).le)
        ((mon_pos _).le.trans hz))
    simp [g, mask, one]

theorem paid_copy (hf : Roll (wall r) (d.booth.Ice e) p f)
    (a : Paid d (d.booth.Ice e) q f)
    (eq : EqOn f g (d.booth.Ice e')) :
    Paid d (d.booth.Ice e') q g := by
  have fg := hf.restrict (wall_le R.rise.le R.sub)
  intro x hx
  rw [← R.finish.reach.drain_eq fg eq hx]
  exact a (R.sub hx)

end Route

omit [Tools] [Bell.WindowTheory] in
theorem store_looser [Zero B] [Prices B] [Arcs B] {R : Type} [Reps B R]
    {f : KV 4 → B} {b : KV 4}
    (h : Stored p r b f) (le : q ≤ p) (rise : r ≤ r') :
    Stored q r' b f :=
  ⟨fun x => (h.price x).mono le,
    fun x => (h.hol x).mono (disc_anti rise), h.tile, h.lift⟩

/-! ## Preparing press and joining -/

theorem Route.paper (R : Route d e r e' r')
    (ray : RaySolve d)
    (hf : Freight d e r (p-1) (p+0.60*d.k-1) f) :
    ∃ g, Paper d e' r' (p-d.tickCost) g ∧ EqOn g f (path d e') := by
  obtain ⟨k, v⟩ := R.start.ignite ray hf
  obtain ⟨g, st, S, H, E, U⟩ := R.wrap v.roll v.hush v.loops
  have b := R.paid_copy v.roll v.paid E
  refine ⟨_, ⟨store_looser st ?_ le_rfl, S, H, ?_, fun _ hx => (b hx.1).mono ?_⟩, ?_⟩
  · rlinear (expand := [Day.tickCost]) [R.start.high]
  · intro x hx
    by_contra ne
    obtain ⟨a, b⟩ := U x ne
    exact b (v.early ⟨a, hx⟩)
  · rlinear (expand := [Day.tickCost]) [R.start.high]
  · exact fun _ hx => (E hx.1).symm.trans (v.central ⟨R.sub hx.1, hx.2⟩)

section

omit [Bell.WindowTheory] [Tools]

theorem Markable.mono {μ : Pot} (m : Markable d μ p) (le : q ≤ p) : Markable d μ q := by
  obtain ⟨v, r, h, f, k⟩ := m
  exact ⟨_, _, h, f, fun x hx => ⟨(k x hx).1, (k x hx).2.mono le⟩⟩

theorem Freight.mono (hf : Freight d e r p q f) {u v}
    (lo : u ≤ p) (hi : v ≤ q) : Freight d e r u v f :=
  ⟨hf.toSuits.mono lo, hf.hush, hf.paid.mono hi⟩

end

theorem Route.carry [Silk.Ward] [Silk.Weave] [Drums.RotorTheory]
    (R : Route d e r e' r') (ray : RaySolve d) (press : Imprint d)
    (hp : d.k ≤ p)
    (hf : Freight d e r (p-1) (p+0.60*d.k-1) f) :
    ∃ (μ : Pot) (h : Field4),
      Stored (p-4*d.tickCost) r' d.booth.trueSpace μ ∧ (∀ x, (μ x).2 = 0) ∧
      Suits d e' r' (p-4*d.tickCost-1) h ∧ Prints d μ h ∧
      (Markable d μ (p+0.54*d.k) →
        ∃ g, Parcel d e' r' (p-4*d.tickCost-2) (p+0.54*d.k-2) g ∧
          Accounts d (d.booth.Ice e') (p+0.54*d.k-2) f g h) := by
  obtain ⟨i, t, R₁, R₂⟩ := R.split
  obtain ⟨u, a, b⟩ := exists_between R₂.rise
  have w : Weather d e' u :=
    ⟨R.finish.toSheet, R.finish.ap, R₂.start.width.1.trans a.le, b.le.trans R.finish.width.2⟩
  obtain ⟨g, pg, E⟩ := R₁.paper ray hf
  obtain ⟨k, df⟩ := press.press R₂.start.ap.1 R₂.lt R₂.finish.ap.2 R₂.gap R₂.start.width pg
  obtain ⟨_, _, _, h⟩ := w.trek R₂.start.width.1 a hp pg df (f := f)
    (fun _ hx => E ⟨R₂.sub hx.1, hx.2⟩)
  obtain ⟨μ, j, S, z⟩ := w.stitch R.finish.width b h
    ((hf.restrict R.sub (R₁.rise.le.trans a.le)).mono
      (by rlinear (expand := [Day.tickCost]) [w.high])
      (by rlinear [w.high]))
    (by rlinear (expand := [Day.tickCost]) [w.high])
  exact ⟨_, _, store_looser S le_rfl b.le, z⟩

/-! ## Final ray solve -/

def seams (d : Day) : Set K := {t | Seam d t}

omit [Tools] in
theorem Sheet.seam_window (w : Sheet d) :
    Window d d.booth.period (seams d) where
  period := ⟨1, .one, (one_mul _).symm⟩
  pos := w.bell.period_pos
  active := by
    rintro i ⟨m, hm, rfl⟩ t ⟨j, r, u, g⟩
    exact ⟨j, r, u, (w.bell.opal_period _ _ _ hm).mpr g⟩
  mosaic := by
    rintro t ⟨j, r, u, g⟩ t' h
    have k := High.div h w.pitch.low
    rw [sub_self] at k
    exact ⟨j, r, u, (w.bell.opal_stable _ _ k).mpr g⟩
  narrow := by
    rintro t ⟨j, r, u, g⟩
    exact ⟨_, (w.bell.ring.mp r).1, w.bell.opal_near (by karith) g⟩

omit [Bell.WindowTheory] [Tools] in
theorem Parcel.pulse (h : Parcel d e r p q f) :
    Pulse d e r d.booth.period (seams d) p f :=
  ⟨⟨h.roll.fr, h.loops, h.hush, fun x hx ne => by_contra fun nz => ne (h.support x hx nz)⟩, h.symm⟩

omit [Bell.WindowTheory] in
theorem Pulse.mute_vary (h : Pulse d e r b A p f) (w : Weather d e r)
    (m : Mosaic A) (hx : x ∈ d.booth.Ice e) (ne : label d x ∉ A) : vary d f x = 0 :=
  local_halt (fun _ => locally_vary d) (w.zone.clip x)
    (f := f) (fun _ hy => h.mute _ hy.1 (m.compl ne (w.label_high hy.2)))
    ⟨hx, mem_disc_self⟩

theorem Route.target (R : Route d e r e' r')
    (ray : RaySolve d)
    (hf : Parcel d e r p q f) (le : q ≤ p-1001+d.k) :
    ∃ h g, Suits d e r (p-1001) h ∧ Hush (d.booth.Ice e) r h ∧
      Target d e' r' (p-1001) q g ∧ EqOn (f + vary d h) g (d.booth.Ice e') := by
  obtain ⟨h, c, j⟩ := ray.kill R.start R.start.seam_window hf.pulse
  have su := c.roll.suits c.repeats
  have g : Suits d e r (p-1001) (f+vary d h) :=
    (hf.toSuits.mono (by rlinear)).add ((R.start.vary_suits su).mono (by rlinear))
  obtain ⟨k, st, sym, hole, eq, _⟩ := R.wrap g.roll (hf.hush.add (c.hush.through
    (fun _ => locally_vary d) R.start.zone.toBrim R.start.width.ok.2)) g.loops
  have paid := R.start.reach.audit_vary hf.roll c.roll hf.paid (by
    rw [R.start.fee]
    rlinear (expand := [Width]) [le, R.start.width])
  refine ⟨_, _, su.mono (by rlinear), c.hush,
    ⟨st, sym, hole, ?_, ?_, fun _ hx => R.paid_copy g.roll paid eq hx⟩, eq⟩
  · intro x hx nz
    change label d x ∈ seams d
    by_contra ne
    exact nz (by rw [← eq hx, Pi.add_apply, hf.pulse.mute x (R.sub hx) ne,
      c.mute_vary R.start R.start.seam_window.mosaic (R.sub hx) ne, zero_add])
  · intro x hx
    rw [← eq hx]
    exact j x (R.sub hx)

omit [Bell.WindowTheory] [Tools] in
theorem Target.mono (h : Target d e r p q f) {u v}
    (lo : u ≤ p) (hi : v ≤ q) : Target d e r u v f :=
  { h with stored := store_looser h.stored lo le_rfl
           small := fun x hx => (h.small x hx).mono hi }

/-! ## Repair -/

variable [Silk.Ward] [Silk.Weave] [Drums.RotorTheory]

theorem Route.repair (R : Route d e r e' r') (ray : RaySolve d) (press : Imprint d)
    (hp : d.k ≤ p) (hf : Suits d e r p f)
    (silent : EqOn f 0 (d.booth.Ice e ∩ Foam (1/2)))
    (sea : Paid d (d.booth.Sea e) (p+0.60*d.k) f) :
    ∃ μ, Trade d e' r' p f μ := by
  obtain ⟨i, t, left, right⟩ := R.split
  obtain ⟨v, lt, vt⟩ := exists_between left.rise
  have high := R.start.high
  have rv : Route d e v i t :=
    ⟨⟨R.start.toSheet, R.start.ap, R.start.width.1.trans lt.le, vt.le.trans left.finish.width.2⟩,
      left.finish, left.lt, left.gap, vt⟩
  -- Pre-regularization; passage and stitching.
  obtain ⟨F, a, hF, sa, quiet, aa⟩ := R.start.prepare silent rv.start.width lt hf sea
    (by rlinear [high])
  obtain ⟨μ, b, st, soft, sb, pr, cond⟩ := rv.carry ray press hp hF
  refine ⟨_, store_looser st (by rlinear (expand := [debit, Day.tickCost]) [high]) right.rise.le,
    soft, fun mk => ?_⟩
  -- The response is available; discharge the condition and finish on rays.
  obtain ⟨k, hk, ab⟩ := cond (mk.mono (by rlinear [high]))
  obtain ⟨c, g, sc, z, T, eq⟩ := right.target ray hk (by rlinear (expand := [Day.tickCost]) [high])
  have cut : p-debit d ≤ p-4*d.tickCost-2-1001 :=
    by rlinear (expand := [Day.tickCost, debit]) [high]
  have error : p+0.50*d.k ≤ p+0.54*d.k-2 := by rlinear [high]
  have sa' := (sa.restrict left.sub vt.le).mono
    (show p-debit d ≤ p-1 by rlinear (expand := [debit]) [high])
  have sum := sa'.add (sb.mono (by rlinear [cut]))
  refine ⟨_, _, (sum.add (sc.mono cut)).restrict right.sub right.rise.le,
    ?_, T.mono cut error, ?_⟩
  · refine pr.congr (left.finish.foam Weather.half_in).toBrim
      (fun _ hz => ⟨ice_wall hz, foam_wall hz Weather.half_in.1⟩) (fun x hx => ?_)
    have slot := pocket_slot left.finish.width.lt (foam_pocket Weather.half_in.2 hx)
    rw [Pi.add_apply, Pi.add_apply, quiet ⟨left.sub hx.1, hx.2⟩, Pi.zero_apply, zero_add,
      z.here hx.1 slot, add_zero]
  · have K := left.finish.reach
    have acc := ((aa.crop left.sub).mono (by rlinear [high])).trans ab K sa'.roll sb.roll
    intro x hx
    rw [K.vary_add sum.roll sc.roll (right.sub hx), ← eq hx, Pi.add_apply, Pi.add_apply,
      ← add_assoc, add_sub_add_right_eq_sub]
    exact (acc.mono error).error _ (right.sub hx)

theorem Sheet.agency (w : Sheet d) (agent : Agent d) (ray : RaySolve d)
    (press : Imprint d) : Agency d where
  toAgent := agent
  repair := by
    intro i j u v p f lo lt hi gap bot rise top hp hf zi small
    have R : Route d i u j v :=
      ⟨⟨w, ⟨lo, lt.le.trans hi⟩, bot, rise.le.trans top⟩,
        ⟨w, ⟨lo.trans lt.le, hi⟩, bot.trans rise.le, top⟩, lt, gap, rise⟩
    exact R.repair ray press hp hf (fun _ h => zi _ h.1 h.2) (fun _ h => small _ h)

end SlabFG
end

/-!
# Coframes along pencils and final ray solves
-/

section
namespace SlabFG

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

namespace Ray
open scoped TensorLinear
open Cal EE.Spot WAction

/-! ## A reference coframe in ruling coordinates -/

def timePart : Sq 4 K := Matrix.vecMulVec dt dt

def tag (y : KV 4) : KV 4 := (y 0) • dt - inward y

def shelf (y : KV 4) : Sq 4 K :=
  (srad y)⁻¹ • (1 - timePart - Matrix.vecMulVec (inward y) (inward y))

def face (y : KV 4) : Sq 4 K := timePart + shelf y

def flap (y : KV 4) : Sq 4 K := timePart + srad y • ((1 : Sq 4 K) - timePart)

variable {y : KV 4}

theorem radial_expr :
    inward = (fun y => (srad y)⁻¹ • (y 0 • dt - y)) := by
  funext x i
  fin_cases i
  · change -(0:K) = _ * (x 0 * 1 - x 0)
    simp
  · change - (_ * x 1) = _ * (x 0 * 0 - x 1)
    simp
  · change - (_ * x 2) = _ * (x 0 * 0 - x 2)
    simp
  · change - (_ * x 3) = _ * (x 0 * 0 - x 3)
    simp

variable [Tools]

theorem norm_dt : dt ⬝ᵥ dt = 1 := dt_dotProduct _

theorem orth (y : KV 4) : dt ⬝ᵥ inward y = 0 :=
  (dt_dotProduct _).trans (neg_zero : -(0:K) = 0)

theorem shelf_down (e : ExactPrice 0 (srad y)) : shelf y *ᵥ inward y = 0 := by
  tensor_linear unfolding [shelf, timePart] [orth y, inward_dot e]

theorem face_down (e : ExactPrice 0 (srad y)) : face y *ᵥ inward y = 0 := by
  tensor_linear unfolding [face, timePart] [orth y, shelf_down e]

theorem face_flap (e : ExactPrice 0 (srad y)) :
    face y * flap y = 1 - Matrix.vecMulVec (inward y) (inward y) := by
  tensor_linear unfolding [face, shelf, flap, timePart]
    [norm_dt, orth y, inv_mul_cancel₀ e.ne_zero]

omit [Tools] in
theorem time_d (y v : KV 4) : HasDifZ (fun y => y 0 • dt) y v (v 0 • dt) := by
  simpa using (((HasDifZ.id (x := y) (v := v)).apply 0).smul (.const dt))

theorem dif_inward (e : ExactPrice 0 (srad y)) (v : KV 4) :
    HasDifZ inward y v (-(shelf y *ᵥ v)) := by
  have z : HasDifZ srad y v (0 - inward y ⬝ᵥ v) := by
    simpa only [z, sub_sub_cancel] using
      (HasDifZ.const (K.pi/2)).sub (hasDifZ_z e v)
  rw [radial_expr]
  convert (z.inv e.ne_zero).smul ((time_d y v).sub .id) using 1
  rw [div_eq_mul_inv, ← inv_pow]
  tensor_linear unfolding [shelf, timePart]
    [dt_dotProduct v, congrFun radial_expr y]

theorem hol_inward (e : ExactPrice 0 (srad y)) : HolAt inward y :=
  (show HolAt dr y from ⟨_, hol_dr e.low⟩).neg

theorem hol_tag (e : ExactPrice 0 (srad y)) : HolAt tag y :=
  ((HolAt.id.apply 0).smul (.const _)).sub (hol_inward e)

theorem dif_tag (e : ExactPrice 0 (srad y)) (v : KV 4) :
    difZ tag y v = face y *ᵥ v := by
  unfold tag
  rw [((time_d y v).sub (dif_inward e v)).difZ]
  tensor_linear unfolding [face, timePart] [dt_dotProduct v]

variable {d : Day} {c : Lace} {s m : Set (KV 4)}

omit [Tools] in
theorem fr_one : Fringe (c.pad s) 0 (fun _ => (1 : Sq 4 K)) :=
  .const .one

theorem fr_time : Fringe (c.pad s) 0 (fun _ => timePart) :=
  ((Fringe.const price_dt).vecMulVec (.const price_dt)).zleft

theorem fr_radius (b : Brim c s) : Fringe (c.pad s) 0 srad :=
  ((Fringe.const (show Price 0 (K.pi/2) by zprice [])).sub b.fr_z).congr
    (fun _ _ => sub_sub_cancel ..)

theorem fr_face (b : Brim c s) : Fringe (c.pad s) 0 face := by
  have r := (fr_radius b).inv (fun _ hx => (b.exact hx).low)
  rw [neg_zero] at r
  exact fr_time.add (r.smul ((fr_one.sub fr_time).sub
    (b.fr_inward.vecMulVec b.fr_inward).zleft)).zleft

theorem fr_flap (b : Brim c s) : Fringe (c.pad s) 0 flap :=
  fr_time.add ((fr_radius b).smul (fr_one.sub fr_time)).zleft

/-! ## Constructing an invariant coframe

Use the differential of the tag in ruling coordinates, augmented
by the differential of a clock times the inward vector. The former
carries three independent components and the latter carries the fourth.
-/

structure Road (d : Day) (c : Lace) (s m : Set (KV 4)) (l L : Vec)
    extends Laneway d c s m L where
  fr_l : Fringe (c.pad s) 0 l
  fr_L : Fringe (c.pad s) 0 L
  fr_J : Fringe (c.pad s) 0 (Jac Q)
  fr_R : Fringe (c.pad t) 0 (Jac P)
  right ⦃x : KV 4⦄ : x ∈ s → Jac Q x * Jac P (Q x) = 1
  base ⦃x : KV 4⦄ : x ∈ s → RayAt d.g l L (expansion d.g l) x

namespace Road

variable {l L : Vec} (w : Road d c s m l L) {x : KV 4}

def u (x : KV 4) := tag (w.Q x)
def v (x : KV 4) := inward (w.Q x)

omit [Tools] in
theorem radius (hx : x ∈ s) : ExactPrice 0 (srad (w.Q x)) :=
  w.zone.exact (w.recv.maps hx)

theorem nice_u (hx : x ∈ s) : niceV w.u x :=
  niceV_zoom.mpr ((hol_tag (w.radius hx)).comp (w.hq hx))

theorem fr_v : Fringe (c.pad s) 0 w.v :=
  w.zone.fr_inward.comp w.recv

theorem nice_v (hx : x ∈ s) : niceV w.v x :=
  niceV_zoom.mpr (w.fr_v.holAt w.reach.cozy hx)

theorem jac_u (hx : x ∈ s) : Jac w.u x = face (w.Q x) * Jac w.Q x := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jac_eq (w.nice_u hx)]
  unfold u
  rw [(hol_tag (w.radius hx)).difZ_comp (w.hq hx), dif_tag (w.radius hx),
    ← jac_eq (niceV_zoom.mpr (w.hq hx)), Matrix.mulVec_mulVec]

theorem stationary_u (hx : x ∈ s) : Jac w.u x *ᵥ L x = 0 := by
  rw [w.jac_u hx, ← Matrix.mulVec_mulVec, jac_eq (niceV_zoom.mpr (w.hq hx)),
    w.push hx, Matrix.mulVec_smul, face_down (w.radius hx), smul_zero]

theorem stationary_v (hx : x ∈ s) : Jac w.v x *ᵥ L x = 0 := by
  rw [jac_eq (w.nice_v hx)]
  unfold v
  rw [(hol_inward (w.radius hx)).difZ_comp (w.hq hx), w.push hx,
    (dif_inward (w.radius hx) _).difZ, Matrix.mulVec_smul, shelf_down (w.radius hx),
    smul_zero, neg_zero]

def basis (x : KV 4) : Sq 4 K :=
  Jac w.P (w.Q x) * flap (w.Q x)

theorem jac_u_basis (hx : x ∈ s) :
    Jac w.u x * w.basis x = 1 - Matrix.vecMulVec (w.v x) (w.v x) := by
  rw [w.jac_u hx, basis, mul_assoc, ← mul_assoc (Jac w.Q x), w.right hx, one_mul]
  exact face_flap (w.radius hx)

theorem fringe_u : Fringe (c.pad s) 0 (Jac w.u) :=
  (((fr_face w.zone.toBrim).comp w.recv).matMul w.fr_J).zleft.congr
    (fun _ hx => (w.jac_u hx).symm)

theorem fr_basis : Fringe (c.pad s) 0 w.basis :=
  ((w.fr_R.comp w.recv).matMul ((fr_flap w.zone.toBrim).comp w.recv)).zleft

def dual (a : Tone) (x : KV 4) : Sq 4 K :=
  (1 - Matrix.vecMulVec (L x) (dz K a x)) * w.basis x +
    Matrix.vecMulVec (L x) (w.v x)

theorem pair (hx : x ∈ s) (a : Tone) (clk : drive L a x = 1) :
    coframe w.u w.v a x * w.dual a x = 1 := by
  rw [drive_dz] at clk
  tensor_linear unfolding [coframe, dual]
    [w.jac_u_basis hx, w.stationary_u hx, clk]

include w in
theorem frame : Nonempty (Framed d c s m l L) := by
  obtain ⟨a, ha, _, clk, _⟩ := w.timed_drive.fromRoot (.const .one)
  rw [sub_zero] at ha
  have b := w.reach.toBrim
  have c₀ : -c.c ≤ 0 := neg_nonpos.mpr (c_pos b)
  have p := fr_dz b ha
  rw [zero_sub] at p
  have N : Fringe (c.pad s) (-c.c) (coframe w.u w.v a) :=
    (w.fringe_u.mono c₀).add (w.fr_v.vecMulVec p).zleft
  have G : Fringe (c.pad s) (-c.c) (w.dual a) :=
    (((fr_one.mono c₀).sub (w.fr_L.vecMulVec p).zleft).matMul w.fr_basis).zright.add
      ((w.fr_L.vecMulVec w.fr_v).zleft.mono c₀)
  refine ⟨⟨w.toLaneway, _, w.fr_l, w.fr_L, N, G.congr (fun _ hx =>
    (Matrix.inv_eq_right_inv (w.pair hx a (clk hx))).symm), ?_⟩⟩
  intro x hx
  have s := w.base hx
  refine ⟨s, niceM_zoom.mpr (N.holAt b.cozy hx), ?_, ?_⟩
  · have d := congrArg Matrix.det (w.pair hx a (clk hx))
    rw [Matrix.det_mul, Matrix.det_one] at d
    exact left_ne_zero_of_mul_eq_one d
  · exact steady_coframe s.ray (w.nice_u hx) (w.nice_v hx)
      (nice_zoom.mpr (ha.holAt b.cozy hx))
      ((b.evs hx).mono fun _ hy => w.stationary_u hy) (w.stationary_v hx)
      ((b.evs hx).mono fun _ hy => clk hy)

end Road

/-! ## On a pencil window -/

def stage (s : Set (KV 4)) (q : Tone) (M : Set K) : Set (KV 4) :=
  s ∩ q ⁻¹' M

def quiet (c : Lace) (s : Set (KV 4)) (q : Tone) (M A : Set K) :=
  stage s q M ∩ {x | High c.r (z x) ∨ q x ∉ A}

structure Site (d : Day) (c : Lace) (s : Set (KV 4)) (M : Set K) : Prop
    extends Reach d c s where
  zone : Zone c s
  cord : c.u = 0
  round : Porch.Round s
  mosaic : Mosaic M
  close : ∀ ξ ∈ M, d.booth.Close d.ret ξ

namespace Site

variable {M A : Set K} {x : KV 4}
variable (w : Site d c s M) (t : Tilt) (i : Bool)
include w

local notation "pen" => d.fleet.pen t
local notation "P" => Pencil.P pen i
local notation "Q" => Pencil.Q pen i
local notation "phase" => Pencil.q pen i
local notation "grad" => Pencil.dq pen i
local notation "L" => Pencil.ray pen d.g i
local notation "S" => stage s (Pencil.q pen i) M
local notation "R" => stage s (fun x => x 0) M

omit [Tools] in
theorem cr : σG/2 ≤ c.r := le_trans (by rlinear) w.rate

theorem domain : s ⊆ d.booth.Dom d.ret := w.sub.trans w.dom

theorem chart : Porch.Chart d.booth pen i d.ret :=
  w.ground.report.chart t i

theorem skin : Porch.Skin d.booth d.g d.fleet (c.mesh s) := by
  have k := w.ground.report.cord c.c w.cr w.round w.domain
  rw [← Lace.mesh_cord] at k
  have e : Lace.cord c.r c.c = c := by
    unfold Lace.cord
    rw [← w.cord]
  rwa [e] at k

theorem texture : Porch.Texture d.g pen i (c.mesh s) :=
  w.skin.texture t i

theorem ray (hx : x ∈ S) : Porch.Ray d.booth d.g pen i x :=
  w.ground.report.ray (w.domain hx.1) (w.close _ hx.2)

theorem disc (h : c.Near x y) : High 0 (phase y - phase x) :=
  (High.apply ((w.chart t i).discQ x w.cr h.high) 0).mono w.fit.r0

theorem stage_reach : Reach d c S :=
  w.toReach.crop {
    fit := w.fit
    exact := fun _ hx => w.exact hx.1
    cl := fun _ _ hx n => ⟨w.cl hx.1 n, w.mosaic hx.2 (w.disc t i n)⟩
  } inter_subset_left

omit [Tools] in
theorem ruling : Zone c R where
  fit := w.fit
  exact := fun _ hx => w.exact hx.1
  cl := fun _ _ hx n => ⟨w.cl hx.1 n, w.mosaic hx.2 ((n.high.apply 0).mono w.fit.r0)⟩
  contract := fun x a hx ha => ⟨w.zone.contract hx.1 ha, show contract a x 0 ∈ M by
    rw [contract, set_time]
    exact hx.2⟩

theorem recv : (c.pad S).Map (c.pad R) Q :=
  ((w.texture t i).Q.mono_left (Lace.pad_set inter_subset_left)).cut
    (fun _ hx => hx.2)

theorem label (hx : x ∈ R) : phase (P x) = x 0 :=
  congrFun ((w.chart t i).QP x (w.domain hx.1)) 0

theorem send : (c.pad R).Map (c.pad S) P :=
  ((w.texture t i).P.mono_left (Lace.pad_set inter_subset_left)).cut
    (fun _ hx => show phase (P _) ∈ M by rw [w.label t i hx]; exact hx.2)

theorem zq (hx : x ∈ S) : z (Q x) = z x :=
  congrArg (K.pi/2 - ·) ((w.chart t i).Q_rad x (w.domain hx.1))

theorem zp (hx : x ∈ R) : z (P x) = z x :=
  congrArg (K.pi/2 - ·) ((w.chart t i).P_rad x (w.domain hx.1))

theorem mute (a : Mosaic A) : Brim c (quiet c s phase M A) where
  fit := w.fit
  exact := fun _ hx => w.exact hx.1.1
  cl := fun _ _ hx n => ⟨(w.stage_reach t i).cl hx.1 n,
    hx.2.imp (n.share w.fit.u0 w.fit.rc) (fun k => a.compl k (w.disc t i n))⟩

theorem stable (hx : x ∈ quiet c s phase M A) {a : K} (ha : a ∈ Icc 0 1) :
    P (contract a (Q x)) ∈ quiet c s phase M A := by
  have hy := (w.recv t i).maps hx.1
  have hy' := w.ruling.contract hy ha
  refine ⟨(w.send t i).maps hy', hx.2.imp (fun h => ?_) (fun h => ?_)⟩
  · rw [w.zp t i hy', w.ruling.z_contract hy ha, w.zq t i hx.1]
    zprice [h, price_t ha]
  · rw [w.label t i hy', contract, set_time]
    exact h

theorem hol (hx : x ∈ S) : HolAt Q x := by
  have b := (w.stage_reach t i).cozy
  refine ⟨c.c, fun _ a p => ?_⟩
  exact ((w.recv t i).path (b.path hx a (p.mono_right (b.disc hx)))).plot.1

theorem rayAt (hx : x ∈ S) : RayAt d.g grad L (expansion d.g grad) x where
  metric := w.isMetricAt (w.sub hx.1)
  form := niceV_zoom.mpr ((w.texture t i).dq.holAt w.cozy hx.1)
  ray := niceV_zoom.mpr ((w.texture t i).k.holAt w.cozy hx.1)
  closed := ((w.stage_reach t i).evs hx).mono fun _ hy =>
    D_comm (nice_zoom.mpr ((w.hol t i hy).apply 0))
  dual := ((w.stage_reach t i).evs hx).mono fun _ hy => by
    rw [Pencil.ray, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (w.metric (w.sub hy.1)).isUnit_det, Matrix.one_mulVec]
  null := ((w.stage_reach t i).evs hx).mono fun _ hy => (w.ray t i hy).null
  theta := .rfl

theorem wired (a : Mosaic A) :
    Nonempty (Wired d c S (quiet c s phase M A) grad L) := by
  have sub : c.pad S ≤ c.pad s := Lace.pad_set inter_subset_left
  have k := w.texture t i
  have b : Road d c S (quiet c s phase M A) grad L := {
    reach := w.stage_reach t i
    mute := w.mute t i a
    sub := inter_subset_left
    t := R
    zone := w.ruling
    «P» := P
    «Q» := Q
    send := w.send t i
    recv := w.recv t i
    pq := fun _ hx => (w.chart t i).PQ _ (w.domain hx.1)
    qp := fun _ hx => (w.chart t i).QP _ (w.domain hx.1)
    zq := fun _ => w.zq t i
    stable := fun _ _ hx => w.stable t i hx
    speed := fun x => -Pencil.speed pen d.g i x
    fr := (k.speed.restrict sub).neg
    low := fun _ hx => (w.ray t i hx).speed.low.neg
    hq := fun _ => w.hol t i
    push := fun _ hx => by rw [(w.ray t i hx).Q, inward, neg_smul_neg]
    fr_l := k.dq.restrict sub
    fr_L := k.k.restrict sub
    fr_J := k.dQ.restrict sub
    fr_R := k.dP.restrict (Lace.pad_set inter_subset_left)
    right := fun _ hx => mul_eq_one_comm.mp ((w.chart t i).jacL _ (w.domain hx.1))
    base := fun _ => w.rayAt t i
  }
  obtain ⟨f⟩ := b.frame
  exact ⟨⟨f, fun _ hx hz => ⟨hx, .inl (hz.mono w.fit.rc)⟩⟩⟩

theorem normal :
    ∃ T, Fringe (c.pad S) 0 T ∧ ∀ x ∈ S, grad x ⬝ᵥ T x = 1 := by
  have sub : c.pad S ≤ c.pad s := Lace.pad_set inter_subset_left
  have h := ((((w.texture t i).dq.dot w.skin.T).zleft.restrict sub).inv
    (fun _ hx => (w.ray t i hx).T.low))
  rw [neg_zero] at h
  refine ⟨_, (h.smul (w.skin.T.restrict sub)).zleft, fun x hx => ?_⟩
  rw [dotProduct_smul]
  exact inv_mul_cancel₀ (w.ray t i hx).T.ne_zero

end Site
end Ray

/-! ## Standard sites -/

def Pane (d : Day) (j : K) := {ξ | d.booth.Opal j 0.6 ξ}

def Porous (d : Day) := {ξ | ∃ j, IntK j ∧ ξ ∈ Pane d j}

variable {d : Day} {e j : K}

theorem ice_round : Porch.Round (d.booth.Ice e) := by
  intro x y hx eq
  simpa only [Ticks.Ice, mem_union, Yard, YardAt, mem_ofPred, Ticks.Lane, z, eq] using hx

theorem round_plus {s : Set (KV 4)} (h : Porch.Round s) (a : ℝ) :
    Porch.Round (s ∩ plus a) := by
  rintro x y ⟨hx, p⟩ eq
  exact ⟨h hx eq, by simpa only [plus, mem_ofPred, z, eq] using p⟩

theorem day_plus {x : KV 4} (hx : 0 ≤ z x) (a : ℝ) : x ∈ plus a :=
  hx.lt_or_eq.imp id (fun (e : 0 = z x) => e ▸ High.zero)

variable [Bell.WindowTheory]

namespace Sheet
variable (h : Sheet d)
include h

theorem pane : Mosaic (Pane d j) :=
  fun _ m _ n => (h.bell.opal_stable _ _
    (sub_zero (0:ℝ) ▸ High.div n h.pitch.low)).mpr m

theorem porous : Mosaic (Porous d) := by
  rintro _ ⟨j, u, m⟩ _ n; exact ⟨j, u, h.pane m n⟩

theorem closed (ξ : K) (m : ξ ∈ Porous d) : d.booth.Close d.ret ξ := by
  obtain ⟨j, hj, m⟩ := m
  exact h.bell.close hj (h.bell.opal_near (d' := 1) (by karith) m)
    (by karith [h.ground.mem.2])

variable [Tools]

theorem site (he : e ∈ Icc d.ret 1) (hj : IntK j) :
    Ray.Site d fine (d.booth.Ice e ∩ plus fine.c) (Pane d j) := by
  have r := h.fine_reach he
  have z : Zone fine (d.booth.Ice e) := {
    toBrim := r.toBrim
    contract := (h.zone_ice he (show 0 ∈ Icc 0 wallFee from ⟨le_rfl, by rlinear (expand := [wallFee])⟩)).contract }
  exact {
    toReach := r.crop (z.plus le_rfl).toBrim inter_subset_left
    zone := z.plus le_rfl
    cord := rfl
    round := round_plus ice_round _
    mosaic := h.pane
    close := fun _ m => h.closed _ ⟨_, hj, m⟩ }

end Sheet

variable [Tools]

theorem Weather.site {r : ℝ} (w : Weather d e r) :
    Ray.Site d (wall r) (d.booth.Ice e) (Porous d) :=
  ⟨w.reach, w.zone, rfl, ice_round, w.porous, w.closed⟩

theorem Sheet.agent (h : Sheet d) : Agent d where
  cut he lo lt hi gap hr :=
    Weather.cut ⟨h, he, hr⟩ (by karith [lo]) lt (by karith [hi]) gap
  immune := by
    intro e j t i x a he hj hx hz hol v tangent
    have r := h.site he hj
    obtain ⟨f⟩ := r.wired t i h.porous
    exact (r.rayAt t i ⟨⟨hx.1, .inl hz⟩, hx.2⟩).immune
      (f.nice_omega ⟨⟨hx.1, .inl hz⟩, hx.2⟩) (Cal.nice_zoom.mpr hol) tangent
  flux := by
    intro e j t i k p q he hj fr sym jet ker small x hx hz
    have r := h.site he hj
    obtain ⟨f⟩ := r.wired t i h.porous
    obtain ⟨T, ht, E⟩ := r.normal t i
    have sub : Ray.stage (d.booth.Ice e ∩ plus fine.c) ((d.fleet.pen t).q i) (Pane d j) ⊆
        Strip d e t i j := fun _ m => ⟨m.1.1, m.2⟩
    have b := f.flux (fun _ m => m.1.2) ht E (fr.restrict (Lace.pad_le_disc le_rfl sub))
      (fun _ m => sym _ (sub m)) (fun _ m => jet _ (sub m))
      (fun _ m => ker _ (sub m)) (fun _ m => small _ (sub m))
    exact (b.price ⟨⟨hx.1, day_plus hz _⟩, hx.2⟩).mono (by
      change _ ≤ q-35*fineRate
      rlinear (expand := [fineRate, debit]) [h.high])
  vary_suits he hr := Weather.vary_suits ⟨h, he, hr⟩
  no_fuzz _ _ g := g.no_fuzz
  drain_vary he fr sym _ := h.fine_drain_vary he fr sym

/-! ## Periodization in narrow windows

There is room between window centers to choose a deck shift that
puts a phase in a period box. We interpose the integer index of
the center, so the choice is stable without endpoint conventions.
-/

def dial (d : Day) (ξ : K) := (ξ - d.booth.start)/d.booth.step

def indexOfPhase (d : Day) (ξ : K) := (exists_nearest (dial d ξ)).choose

def checker (d : Day) (ξ : K) := d.booth.window (indexOfPhase d ξ) ξ

def tally (d : Day) (b : K) := b / d.booth.step

def ratio (r j : K) := (j + 1/2) / r - 1/2
def chunk (r j : K) := (exists_nearest (ratio r j)).choose

def slip (d : Day) (b ξ : K) := -(chunk (tally d b) (indexOfPhase d ξ) * b)

variable {ξ ξ' b i : K}

section
omit [Bell.WindowTheory] [Tools]

theorem nearestDial (d : Day) (ξ : K) : Nearest (dial d ξ) (indexOfPhase d ξ) :=
  (exists_nearest _).choose_spec

theorem nearestChunk (r j : K) : Nearest (ratio r j) (chunk r j) :=
  (exists_nearest _).choose_spec

theorem chunkStrict {r : K} (hr : IntK r) (pos : 0 < r) (hj : IntK j) :
    |ratio r j - chunk r j| < 1/2 := by
  have hk := nearestChunk r j
  have no {a : K} (h : IntK a) (e : a = j+1/2) : False := by
    karith [e, hj.add_one_le h (by karith [e])]
  obtain ⟨l, h⟩ := abs_le.mp hk.abs
  rw [abs_lt]
  refine ⟨l.lt_of_ne (fun e => no (hk.int.mul hr) ?_),
    h.lt_of_ne (fun e => no ((hk.int.add .one).mul hr) ?_)⟩
  all_goals
    unfold ratio at e
    karith [e * r, div_mul_cancel₀ (j+1/2) pos.ne']

theorem chunkLoop {r : K} (hr : IntK r) (pos : 0 < r) (hj : IntK j) (hi : IntK i) :
    chunk r (j+i*r) = chunk r j + i := by
  apply (nearestChunk ..).eq ((nearestChunk ..).int.add hi)
  rw [show ratio r (j+i*r) = ratio r j + i by
    unfold ratio
    rw [add_right_comm j, add_div, mul_div_cancel_right₀ _ pos.ne']
    karith, add_sub_add_right_eq_sub]
  exact chunkStrict hr pos hj

theorem liftChunk {r : K} (hr : IntK r) (pos : 0 < r) :
    LiftsOn (chunk r) {j | IntK j} :=
  liftsOn_of_nearest (p := ratio r)
    (((LiftsOn.id.add (.const _)).div (.const _) (fun _ _ => pos.ne')).sub (.const _))
    (LiftsOn.id.snd.congr fun _ m =>
      m.2.eq ((nearestChunk ..).int) (chunkStrict hr pos m.1))

theorem slip_slide (d : Day) (b ξ : K) : Slides b (slip d b ξ) :=
  .neg ⟨_, (nearestChunk ..).int, rfl⟩

end

namespace Sheet
omit [Tools]
variable (h : Sheet d)
include h

theorem tick_pos : 0 < d.booth.step := by karith [h.bell.step_mem.1]

theorem phase_strict (m : |ξ - d.booth.center j| ≤ 1) :
    |dial d ξ - j| < 1/2 := by
  rw [dial, div_sub' h.tick_pos.ne', abs_div, abs_of_pos h.tick_pos,
    sub_sub, mul_comm d.booth.step]
  exact (div_lt_iff₀ h.tick_pos).mpr
    (lt_of_le_of_lt m (by karith [h.bell.step_mem.1]))

theorem phase_eq (hj : IntK j) (m : |ξ - d.booth.center j| ≤ 1) :
    indexOfPhase d ξ = j :=
  (nearestDial ..).eq hj (h.phase_strict m)

theorem phase_loc (hj : IntK j) {a : K} (ha : a ≤ 1)
    (m : d.booth.Near j a ξ) :
    |ξ - d.booth.center (indexOfPhase d ξ)| ≤ a*d.booth.pitch := by
  obtain ⟨i, hi, m⟩ := m
  rw [sub_sub, ← h.bell.center_period] at m
  rw [h.phase_eq (hj.add (hi.mul h.bell.beats_int)) (m.trans
    (by karith [ha * h.good.ticks.pitch_pos, h.good.ticks.pitch_le]))]
  exact m

theorem porous_loc (m : ξ ∈ Porous d) :
    |ξ - d.booth.center (indexOfPhase d ξ)| ≤ 0.1 := by
  obtain ⟨j, hj, m⟩ := m
  exact (h.phase_loc hj le_rfl (h.bell.opal_near (by karith) m)).trans
    (by karith [h.good.ticks.pitch_le])

theorem porous_strict (m : ξ ∈ Porous d) :
    |dial d ξ - indexOfPhase d ξ| < 1/2 :=
  h.phase_strict ((h.porous_loc m).trans (by karith))

theorem slip_disc (b : K) (m : ξ ∈ Porous d) (n : High 0 (ξ' - ξ)) :
    slip d b ξ' = slip d b ξ := by
  obtain ⟨l, r⟩ := abs_le.mp (h.porous_loc m)
  have k : Low 0 (1/2 : K) := by zprice []
  have a := n.abs_lt k
  rw [abs_of_pos (by karith : (0:K) < 1/2)] at a
  rw [slip, h.phase_eq (nearestDial d ξ).int
    (abs_le.mpr ⟨by karith [l, (abs_lt.mp a).1], by karith [r, (abs_lt.mp a).2]⟩)]
  rfl

theorem lift_dial : Lifts (dial d) :=
  (LiftsOn.id.sub (.const _)).div (.const _) (fun _ _ => h.tick_pos.ne')

theorem lift_index : LiftsOn (indexOfPhase d) (Porous d) :=
  liftsOn_of_nearest (h.lift_dial.mono (subset_univ _)) <|
    LiftsOn.id.snd.congr fun _ m => m.2.eq (nearestDial ..).int (h.porous_strict m.1)

theorem window_off (hj : IntK j) (m : ξ ∉ Porous d) :
    d.booth.window j ξ = 0 :=
  by_contra fun ne => m ⟨_, hj, h.bell.opal (h.bell.near_mono (by karith) (h.bell.window_out ne))⟩

theorem checker_off (m : ξ ∉ Porous d) : checker d ξ = 0 :=
  h.window_off (nearestDial ..).int m

theorem lift_checker : Lifts (checker d) := by
  refine liftsOn_of_nearest h.lift_dial <| (h.bell.window_lifts.comp
    (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ _ => trivial)).congr ?_
  rintro ⟨ξ, j⟩ ⟨_, n⟩
  change Nearest (dial d ξ) j at n
  change d.booth.window j ξ = checker d ξ
  by_cases m : ξ ∈ Porous d
  · rw [checker, n.eq (nearestDial ..).int (h.porous_strict m)]
  · rw [h.checker_off m, h.window_off n.int m]

theorem porous_slide (hb : Slides d.booth.period b) (m : ξ ∈ Porous d) :
    ξ+b ∈ Porous d := by
  obtain ⟨j, hj, m⟩ := m
  obtain ⟨i, hi, rfl⟩ := hb
  exact ⟨j, hj, (h.bell.opal_period _ _ _ hi).mpr m⟩

end Sheet

def sendBack (d : Day) (b : K) (x : KV 4) :=
  shiftT (slip d b (label d x)) x

open Classical in
def broadcast (d : Day) (b : K) (A : Set K) (k : Field4) (x : KV 4) : Sq 4 K :=
  if label d x ∈ A then k (sendBack d b x) else 0

def air (d : Day) (e : K) :=
  Ray.stage (d.booth.Ice e) (label d) (Porous d)

def silent (d : Day) (e : K) (r : ℝ) (A : Set K) :=
  Ray.quiet (wall r) (d.booth.Ice e) (label d) (Porous d) A

abbrev AirWire {B : Type} [Zero B] [Prices B] [Arcs B] {R : Type} [Reps B R]
    (d : Day) (e : K) (r : ℝ) (A : Set K) (p : ℝ) (f : KV 4 → B) :=
  Ray.Wire (wall r) (air d e) (silent d e r A) p f

structure Radio (d : Day) (e : K) (r : ℝ) (b : K) (A : Set K) : Prop
    extends Weather d e r, Window d b A

variable {A : Set K} {x : KV 4} {r p : ℝ} {k : Field4} {a : K}

namespace Radio

variable (w : Radio d e r b A)
include w

section
omit [Tools]

theorem tally_int : IntK (tally d b) := by
  obtain ⟨j, hj, E⟩ := w.period
  have h := hj.mul w.bell.beats_int
  have k := w.tick_pos
  rw [tally, E, ←w.bell.step_beats, mul_comm d.booth.step, ← mul_assoc,
    mul_div_cancel_right₀ _ k.ne']
  exact h

theorem tally_pos : 0 < tally d b :=
  div_pos w.toWindow.pos w.tick_pos

theorem lift_slip : LiftsOn (slip d b) (Porous d) :=
  (((liftChunk w.tally_int w.tally_pos).comp w.lift_index
    (fun _ _ => (nearestDial ..).int)).mul (.const _)).neg

theorem slip_loop (ha : Slides b a) (m : ξ ∈ Porous d) :
    slip d b (ξ+a) = slip d b ξ - a := by
  obtain ⟨j, hj, rfl⟩ := ha
  have h : indexOfPhase d (ξ+j*b) = indexOfPhase d ξ + j*tally d b := by
    apply (nearestDial ..).eq ((nearestDial ..).int.add (hj.mul w.tally_int))
    rw [dial, tally, add_sub_right_comm, add_div, mul_div_assoc, add_sub_add_right_eq_sub]
    exact w.porous_strict m
  unfold slip
  rw [h, chunkLoop w.tally_int w.tally_pos (nearestDial ..).int hj]
  karith

theorem sub (m : ξ ∈ A) : ξ ∈ Porous d := by
  obtain ⟨j, hj, m⟩ := w.narrow _ m
  exact ⟨j, hj, w.bell.opal (w.bell.near_mono (by karith) m)⟩

theorem check (m : ξ ∈ A) : checker d ξ = 1 := by
  obtain ⟨j, hj, m⟩ := w.narrow _ m
  apply w.bell.window_in
  refine ⟨_, .zero, ?_⟩
  rw [zero_mul, sub_zero]
  exact (w.phase_loc hj (by karith) m).trans (by karith [w.good.ticks.pitch_pos])

omit [Bell.WindowTheory] in
theorem label_loop (ha : Slides b a) (x : KV 4) :
    label d (shiftT a x) = label d x + a := by
  obtain ⟨_, hi, rfl⟩ := w.period.trans ha
  exact w.label_period hi x

omit [Bell.WindowTheory] in
theorem label_mem (ha : Slides b a) (x : KV 4) :
    label d (shiftT a x) ∈ A ↔ label d x ∈ A := by
  rw [w.label_loop ha]
  exact ⟨fun m => add_neg_cancel_right (label d x) a ▸ w.active _ ha.neg _ m,
    w.active _ ha _⟩

theorem send_loop (ha : Slides b a) (m : label d x ∈ A) :
    sendBack d b (shiftT a x) = sendBack d b x := by
  rw [sendBack, w.label_loop ha, w.slip_loop ha (w.sub m), Sheet.shift_cancel, sendBack]

theorem air_back : MapsTo (sendBack d b) (air d e) (air d e) := by
  rintro x ⟨hx, m⟩
  refine ⟨hx, show label d (shiftT _ x) ∈ Porous d from ?_⟩
  rw [w.label_loop (slip_slide ..)]
  exact w.porous_slide (w.period.trans (slip_slide ..)) m

omit w [Bell.WindowTheory] in
theorem off (m : label d x ∉ A) : broadcast d b A k x = 0 := by
  rw [broadcast, ite_eq_right m]

theorem loop (k : Field4) : Repeat b (d.booth.Ice e) (broadcast d b A k) := by
  intro a ha x hx
  by_cases m : label d x ∈ A
  · rw [Function.comp_apply, broadcast, broadcast, ite_eq_left ((w.label_mem ha x).mpr m),
      ite_eq_left m, w.send_loop ha m]
  · exact (off (fun n => m ((w.label_mem ha x).mp n))).trans (off m).symm

theorem on_air (h : AirWire d e r A p k) (hx : x ∈ air d e) :
    broadcast d b A k x = k (sendBack d b x) := by
  by_cases m : label d x ∈ A
  · rw [broadcast, ite_eq_left m]
  · rw [off m, h.zero ⟨w.air_back hx, .inr (fun n => m ((w.label_mem (slip_slide ..) x).mp n))⟩]

end

theorem lift_back : LiftsOn (sendBack d b) (air d e) :=
  lift_shift (w.lift_slip.comp (w.lift_label.mono inter_subset_left) (fun _ hx => hx.2)) .id

theorem lift (h : AirWire d e r A p k) :
    LiftsOn (broadcast d b A k) (d.booth.Ice e) := by
  have b : LiftsOn (broadcast d b A k) (air d e) :=
    (h.fr.lift.comp w.lift_back w.air_back).congr (fun _ hx => (w.on_air h hx).symm)
  refine liftsOn_of_guard b (w.lift_checker.comp w.lift_label (fun _ _ => trivial))
    (fun _ _ m => w.checker_off m) ?_
  intro _
  refine ⟨1, fun x _ c => ?_⟩
  have m : label d x ∉ A := by
    intro m
    rw [w.check m] at c
    -- Impossible: checker is one.
    have := c.high (show (0:ℝ) < 1 from zero_lt_one)
    exact lt_irrefl _ (this.abs_lt ExactPrice.one.low)
  rw [off m]
  exact .zero

local notation "I" => d.booth.Ice e

theorem single (k : Field4) (m : label d x ∈ A) :
    ∃ a, Slides b a ∧
      EqOn (broadcast d b A k) (k ∘ shiftT a) (I ∩ disc r x) ∧
      MapsTo (shiftT a) (I ∩ disc r x) (air d e) := by
  have h {y} (hy : y ∈ I ∩ disc r x) := w.mosaic m (w.label_high hy.2)
  refine ⟨_, slip_slide d b (label d x), fun y hy => ?_, fun y hy => ?_⟩
  · rw [broadcast, ite_eq_left (h hy), sendBack, w.slip_disc b (w.sub m) (w.label_high hy.2)]
    rfl
  · exact ⟨hy.1, w.sub ((w.label_mem (slip_slide ..) _).mpr (h hy))⟩

omit [Bell.WindowTheory] in
theorem blank (k : Field4) (m : label d x ∉ A) :
    EqOn (broadcast d b A k) 0 (I ∩ disc r x) :=
  fun _ hy => off (w.mosaic.compl m (w.label_high hy.2))

theorem fringe (h : AirWire d e r A p k) :
    Fringe ((wall r).pad I) p (broadcast d b A k) := by
  have v (x) : Fringe ((wall r).pad (I ∩ disc r x)) p (broadcast d b A k) := by
    by_cases m : label d x ∈ A
    · obtain ⟨_, _, E, H⟩ := w.single k m
      exact (h.fr.comp (map_shift H)).congr E.symm
    · exact (Fringe.const .zero).congr (w.blank k m).symm
  refine ⟨w.lift h, fun {x} hx => (v x).price ⟨hx, mem_disc_self⟩, fun {g} m => ?_⟩
  exact (v (g 0)).arc (m.cut (fun _ ht => (m.plot.2 ht).high))

theorem pulse (h : AirWire d e r A p k) (s : ∀ x ∈ air d e, (k x).IsSymm) :
    Pulse d e r b A p (broadcast d b A k) where
  fr := w.fringe h
  repeats := w.loop k
  mute := fun _ _ => off
  hush := by
    rintro x ⟨hx, hz⟩
    by_cases m : label d x ∈ A
    · rw [broadcast, ite_eq_left m]
      exact h.zero ⟨w.air_back ⟨hx, w.sub m⟩, .inl hz⟩
    · exact off m
  symm := by
    intro x hx
    by_cases m : label d x ∈ A
    · rw [broadcast, ite_eq_left m]
      exact s _ (w.air_back ⟨hx, w.sub m⟩)
    · rw [off m]; exact Matrix.isSymm_zero

theorem dq_loop (ha : Slides b a) (hx : x ∈ air d e) :
    d.pencil.dq true (shiftT a x) = d.pencil.dq true x := by
  have h : HolAt (label d) x := (w.site.hol .flat true hx).apply 0
  have E (v) : difZ (fun y => label d y + a) x v = difZ (label d) (shiftT a x) v :=
    dif_shift (fun y => (w.label_loop ha y).symm) x v
  funext j
  change difZ (label d) _ _ = _
  rw [← E, ((h.hasDifZ _).add (.const a)).difZ, add_zero]
  rfl

theorem clear_loop (ha : Slides b a) (hx : x ∈ air d e) :
    ClearRay d d.pencil true (shiftT a x) = ClearRay d d.pencil true x := by
  unfold ClearRay Pencil.ray
  rw [w.dq_loop ha hx, ← w.g_shift (w.period.trans ha) x]

omit w [Bell.WindowTheory] [Tools] in
theorem signal {B : Type} [Zero B] [Prices B] [Arcs B] {R : Type} [Reps B R]
    {f : KV 4 → B} (h : Signal d e r b A p f) :
    AirWire d e r A p f where
  fr := h.fr.restrict (Lace.pad_set inter_subset_left)
  mute := fun _ hx => hx.2.elim (h.hush.here hx.1.1) (h.mute _ hx.1.1)

theorem wired : Nonempty (Ray.Wired d (wall r) (air d e) (silent d e r A)
    (d.pencil.dq true) (d.pencil.ray d.g true)) :=
  w.site.wired .flat true w.mosaic

theorem pay {f : KV 4 → KV 4} (h : Signal d e r b A p f) :
    ∃ g, Pulse d e r b A (p-1000) g ∧ EqOn (drain d g) f I := by
  obtain ⟨v⟩ := w.wired
  obtain ⟨k, j, s, P⟩ := v.pay (signal h)
  have m := w.pulse (j.mono (q := p-1000) (by
    change _ ≤ p-35*wallFee
    rlinear (expand := [wallFee]))) s
  refine ⟨_, m, fun x hx => ?_⟩
  have R := w.reach.crop (w.zone.clip x) inter_subset_left
  have u := m.roll.crop (t := I ∩ disc r x) inter_subset_left
  by_cases a : label d x ∈ A
  · obtain ⟨a, ha, E, H⟩ := w.single k a
    rw [R.drain_eq u E ⟨hx, mem_disc_self⟩, w.drain_shift (w.period.trans ha),
      P (H ⟨hx, mem_disc_self⟩)]
    exact h.repeats ha hx
  · rw [R.drain_eq u (w.blank k a) ⟨hx, mem_disc_self⟩, (locally_drain d).zero, h.mute x hx a]

theorem kill {f : Field4} (h : Pulse d e r b A p f) :
    ∃ g, Pulse d e r b A (p-1000) g ∧
      ∀ x ∈ I, ClearRay d d.pencil true x (f x + vary d g x) := by
  obtain ⟨v⟩ := w.wired
  obtain ⟨k, j, s, P⟩ := v.kill (signal h.toSignal)
  have m := w.pulse (j.mono (q := p-1000) (by
    change _ ≤ p-20*wallFee
    rlinear (expand := [wallFee]))) s
  refine ⟨_, m, fun x hx => ?_⟩
  have R := w.reach.crop (w.zone.clip x) inter_subset_left
  have u := m.roll.crop (t := I ∩ disc r x) inter_subset_left
  by_cases i : label d x ∈ A
  · obtain ⟨a, ha, E, H⟩ := w.single k i
    rw [R.vary_eq u E ⟨hx, mem_disc_self⟩, w.vary_shift (w.period.trans ha),
      ← h.repeats ha hx, ← w.clear_loop ha ⟨hx, w.sub i⟩]
    exact P _ (H ⟨hx, mem_disc_self⟩)
  · rw [R.vary_eq u (w.blank k i) ⟨hx, mem_disc_self⟩, (locally_vary d).zero, h.mute x hx i]
    simp [ClearRay]

end Radio

theorem raySolve (d : Day) : RaySolve d where
  pay w h := Radio.pay ⟨w, h⟩
  kill w h := Radio.kill ⟨w, h⟩

end SlabFG
end

/-! ## Slab provider -/

section
namespace Foundry

open SlabFG

theorem makeSlab [Request] [Design] [Block] [Foundry] [Press]
    [Tools] [Bell.WindowTheory] [Drums.RotorTheory] [Silk.Ward] [Silk.Weave] :
    Slab := by
  refine ⟨(Press.established.and (.high (HG * HG))).mp ?_⟩
  rintro _ d s ⟨p, k⟩
  have h : Sheet d := ⟨s, k⟩
  exact h.agency h.agent (raySolve d) p

end Foundry
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Foundry.makeSlab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
