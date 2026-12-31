module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadLaw

/-!
# The stream convention

In addition to `Heads`, cf. ADS `dann`. Even a score not in `Range` can have a
tone using mask harmonics and *additive* music; with chart access on
all active colors (including those with knots zero but ticks nonzero)
this can be computed in charts and is additive. On the range this
returns to the additive convention of the radio.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Head
open Classical

open Ultra ZoomCalc DSL D.Geo DSL.Geo

variable [Zoom] [Request] [Design] [Forecast] {m : Menu}

namespace Score

def allHard {R : Type} [Zero R] (s : Score m R) : Finset (Hue m) :=
  Finset.univ.filter fun h => s.hard h ≠ 0

def Keys (s : Score m K) : Prop := ∀ q, IntK (s.write q)

namespace Keys

variable {s t : Score m K}

theorem knot (k : s.Keys) (h p i) : IntK ((s.hard h).knot p i) := k (h,.knot p i)
theorem tick (k : s.Keys) (h p i) : IntK ((s.hard h).tick p i) := k (h,.tick p i)
theorem mask (k : s.Keys) (h) : IntK (s.mask h) := k (h,.mask)

theorem add (k : s.Keys) (l : t.Keys) : (s+t).Keys := by
  intro q; rcases q with ⟨h,p⟩
  have e := (k (h,p)).add (l (h,p))
  cases p <;> exact e

theorem neg (k : s.Keys) : (-s).Keys := by
  intro q; rcases q with ⟨h,p⟩
  have e := (k (h,p)).neg
  cases p <;> exact e

omit [Request] [Design] [Forecast] in
-- As in `IntegrationProof.reads_round`.
theorem keyedRound {x : K} {y : Hy ℝ} (hx : IntK x) (hy : Reads x y) :
    Keyed x (↑(round y)) := by
  obtain ⟨z,hz⟩ := hx
  have hp : Reads ((1:K)/2) ((1:ℝ)/2) := Reads.one.div (.ofNat _) two_ne_zero
  refine ⟨z,hz,?_⟩
  filter_upwards [(hz.sub hp).ev_lt hy (sub_lt_self _ one_half_pos),
    hy.ev_lt (hz.add hp) (lt_add_of_pos_right _ one_half_pos)] with _ lo hi
  rw [round_eq_iff.mpr ⟨lo.le,hi⟩]

end Keys

def snapKeys (r : Score m ℝ) : Score m ℝ := read fun q => round (r.write q)

theorem Keys.snap {s : Score m K} {r : Hy (Score m ℝ)}
    (k : s.Keys) (e : Reads s r) : s.Key (r.snapKeys) := by
  apply key_read (f := s.write)
  intro q
  apply keyedRound (k q)
  rcases q with ⟨h,_|_|_⟩
  · exact (e h).2
  · exact (e h).1.1 _ _
  · exact (e h).1.2 _ _

theorem Key.allHard {s : Score m K} {r : Hy (Score m ℝ)}
    (k : s.Key r) : Ev (s.allHard = r.allHard) := by
  have z : Ev (∀ h, s.hard h ≠ 0 ↔ r.hard h ≠ 0) := by
    refine Filter.eventually_all.mpr fun h => ?_
    filter_upwards [
      Filter.eventually_all.mpr (fun p => ((k.hard h).knot p).eq .zero),
      Filter.eventually_all.mpr (fun p => ((k.hard h).tick p).eq .zero)
    ] with _ a b
    apply not_congr
    rw [Prod.ext_iff, Prod.ext_iff (x := r.hard h)]
    exact and_congr (funext_iff.trans ((forall_congr' a).trans funext_iff.symm))
      (funext_iff.trans ((forall_congr' b).trans funext_iff.symm))
  exact z.mono fun e => by simp only [Score.allHard,e]

end Score

namespace Roll

section
variable (b : Roll m K)

def stream (s : Score m K) (x : K4) : KC :=
  (∏ h ∈ s.allHard, b.loop s h x) * b.tone s false x

def streamR (w : Roll m ℝ) (r : Score m ℝ) (x : Vec ℝ) : ℂ :=
  (∏ h ∈ r.allHard, w.loopR r h x) * w.toneR r false x

def Shining (s : Score m K) (x : K4) : Prop :=
  ∀ h, s h ≠ 0 → b.On h x

def ShinesAt (s : Score m K) (x : K4) (a : Hue m → Coord K) : Prop :=
  ∀ h, s h ≠ 0 → b.Lit h (a h) ∧ (b.chart h).pos (a h) = x

theorem stream_zero (x) : b.stream 0 x = 1 := by
  have i : (0 : Score m K).allHard = ∅ := by
    simp only [Score.allHard, show ∀h, (0 : Score m K).hard h = 0 from fun _ => rfl]
    simp
  have j : (0 : Score m K).masks = ∅ := by
    simp only [Score.masks, show ∀h, (0 : Score m K).mask h = 0 from fun _ => rfl]
    simp
  simp [stream,i,tone,Score.active,j]

end

variable {b : Roll m K} {f : ℝ} {s t : Score m K} {x : K4}

theorem Shining.add (g : b.Shining s x) (h : b.Shining t x) : b.Shining (s+t) x := by
  intro i q
  by_cases z : s i = 0
  · exact h i (by simpa [z] using q)
  · exact g i z

theorem Shining.neg (g : b.Shining s x) : b.Shining (-s) x :=
  fun i q => g i (by simpa using q)

theorem Shining.live (g : b.Shining s x) (red) : b.Live s red x := by
  intro h q
  apply g h
  intro e
  cases red
  · exact Score.mem_masks.mp q (congrArg Prod.snd e)
  · exact Hard.play_iff.mp (Score.mem_pegs.mp q) (congrArg Prod.fst (congrArg Prod.fst e))

/-- Width condition, without unison. -/
structure StreamRange (b : Roll m K) (f : ℝ) (s : Score m K) : Prop where
  hard (h) : b.Tight h (s.hard h)
  mask (h) : Harmonic f h (s.mask h)

theorem StreamRange.keys (r : b.StreamRange f s) : s.Keys := by
  rintro ⟨h,_|_|_⟩
  · exact (r.mask h).1
  · exact (r.hard h).int_knot _ _
  · exact (r.hard h).int_tick _ _

namespace Range
variable (r : b.Range f s)
include r

theorem streamRange : b.StreamRange f s := ⟨fun h => (r.hard h).1, r.mask⟩

theorem allHard : s.allHard = s.pegs := by
  ext h
  simp only [Score.mem_pegs, Score.allHard, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun n => by_contra fun u => n ((r.hard h).2.mute (Bool.eq_false_iff.mpr u)),
    fun u n => Hard.play_iff.mp u (congrArg Prod.fst n)⟩

theorem stream (x) : b.stream s x = b.additive s x * b.tone s false x := by
  rw [Roll.stream,r.allHard]
  rfl

theorem shining (p : b.Live s true x) (q : b.Live s false x) : b.Shining s x := by
  intro h e
  by_cases z : s.mask h = 0
  · have n : s.hard h ≠ 0 := fun a => e (Prod.ext a z)
    have hmem : h ∈ s.allHard := by
      simpa only [Score.allHard, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [r.allHard] at hmem
    exact p h hmem
  · exact q h (Score.mem_masks.mpr z)

end Range

namespace Copy
variable {w : Hy (Roll m ℝ)} (c : b.Copy w)
include c

theorem stream {r : Hy (Score m ℝ)} (k : s.Key r) :
    Models (b.stream s) (w.streamR r) := by
  intro x _ a ha
  apply Reads.mul _ (c.tone k false (Set.mem_univ _) ha)
  have l := prod_cast s.allHard (fun h => c.loop k h (Set.mem_univ _) ha)
  exact l.congr (k.allHard.mono fun e => by rw [e])

theorem stream_lifts :
    LiftsOn (fun u : Score m K × K4 => b.stream u.1 u.2) {u | u.1.Keys} := by
  refine ⟨fun u => w.streamR (Score.snapKeys u.1) u.2, ?_⟩
  intro u k _ h
  exact c.stream (Score.Keys.snap k h.1) (Set.mem_univ _) h.2

end Copy

section
variable {R : Type} [Field R] (w : Roll m R)

def trunk (d : Hard m R) : R := d.count * w.ref d.pool d.vertex

/-- Longitudinal frequency (secular). -/
def reed (s : Score m R) : R := w.hard s.anchor / w.alpha^2 * w.trunk (s.hard s.anchor)

abbrev cane (m : Menu) (f : ℝ) := f * (Spice.hard m + 2 * Spice.dilation m)

omit [Zoom]

theorem reed_neg (j : Score m R) : w.reed (-j) = - w.reed j := by
  simp [reed, trunk, Score.anchor_neg, Score.hard_neg, Hard.count_neg,
    Hard.pool_neg, Hard.vertex_neg]

theorem reed_congr {u v : Score m R} (e : u.Thread v) (a : u.sec) :
    w.reed u = w.reed v := by
  have n : u.pattern ≠ .soft := by simp [(Score.sec_iff.mp a).1]
  simp only [reed, trunk, e.anchor n, Hard.count_congr (e _),
    Hard.pool_congr (e _), Hard.vertex_congr (e _)]

end

namespace Copy
open scoped ZoomCalc.ZRead
variable {w : Hy (Roll m ℝ)} (c : b.Copy w)
include c

theorem reed {r : Hy (Score m ℝ)} (k : s.Key r) : Reads (b.reed s) (w.reed r) := by
  unfold Roll.reed trunk
  apply read_swap
  · apply (k.anchor.and ((k.hard _).pool.and (k.hard _).vertex)).mono
    rintro _ ⟨a,p,i⟩
    conv_lhs => rw [← a, ← p, ← i]
  · zread [c.hard s.anchor, c.alpha, (k.hard s.anchor).count.rd, c.ref]
    exact pow_ne_zero _ c.alpha_ne

theorem reed_lifts : LiftsOn b.reed {u | u.Keys} :=
  ⟨fun u => w.reed (Score.snapKeys u), fun _ k _ h => c.reed (Score.Keys.snap k h)⟩

end Copy

open scoped Matrix

/-- Properties for unrestricted integer labels and stream tones.
Also includes a lane statement about mask positions,
and calibration to unboosted frequencies in Cartesian coordinates (secular
score in range). -/
structure Streams (b : Roll m K) (f : ℝ) : Prop where
  lanes (p) (v : K) : |v| ≤ 8 → b.pool p + b.tau * v ∈ Set.Ioo 0 1
  lifts : LiftsOn (fun u : Score m K × K4 => b.stream u.1 u.2) {u | u.1.Keys}
  width {s : _} {x : _} : b.StreamRange f s → b.Shining s x →
    Hol (b.stream s) (disc (f * Spice.ceiling m) x)
  loop {s : Score m K} : s.Keys → ∀ h a, b.Lit h a →
    b.loop s h ((b.chart h).pos a) = KC.phase (b.music h (s.hard h) a)
  voice {s : Score m K} : s.Keys → ∀ red h a, b.Lit h a →
    b.voice s red h ((b.chart h).pos a) = b.sing s red h a
  locate {h : _} {x : _} : b.On h x → ∃ a, b.Lit h a ∧ (b.chart h).pos a = x
  reed (s : _) : b.Range f s → s.sec → ExactPrice (-cane m f) (b.reed s)
  axis (s : _) : b.Range f s → s.sec → ∀ a, b.Lit s.anchor a →
    let x := (b.chart s.anchor).pos a
    let U := ((b.jac s.anchor a)⁻¹)ᵀ *ᵥ Pi.single (0 : Fin 4) 1
    Price (f * (db m * c 10)) ((b.reed s)⁻¹ • b.additiveHz s x - U) ∧
    Price (f * (db m * c 10)) ((b.reed s)⁻¹ • b.mom s true x - U)

/-- Per-hue packet phase (music plus mask). -/
def riff (b : Roll m K) (s : Score m K) (h : Hue m) (u : Packet K) : K :=
  b.line h u (s.hard h) + 2 * K.pi * (s.mask h * b.penMask h u.1 u.2.1)

theorem riff_mute {h} (e : s h = 0) (u) : b.riff s h u = 0 := by
  simp [riff, Score.mask, Score.hard, e, Row.mask, Row.hard]

theorem riff_add (b : Roll m K) (s t : Score m K) (h u) :
    b.riff (s+t) h u = b.riff s h u + b.riff t h u := by
  unfold riff
  rw [show (s+t).hard h = s.hard h + t.hard h from rfl,
      show (s+t).mask h = s.mask h + t.mask h from rfl, map_add,
      add_mul, mul_add, add_add_add_comm]

theorem Seam.riff {h u v} (p : b.Seam h u v) (k : s.Keys) :
    KC.phase (b.riff s h u) = KC.phase (b.riff s h v) := by
  rw [Roll.riff, Roll.riff, KC.phase_add, KC.phase_add,
    phase_eq (p.line _ (k.knot h) (k.tick h))]
  congr 1
  rw [← KC.wave, ← KC.wave, KC.wave_eq_wave_iff, ← mul_sub]
  exact (k.mask h).mul p.mask

omit [Request] [Design] [Forecast] in
theorem phase_sum {ι : Type} (v : Finset ι) (p : ι → K) :
    KC.phase (∑ i ∈ v, p i) = ∏ i ∈ v, KC.phase (p i) := by
  induction v using Finset.induction_on with
  | empty => simp
  | @insert i v n ih =>
    rw [Finset.sum_insert n, Finset.prod_insert n, KC.phase_add, ih]

namespace Streams
variable (w : b.Streams f)
include w

variable {a : Hue m → Coord K}

theorem riff (k : s.Keys) (l : b.ShinesAt s x a) :
    b.stream s x = KC.phase (∑ h, b.riff s h (b.packet h (a h))) := by
  simp only [stream, Score.allHard, tone, Score.active, Bool.false_eq_true,
    ite_false, Score.masks, Finset.prod_filter, ← Finset.prod_mul_distrib, phase_sum]
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [Roll.riff, KC.phase_add]
  apply congrArg₂ (·*·)
  · split
    · rename_i n
      obtain ⟨p,q⟩ := l h (fun e => n (congrArg Prod.fst e))
      rw [← q, w.loop k h (a h) p]
      rfl
    · rename_i n
      rw [not_ne_iff.mp n, map_zero, KC.phase_zero]
  · split
    · rename_i n
      obtain ⟨p,q⟩ := l h (fun e => n (congrArg Prod.snd e))
      rw [← q, w.voice k false h (a h) p]
      rfl
    · rename_i n
      rw [not_ne_iff.mp n, zero_mul, mul_zero, KC.phase_zero]

theorem phase (k : s.Keys) (l : b.ShinesAt s x a) :
    b.stream s x = KC.phase (∑ h,
      (b.music h (s.hard h) (a h) + 2 * K.pi * (s.mask h * b.mask h (a h).1))) :=
  w.riff k l

theorem drift (k : s.Keys) (l : b.ShinesAt s x a)
    {u : Hue m → Packet K} (e : ∀ h, s h ≠ 0 → b.Seam h (b.packet h (a h)) (u h)) :
    b.stream s x = KC.phase (∑ h, b.riff s h (u h)) := by
  rw [w.riff k l,phase_sum,phase_sum]
  refine Finset.prod_congr rfl fun h _ => ?_
  by_cases z : s h = 0
  · rw [riff_mute z, riff_mute z]
  · exact (e h z).riff k

theorem seam (k : s.Keys) (l : b.ShinesAt s x a)
    {y : K4} {c : Hue m → Coord K} (r : b.ShinesAt s y c)
    (e : ∀ h, s h ≠ 0 → b.Seam h (b.packet h (a h)) (b.packet h (c h))) :
    b.stream s x = b.stream s y :=
  (w.drift k l e).trans (w.riff k r).symm

private theorem choose (x : K4) :
    ∃ a, ∀ {s}, b.Shining s x → b.ShinesAt s x a := by
  choose! a ha using (fun h => w.locate (x := x) (h := h))
  exact ⟨a,fun l h n => ha h (l h n)⟩

theorem shinesAt (p : b.Shining s x) : ∃ a, b.ShinesAt s x a := by
  obtain ⟨a,l⟩ := w.choose x
  exact ⟨a,l p⟩

theorem add (k : s.Keys) (m : t.Keys) (p : b.Shining s x) (q : b.Shining t x) :
    b.stream (s+t) x = b.stream s x * b.stream t x := by
  obtain ⟨a,l⟩ := w.choose x
  rw [w.riff (k.add m) (l (p.add q)), w.riff k (l p), w.riff m (l q)]
  simp only [riff_add,Finset.sum_add_distrib,KC.phase_add]

theorem unit (k : s.Keys) (p : b.Shining s x) :
    b.stream s x * star (b.stream s x) = 1 := by
  obtain ⟨a,l⟩ := w.shinesAt p
  rw [w.riff k l, KC.star_def, KC.conj_phase, ← KC.phase_add, add_neg_cancel, KC.phase_zero]

theorem neg (k : s.Keys) (p : b.Shining s x) :
    b.stream (-s) x = star (b.stream s x) :=
  left_inv_eq_right_inv
    (by rw [← w.add k.neg k p.neg p, neg_add_cancel, stream_zero]) (w.unit k p)

end Streams
end Roll
end Head
end

open Ultra ZoomCalc Geo T.Glide Head

class Streams [Request] [Design] [Forecast] [Pen.Press] [Camera] [Flute] : Prop where
  streams [Zoom] {m} {p : Concert m} : p.Ready → p.roll.Streams p.f

namespace Head.Concert.Ready
export Streams (streams)
end Head.Concert.Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
