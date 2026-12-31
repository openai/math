module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Desk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.MotionSieve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage.Valid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book.SysWords

/-!
# Gap construction

Provider of `Fab.GapTheory`. We arrange the spectral gaps in the
catalog (both the vacuum gaps and the conclusions for optical
resonance).

For the ADS junction; cf. `jfabric`, especially separation of
divisors.

Once a suitable library has been put through the quadratic
sieve (`Library.Valid.ledger`), it only remains to analyze
resonances at job frequencies.

* `End.collapse`: arithmetic rigidity, modulo pure slow
  shift. Uses detuning at the station.
* `End.calibrated`: on actual resonance we can pick a return
  index in the library and read the resonance as one on a
  quadratic.
* `Final.blindness`: analyze silence on samples, allowing an
  exceptional pitch.
* `Final.slope_low`, `Final.lattice`: apply critical and
  double resonance parts of sieve. Get `Final.wheel`.
* `Final.gap`, `Final.distinct`, `Final.repetition`:
  apply critical part (including at pair scale for the
  two-letter gap). Get `Final.nonres`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Gap

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped DPrice KArith

open ZoomCalc Motion
variable [Zoom] {m : Shop} {f : m.Tuning} {z : K}

/-! ## Aliases

We allow formal integer combinations, with broad bounds and a weak
resonance notion (`Rings`) that's still potent: it picks up detuning.
This gives us rigidity of the *relations* among actual resonances. -/

/-- Frequency from a word and a beat, along with three integers:
return shift, spin, and a **doubled** rotation index. -/
abbrev Alias (m : Shop) := Word m.Wave × Beat × Freq × K × K × K

namespace Alias

variable (a : Alias m)
abbrev w := a.1
abbrev beat := a.2.1
abbrev freq := a.2.2.1
abbrev j := a.2.2.2.1
abbrev g := a.2.2.2.2.1
abbrev h := a.2.2.2.2.2

end Alias

variable {a b : Alias m} [Request] [Design] [Forecast] {s : Stage}

abbrev sniff (s : Stage) := n s 230.451
abbrev width (s : Stage) := s.fy (50 * s.b')
abbrev fieldOfView (s : Stage) := n s 230.39

section
variable (s)

def lab (a : Alias m) := s.frame.lab a.freq

/-- Divisor at pitch z. -/
def D (z : K) (a : Alias m) :=
  let l := lab s a
  l.ell + a.j + a.g*s.Ω + a.h*s.Φ/2 + s.c*(2*z*l.b - z^2*l.q)

def B (z : K) (a : Alias m) := (lab s a).b - z*(lab s a).q

structure Legal (f : m.Tuning) (a : Alias m) : Prop where
  charge : a.freq = (m.album f).charge a.w + (s.sound a.beat, 0)
  allows : s.Allows (width s) a.beat
  slow : Price (-s.gapWidth) a.beat.2.val
  jint : IntK a.j
  gint : IntK a.g
  hint : IntK a.h
  spin : Price 0 a.g
  level : Price (-(s.ny s.H₀)) a.h

structure Rings (f : m.Tuning) (z : K) (a : Alias m) : Prop extends Legal s f a where
  small : Price (sniff s) (D s z a)

end

theorem D_sub :
    D s z (a-b) = D s z a - D s z b := by
  have e : lab s (a-b) = lab s a - lab s b :=
    map_sub (labHom s.frame) a.freq b.freq
  simp only [D, e, Label.b, Label.q, Label.ell, Alias.j, Alias.g, Alias.h,
    Prod.fst_sub, Prod.snd_sub]
  karith

namespace Rings

theorem sub (ha : Rings s f z a) (hb : Rings s f z b) : Rings s f z (a-b) where
  charge := by
    change a.freq - b.freq = (m.album f).charge (a.w - b.w) + (s.sound (a.beat - b.beat), _)
    rw [ha.charge, hb.charge, s.sound_sub, add_sub_add_comm]
    refine congrArg₂ (· + ·) (Book.charge_sub ..).symm ?_
    rw [Prod.mk_sub_mk, sub_zero]
  allows := ha.allows.sub hb.allows
  slow := ha.slow.sub hb.slow
  jint := ha.jint.sub hb.jint
  gint := ha.gint.sub hb.gint
  hint := ha.hint.sub hb.hint
  spin := ha.spin.sub hb.spin
  level := ha.level.sub hb.level
  small := by rw [D_sub]; exact ha.small.sub hb.small

theorem zsmul (ha : Rings s f z a) (k : ℤ) : Rings s f z (k • a) := by
  have h0 : Rings s f z (0 : Alias m) := (sub_self a) ▸ ha.sub ha
  have hn : Rings s f z (-a) := (zero_sub a) ▸ h0.sub ha
  induction k using Int.induction_on with
  | zero => rw [zero_smul]; exact h0
  | succ k ih => rw [add_smul, one_smul, ← sub_neg_eq_add]; exact ih.sub hn
  | pred k ih => rw [sub_smul, one_smul]; exact ih.sub ha

end Rings

/-! ## Terminal chart

Aliases use true frequencies of a finish after the sieve. We
collect the hypotheses in stages as needed. -/

structure End (s : Stage) (m : Shop) (f : m.Tuning) : Prop extends m.Finish s f where
  valid : s.Valid
  bounds : s.toPlane.Bounds

def shiftB (s : Stage) (k : Beat) := s.α * (s.ct * s.sound k)

theorem lab_sound (k : Beat) :
    s.frame.lab (s.sound k, 0) = ((shiftB s k, 0), s.τ * s.sound k) := by
  simp only [Frame.lab, mul_zero, add_zero]
  rfl

theorem ct_price (h : s.Valid) : Price (-s.fy s.geom) s.ct := h.frame.drift.ct_price
theorem τ_price (h : s.Valid) : Price (-s.fy s.geom) s.τ := h.frame.drift.τ_price

theorem shift_price (h : s.Valid) {k : Beat} (hk : s.Allows (width s) k) :
    Price (s.fy 0.4) (shiftB s k) := by
  unfold shiftB
  dprice s.weight_pos [α_price s, ct_price h, h.price_sound hk.2]

omit [Request] [Design] [Forecast] in
theorem int2 : IntK 2 := by simpa using IntK.natCast 2

/-! ## Resonances in the demand span -/

/-- Physical alias is trivial up to slow sideband. -/
structure Clears (s : Stage) (a : Alias m) : Prop where
  spin : a.g = 0
  level : a.h = 0
  shift : a.j = 0
  slow : ∃ k : Beat, k.1 = 0 ∧ s.Allows s.gapWidth k ∧ a.freq = (s.sound k, 0)

namespace End

variable (r : End s m f)
include r

theorem clears_tone (ha : Rings s f z a) (hz : Price (-fieldOfView s) z)
    {k : Beat} (hk : s.Allows (width s) k) (sl : Price (-s.gapWidth) k.2.val)
    (ek : a.freq = (s.sound k, 0)) : Clears s a := by
  have small : High (s.ny s.D₀)
      (s.τ * (2*k.1.val*s.fast) + 2*a.g*s.Ω + a.h*s.Φ + 2*a.j) := by
    rw [show _ + 2*a.j =
        2*(D s z a - s.c*(2*z*shiftB s k) - s.τ*(k.2.val*s.slow)) from ?_]
    · dprice s.weight_pos [ha.small, hz, r.bounds.c.price, shift_price r.valid hk,
        τ_price r.valid, sl, r.valid.clk.slow_price]
    · simp only [D, lab, ek, lab_sound, Label.b, Label.q, Label.ell]
      simp only [Stage.sound, Clk.tone, Beat.pair_fst, Beat.pair_snd]
      karith
  have no : ¬_ := fun h => r.valid.smallDivisor (int2.mul k.1.int) (int2.mul ha.gint)
    ha.hint (int2.mul ha.jint) (by dprice s.weight_pos [hk.fst])
    (by dprice s.weight_pos [ha.spin]) (by dprice s.weight_pos [ha.level]) h small
  push Not at no
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at no
  have hz₁ : k.1 = 0 := Zed.ext no.1
  refine ⟨no.2.1, no.2.2.1, no.2.2.2, k, hz₁, ⟨hk.1, ?_⟩, ek⟩
  exact price_prod_iff.mpr ⟨by rw [Beat.pair_fst, no.1]; exact Price.zero, sl⟩

/-- Collapse: a resonant alias which is short and invisible on the
sensors is physically trivial. Indeed the grammar lets us reduce it
to just coarse tones, and at that point station arithmetic applies. -/
theorem collapse (ha : Rings s f z a) (hz : Price (-fieldOfView s) z)
    (hlen : a.w.len ≤ horizon s) (hzr : m.rig.shadow a.w = 0) :
    Clears s a := by
  have c : (m.album f).Clear a.w.ink :=
    r.static.clear_shadow _ hlen (by rwa [Word.word_ink])
  have eq := r.balance.charge_of_clear c
  erw [Word.word_ink] at eq
  have u := (r.static.structural_album f).allows_cue a.w.ink
  refine r.clears_tone ha hz ((u.mono (by eprice [s.weight_pos])).add ha.allows) ?_ ?_
  · exact (u.snd.mono (by eprice [s.weight_pos])).add ha.slow
  · rw [ha.charge, eq, s.sound_add, Prod.mk_add_mk, add_zero]

end End

/-! ## Hard aliases -/

/-- These are the aliases we'll actually feed into the sieve.
Short, local, nonzero charge. -/
structure Hard (s : Stage) (f : m.Tuning) (a : Alias m) : Prop extends Legal s f a where
  len : a.w.len ≤ s.storeCap
  loc : (m.album f).Local s a.w.ink
  ne : a.freq.2 ≠ 0

theorem Legal.hard (ha : Legal s f a) {w : Ink m.Wave} (he : a.w = w.word)
    (hw : w.card ≤ s.storeCap) (hl : (m.album f).Local s w) (hn : a.freq.2 ≠ 0) :
    Hard s f a where
  toLegal := ha
  len := he.symm ▸ w.len_word_le.trans hw
  loc := he.symm ▸ hl.mono w.ink_word_le
  ne := hn

theorem Legal.lab_eq (ha : Legal s f a) :
    lab s a =
      s.frame.lab ((m.album f).charge a.w) + ((shiftB s a.beat, 0), s.τ * s.sound a.beat) := by
  rw [← lab_sound, Gap.lab, ha.charge]
  exact map_add (labHom s.frame) _ _

theorem Legal.coord (ha : Legal s f a) :
    (lab s a).1 = a.w.dot (m.chart s f) + (shiftB s a.beat, 0) := by
  rw [ha.lab_eq, Prod.fst_add, Shop.lab_charge]

namespace End

variable (r : End s m f)
include r

theorem coord (ha : Legal s f a) : Price (-s.pitchR) (lab s a).1 := by
  rw [ha.coord]
  refine (Fab.price_dot _ fun i _ => (r.shelf.bench.leg i).price).add ?_
  dprice s.weight_pos [shift_price r.valid ha.allows]

theorem q (ha : Hard s f a) : Low 0 (lab s a).q := by
  have ne := ha.ne
  rw [ha.charge, Prod.snd_add, add_zero] at ne
  have t := r.balance.q_band ha.len ha.loc
  erw [Word.word_ink] at t
  rw [ha.lab_eq]
  simp only [Label.q, Prod.fst_add, Prod.snd_add, add_zero]
  exact (Shop.cost_band (t ne).1).2

theorem pitch (ha : Hard s f a) : Price (-fieldOfView s) (lab s a).pitch := by
  dprice s.weight_pos [r.q ha, r.coord ha.toLegal]

theorem at_pitch (ha : Hard s f a) : B s (lab s a).pitch a = 0 :=
  sub_eq_zero.mpr (div_mul_cancel₀ _ (r.q ha).ne_zero).symm

theorem axial (ha : Legal s f a) : Price (s.fy (-2)) a.freq.2 := by
  have h : Price (-s.pitchR) (s.α^2*s.cu*a.freq.2) := (r.coord ha).snd
  have d := r.valid.frame.drift
  have e : Price (-s.fy s.geom) s.cu⁻¹ := d.cu_inv_price
  rw [← mul_div_cancel_left₀ a.freq.2 (mul_ne_zero (pow_ne_zero 2 (α_price s).ne_zero)
    (show s.cu ≠ 0 from d.cu_ne))]
  dprice s.weight_pos [α_price s, h, e, show s.cu ≠ 0 from d.cu_ne]

end End

/-! ## Vacuum alias -/

/-- Translate a voice test to an alias at the actual frequency ν.
The return index is the key less the twist. -/
def note (s : Stage) (w : Word m.Wave) (k : Beat) (ν : Freq) (i : Voice) : Alias m :=
  (w, k, ν, i.key - (s.frame.lab ν).ell, i.spin,
    (|(s.frame.lab ν).q| / (s.frame.lab ν).q) * (2*i.level + 1))

section
variable {w : Word m.Wave} {k : Beat} {ν : Freq} {i : Voice}

omit [Request] [Design] [Forecast] in
theorem sign_cost (x : K) : IntK (|x|/x) ∧ Price 0 (|x|/x) := by
  rcases lt_trichotomy 0 x with h|h|h
  · rw [abs_of_pos h, div_self h.ne']
    exact ⟨.one, by dprice []⟩
  · rw [← h, div_zero]
    exact ⟨.zero, .zero⟩
  · rw [abs_of_neg h, neg_div, div_self h.ne]
    exact ⟨.neg .one, by dprice []⟩

theorem note_legal (hi : i.Valid (s.frame.lab ν)) (hl : Price (-s.bandR) i.level)
    (hk : s.Allows s.gapWidth k)
    (he : ν = (m.album f).charge w + (s.sound k, 0)) :
    Legal s f (note s w k ν i) where
  charge := he
  allows := hk.mono (by eprice [s.weight_pos])
  slow := hk.snd
  jint := hi.twist
  gint := by
    change IntK i.spin
    rcases hi.spin with e|e <;> rw [e]
    · exact .one
    · exact .neg .one
  hint := (sign_cost _).1.mul ((int2.mul hi.int).add .one)
  spin := by
    change Price 0 i.spin
    rcases hi.spin with e|e <;> rw [e] <;> dprice []
  level := by
    dsimp only [note, Alias.h]
    dprice s.weight_pos [(sign_cost (s.frame.lab ν).q).2, hl]

theorem note_D (hq : (s.frame.lab ν).q ≠ 0) :
    D s z (note s w k ν i) =
      s.Λ ((s.frame.lab ν).note i) - s.c * (s.frame.lab ν).q * (z - (s.frame.lab ν).pitch)^2 := by
  dsimp only [D, lab, note, Alias.freq, Alias.j, Alias.g, Alias.h, Plane.Λ, Label.note,
    Note.key, Plane.baseKey, Note.flat, Reed.B, Reed.q, Reed.spin, Reed.level, Label.pitch]
  field_simp
  karith

end

/-- The alias of a single carrier at prescribed voice. -/
def carrier (s : Stage) (f : m.Tuning) (i : m.Wave) : Alias m :=
  note s (Word.one i) 0 (f i).1 ((m.album f).voice i)

def UnitSpin (a : Alias m) := a.g = 1 ∨ a.g = -1

namespace End
variable (r : End s m f)
include r

theorem carrier_unit (i) : UnitSpin (carrier s f i) :=
  (r.geography.voice_valid i).spin

theorem carrier_rings {i} (h : Price (sniff s) (z - (m.chart s f i).pitch)) :
    Rings s f z (carrier s f i) := by
  unfold carrier
  refine ⟨note_legal (r.geography.voice_valid i) ?_ .zero ?_, ?_⟩
  · exact (r.shelf.level i).mono (by eprice [s.weight_pos])
  · erw [Book.charge, Word.one_dot, s.sound_zero, Prod.mk_zero_zero, add_zero]
    rfl
  rw [note_D (r.shelf.q_pos i).ne']
  change Price _ (s.Λ ((m.album f).note s i) -
    s.c * (m.chart s f i).q * (z - (m.chart s f i).pitch)^2)
  dprice s.weight_pos [r.tuned i, h, r.bounds.c.price, r.shelf.q_cost i]

end End

/-! ## Building the library -/

open scoped ZoomCalc.Tablet
namespace Tests

/-- Nominal polynomial coefficients: constant part for a library test.
The full polynomial also has a variable part: `w` applied to the carrier
quadratics on the rack. -/
def fixed (s : Stage) (w : Word m.Wave) (k : Beat) (t g h : K) : Tri :=
  ((shiftB s k, 0), -(s.τ*s.sound k + t + g*s.Ω + h*s.Φ/2 - w.dot (m.spinTax s))/s.c)

/-- Enough integers for each parameter in an alias. -/
abbrev radius (s : Stage) := n s 230.42
abbrev Box (s : Stage) := (Zed.floor (mon (-radius s))).set

theorem price (x : Box s) : Price (-radius s) x.val.val := by
  have h := Zed.mem_floor_iff.mp x.property
  exact (Price.mon _).of_abs_le (h.trans (le_abs_self _))

theorem box {x : K} (hi : IntK x) (hp : High (-radius s) x) :
    ∃ i : Box s, i.val.val = x :=
  ⟨⟨⟨x, hi⟩, Zed.mem_floor_iff.mpr hp.abs_lt_mon.le⟩, rfl⟩

/-- Tuple: wave word (by zone), beat, three integer shifts.
We overcount to get a liftable family. -/
abbrev Row (hw : m.Wired s) :=
  hw.zones × (Box s × Box s) × Box s × Box s × Box s

variable {hw : m.Wired s}

namespace Row
open scoped ZoomCalc.ZRead
variable (x : Row hw)
def w := x.1.val.word
def beat : Beat := (x.2.1.1.val, x.2.1.2.val)
def t := x.2.2.1.val.val
def g := x.2.2.2.1.val.val
def h := x.2.2.2.2.val.val

theorem t_price : Price (-radius s) x.t := price _
theorem g_price : Price (-radius s) x.g := price _
theorem h_price : Price (-radius s) x.h := price _
theorem beat_price : Price (-radius s) x.beat.pair :=
  price_prod_iff.mpr ⟨price _, price _⟩

def poly := fixed s x.w x.beat x.t x.g x.h

theorem lifts_w : Lifts (fun x : Row hw => x.w) :=
  LiftsOn.id.fst.val.ink_word

theorem lifts_poly (ht : Lifts (m.spinTax s)) :
    Lifts (fun x : Row hw => x.poly) := by
  have a : Lifts (fun x : Row hw => x.beat) :=
    .pair LiftsOn.id.snd.fst.fst.val LiftsOn.id.snd.fst.snd.val
  have b : Lifts (fun x : Row hw => x.t) := Zed.lifts_val_iff.mpr LiftsOn.id.snd.snd.fst.val
  have c : Lifts (fun x : Row hw => x.g) := Zed.lifts_val_iff.mpr LiftsOn.id.snd.snd.snd.fst.val
  have d : Lifts (fun x : Row hw => x.h) := Zed.lifts_val_iff.mpr LiftsOn.id.snd.snd.snd.snd.val
  have e : Lifts (fun x : Row hw => x.w.dot (m.spinTax s)) :=
    lifts_w.word_dot (f := fun _ => m.spinTax s) (ht.comp (.snd .id) (Set.mapsTo_univ ..))
  unfold poly fixed shiftB
  simp only [div_eq_mul_inv]
  zread [s.lifts_sound a, b, c, d, e]

theorem poly_price (hs : s.Valid) (hb : s.toPlane.Bounds)
    (ht : ∀ i, Price (-s.bandN) (m.spinTax s i)) :
    Price (-rangeCost s) x.poly := by
  unfold poly fixed shiftB
  dprice s.weight_pos [hs.price_sound x.beat_price, x.t_price, x.g_price, x.h_price,
    Fab.price_dot x.w (fun i _ => ht i), α_price s, τ_price hs, ct_price hs,
    hb.c.exactPrice, hb.Ω.price, hb.Φ.price]

end Row

def library (hw : m.Wired s) : Library m where
  Index := Tablet.of (Row hw)
  word := Row.w
  const := Row.poly

theorem valid (hs : s.Valid) (hb : s.toPlane.Bounds) {y : m.Chart} (hy : m.Shelf s y) :
    (library hy.static.toWired).Valid s where
  lifts_word := Row.lifts_w
  lifts_const := Row.lifts_poly hy.spinTax_lifts
  box _ := Row.poly_price _ hs hb (hy.spinTax_price hb)
  count := by
    change Price _ (tabCard (Row _))
    simp only [Row, tabCard_prod]
    have h : Price (-radius s) (tabCard (Box s)) :=
      Zed.count_floor_price (by eprice [s.weight_pos])
    dprice s.weight_pos [h, hy.static.price_zones hy.static.usable.size]

theorem includes {w : Ink m.Wave} (hz : m.Zone s w)
    (ha : Legal s f a) (he : a.w = w.word)
    {t : K} (hi : IntK t) (hp : High (-radius s) t) :
    ∃ i : (library hw).Index, (library hw).word i = a.w ∧
      (library hw).const i = fixed s a.w a.beat t a.g a.h := by
  obtain ⟨u, hu⟩ := box hi hp
  obtain ⟨v, hv⟩ := box (s := s) ha.gint (by dprice s.weight_pos [ha.spin])
  obtain ⟨p, hp⟩ := box (s := s) ha.hint (by dprice s.weight_pos [ha.level])
  have kk := Beat.mem_box_of_price (w := -radius s) ha.allows.2 (by eprice [s.weight_pos])
  rw [he, ← hu, ← hv, ← hp]
  exact ⟨(⟨_, hz⟩, (⟨_, kk.1⟩, ⟨_, kk.2⟩), u, v, p), rfl, rfl⟩

end Tests

/-! ## Calibration

Attached to a hard alias resonance (of sufficient strength)
is an entry in the library. At
the actual rack its polynomial gives the divisor, up to a
constant error of very high valuation (and normalization by
`-1/c`). -/

namespace End

/-- Return shift in library coordinates: use the key rather than label
twist as the origin for each carrier. -/
def token (s : Stage) (f : m.Tuning) (a : Alias m) :=
  (lab s a).ell + a.j - s.τ*s.sound a.beat - a.w.dot (fun i => (f i).2)

omit [Request] [Design] [Forecast] in
theorem int_dot {X : Type} (w : Word X) {q : X → K} (h : ∀ i, IntK (q i)) :
    IntK (w.dot q) := by
  let G : AddSubgroup K := {
    carrier := IntK, zero_mem' := IntK.zero,
    add_mem' := IntK.add, neg_mem' := IntK.neg }
  exact G.sum_mem (fun i _ => G.zsmul_mem (show q i ∈ G from h i) (w i))

variable (r : End s m f)
include r

theorem int_token (h : Legal s f a) : IntK (token s f a) := by
  let label i := (s.frame.lab (f i).1).ell
  have e : (s.frame.lab ((m.album f).charge a.w)).2 = a.w.dot label :=
    a.w.map_dot ((AddMonoidHom.snd _ _).comp (labHom s.frame)) _
  rw [token, h.lab_eq]
  change IntK ((_ + s.τ*s.sound a.beat) + _ - _ - _)
  rw [e, add_right_comm, add_sub_cancel_right, add_comm,
    ← sub_sub_eq_add_sub, ← Word.dot_sub]
  exact h.jint.sub (int_dot _ r.twist)

theorem token_in (ha : Rings s f z a) (hz : Price (-fieldOfView s) z) :
    High (-Tests.radius s) (token s f a) := by
  have hk (i) : Price (-3*s.pitchR) (f i).2 := by
    dprice s.weight_pos [r.key_approx i, r.shelf.key_price r.bounds i]
  rw [token, show (lab s a).ell + a.j =
    D s z a - s.c*(2*z*(lab s a).b - z^2*(lab s a).q) - a.h*s.Φ/2 - a.g*s.Ω by
    dsimp only [D]; karith]
  dprice s.weight_pos [ha.small, ha.level, ha.spin, r.bounds.c.price,
    r.bounds.Ω.price, r.bounds.Φ.price, τ_price r.valid, r.coord ha.toLegal, hz,
    r.valid.price_sound ha.allows.2, Fab.price_dot a.w (fun i _ => hk i)]

/-- Small sum of key mismatches along a word. -/
theorem err (w : Word m.Wave) :
    Price (s.fy 0.20)
      (w.dot (fun i => (f i).2) - (-s.c * (w.dot (rack (m.chart s f))).2 - w.dot (m.spinTax s))) := by
  change Price _ (_ - (((AddMonoidHom.mulLeft (-s.c)).comp
    (AddMonoidHom.snd Coord K)) _ - _))
  rw [Word.map_dot, ← Word.dot_sub, ← Word.dot_sub]
  apply Fab.price_dot
  intro i _
  change Price _ ((f i).2 - (-s.c * (m.chart s f i).cone - _))
  rw [← Shop.baseKey_eq (r.shelf.q_pos i)]
  exact r.key_approx i

abbrev lib := Tests.library r.static.toWired
abbrev poly (i : r.lib.Index) := r.lib.poly (m.chart s f) i

theorem calibrated (ha : Hard s f a) (hz : Price (-fieldOfView s) z)
    (hs : Price (sniff s) (D s z a)) :
    ∃ i : r.lib.Index, r.lib.word i = a.w ∧ Low 0 (r.poly i).1.q ∧
      slope (r.poly i) z = B s z a ∧
      Price (s.fy 0.20) (D s z a + s.c * val z (r.poly i)) := by
  obtain ⟨i, hi, hc⟩ := Tests.includes (hw := r.static.toWired) (r.shelf.zone ha.len ha.loc)
    ha.toLegal a.w.word_ink.symm (r.int_token ha.toLegal) (r.token_in ⟨ha.toLegal, hs⟩ hz)
  have e : r.poly i = Tests.fixed s a.w a.beat (token s f a) a.g a.h +
      a.w.dot (rack (m.chart s f)) := by rw [poly, Library.poly, Library.variation, hi, hc]
  have eq : (r.poly i).1 = (lab s a).1 := by
    rw [ha.coord, e, Prod.fst_add, add_comm]
    exact congrArg (· + _) (a.w.map_dot (AddMonoidHom.fst Coord K) (rack _))
  refine ⟨i, hi, by rw [eq]; exact r.q ha, by rw [slope, eq]; rfl, ?_⟩
  rw [val_eq, eq, e, Prod.snd_add]
  refine Eq.mp (congrArg (Price _) ?_) (r.err a.w)
  dsimp only [D, Tests.fixed, token, Label.b, Label.q, Coord.b, Coord.q]
  simp only [mul_add, mul_sub, mul_div_cancel₀ _ r.bounds.c.ne]
  karith

theorem register (ha : Hard s f a) (hz : Price (-fieldOfView s) z)
    {p : ℝ} (hs : Price p (D s z a)) (ps : sniff s ≤ p) (pt : p ≤ s.fy 0.20) :
    ∃ i : r.lib.Index, r.lib.word i = a.w ∧ Low 0 (r.poly i).1.q ∧
      slope (r.poly i) z = B s z a ∧ Price p (val z (r.poly i)) := by
  obtain ⟨i, u, v, w, e⟩ := r.calibrated ha hz (hs.mono ps)
  refine ⟨i, u, v, w, ?_⟩
  zprice [hs, e.mono pt, r.bounds.c.exactPrice]

theorem critical {t : Bool} {u h : ℝ} (g : r.lib.Critical s (m.chart s f) t u h)
    (ps : sniff s ≤ 1.5*u) (pt : 1.5*u ≤ s.fy 0.20)
    (ha : Hard s f a) (hz : Price (-fieldOfView s) z)
    (hs : Price (1.5*u) (D s z a)) (hb : Price u (B s z a))
    {d} (ht : Tangent (m.chart s f) t d) (hd : ∀ i, Price (-h) (d i)) :
    High h (val z (a.w.dot d)) := by
  obtain ⟨i, he, hq, he', hv⟩ := r.register ha hz hs ps pt
  rw [← he'] at hb
  rw [← he]
  exact g _ _ (by dprice s.weight_pos [hz]) hq hv hb _ ht hd

end End

/-! ## Reading aliases by integer samples

Selecting a permissible integer sample along the carriers supplies a test
motion: the quadratic evaluations of the tangent are the samples
themselves. Thus we can test an alias by pairing its word with such
samples.

The motion construction cannot prescribe arbitrary samples where
the carrier pitch is very near z. But this exception can happen
only once, by pitch separation. We handle it by a rank-one correction,
in effect sacrificing just one test. -/

structure Final (s : Stage) (m : Shop) (f : m.Tuning) : Prop extends End s m f where
  ready : Ready s (m.chart s f)
  sieve : toEnd.lib.Sieve s (m.chart s f)

abbrev cap (s : Stage) := (1 + depth s) + (1 + depth s)*(1 + depth s)

/-- Through this length we may budget a rank-one correction. -/
abbrev margin (s : Stage) := s.m.v 241.65

theorem margin_ok : margin s + margin s * (1 + depth s) ≤ horizon s := by
  unfold horizon
  eprice []

def Regular (s : Stage) (f : m.Tuning) (z : K) (i : m.Wave) :=
  Low (n s 230.47) (z - (m.chart s f i).pitch)

structure Sample (s : Stage) (f : m.Tuning) (z : K) (v : m.Wave → ℤ) : Prop where
  readout : m.rig.readout v = 0
  cost (i) : (v i).natAbs ≤ cap s
  regular (i) : v i ≠ 0 → Regular s f z i

def Blind (s : Stage) (f : m.Tuning) (z : K) (a : Alias m) :=
  ∀ v, Sample s f z v → a.w.dot v = 0

section
omit [Zoom] [Request] [Design] [Forecast]
variable {X : Type} (w : Word X)

theorem dot_bound {v : X → ℤ} {p : ℕ} (h : ∀ i, (v i).natAbs ≤ p) :
    (w.dot v).natAbs ≤ w.len * p := by
  rw [Word.dot_def, Word.len_eq, Finset.sum_mul]
  refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [zsmul_eq_mul, Int.cast_id, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (h i)

theorem len_zsmul (k : ℤ) : Word.len (k • w) = k.natAbs * w.len := by
  by_cases hk : k = 0
  · simp [hk]
  rw [Word.len_eq, Word.len_eq, Finsupp.support_smul_eq hk, Finset.mul_sum]
  simp only [Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id, Int.natAbs_mul]

theorem dot_zsmul (k : ℤ) (v : X → ℤ) : w.dot (k • v) = k * w.dot v :=
  map_zsmul w.functional k v

theorem zsmul_dot (k : ℤ) (v : X → ℤ) : Word.dot (k • w) v = k * w.dot v :=
  map_zsmul (Word.eval v) k w

end

namespace Final

variable (r : Final s m f)
include r

theorem regular {j} (hj : ¬ Regular s f z j) {i} (hi : i ≠ j) :
    Regular s f z i := by
  have h : High (n s 230.47) (z - (m.chart s f j).pitch) := not_not.mp hj
  unfold Regular
  rw [← sub_add_sub_cancel z (m.chart s f j).pitch]
  dprice s.weight_pos [h, r.sieve.pitch _ _ hi]

/-- A signed pulse taking value one at `j`. -/
theorem anchor (j : m.Wave) :
    ∃ v, m.rig.readout v = 0 ∧ v j = (1 : ℤ) ∧ ∀ i, (v i).natAbs ≤ 1 + depth s := by
  classical
  have g := r.ready.rig
  by_cases h : j ∉ Set.range m.rig.pivot
  · exact ⟨_, g.readout_pulse j, by rw [Rig.pulse, m.rig.sensor_out h, Word.one_apply, ite_eq_left rfl],
      g.pulse_le j⟩
  obtain ⟨u, rfl⟩ := not_not.mp h
  let k : m.rig.Knob := ⟨1, by have := r.ready.spares; omega⟩
  let i := m.rig.tuner u k
  have ne : m.rig.pivot u ≠ i := fun e => by
    have := congrArg Fin.val (g.tuner_inj.mp e).2
    contradiction
  refine ⟨-m.rig.pulse i, ?_, ?_, fun l => by simpa using g.pulse_le i l⟩
  · rw [← zero_sub, Rig.readout_sub, Rig.readout_zero, g.readout_pulse, sub_self]
  · rw [Pi.neg_apply, Rig.pulse, g.sensor_on, Finsupp.sub_apply, Word.one_apply,
      ite_eq_right ne, g.own]
    rfl

/-- Blindness implies triviality up to a multiple of a single carrier.
Per `Clears.spin` the multiple, if needed, is determined by spin. -/
theorem blindness (ha : Rings s f z a) (hz : Price (-fieldOfView s) z)
    (hlen : a.w.len ≤ margin s) (blind : Blind s f z a) :
    Clears s a ∨ ∃ j, ∃ k : ℤ, Clears s (a - k • carrier s f j) := by
  have g := r.ready.rig
  by_cases every : ∀ i, Regular s f z i
  · left
    refine r.collapse ha hz ((hlen.trans (Nat.le_add_right ..)).trans margin_ok) ?_
    refine Finsupp.ext fun i => ?_
    rw [Rig.shadow_apply]
    exact blind _ ⟨g.readout_pulse i, fun l => (g.pulse_le i l).trans (Nat.le_add_right ..),
      fun i _ => every i⟩
  right
  obtain ⟨j, hj⟩ := not_forall.mp every
  have h : High (n s 230.47) (z - (m.chart s f j).pitch) := not_not.mp hj
  obtain ⟨v, hv, e, p⟩ := r.anchor j
  have s' := r.carrier_rings (i := j) (z := z) (by dprice s.weight_pos [h])
  refine ⟨j, a.w.dot v, r.collapse (ha.sub (s'.zsmul _)) hz ?_ ?_⟩
  · apply (Word.len_sub_le a.w (a.w.dot v • Word.one j)).trans
    rw [len_zsmul, Word.len_one, mul_one]
    exact (Nat.add_le_add hlen ((dot_bound _ p).trans (Nat.mul_le_mul_right _ hlen))).trans
      margin_ok
  refine Finsupp.ext fun i => ?_
  change m.rig.shadow (a.w - a.w.dot v • Word.one j) i = 0
  rw [Rig.shadow_apply, Word.sub_dot, zsmul_dot, Word.one_dot]
  rw [mul_comm, ← dot_zsmul, ← Word.dot_sub]
  -- The rank-one corrected pulse is a sample.
  refine blind _ ⟨?_, ?_, ?_⟩
  · rw [Rig.readout_sub, g.readout_pulse]
    have e' (k : ℤ) : m.rig.readout (k • v) = 0 := by
      funext u
      rw [Rig.readout, dot_zsmul]
      change k * m.rig.readout v u = 0
      rw [hv, Pi.zero_apply, mul_zero]
    rw [e', sub_self]
  · intro l
    rw [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    apply (Int.natAbs_sub_le ..).trans
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (g.pulse_le ..) (Nat.mul_le_mul (g.pulse_le ..) (p _))
  · intro l ne
    apply r.regular hj
    rintro rfl
    exact ne (by rw [Pi.sub_apply, Pi.smul_apply, e, zsmul_eq_mul, Int.cast_id, mul_one, sub_self])

theorem coefficient {j} {k : ℤ} (h : Clears s (a - k • carrier s f j)) :
    (k : K) = a.g ∨ (k : K) = -a.g := by
  have e : a.g = k • (carrier s f j).g := sub_eq_zero.mp h.spin
  rw [e, zsmul_eq_mul]
  rcases r.carrier_unit j with u|u
  · left; rw [u, mul_one]
  · right; rw [u, mul_neg_one, neg_neg]

theorem unit {j} {k : ℤ} (sg : UnitSpin a) (h : Clears s (a - k • carrier s f j)) :
    k = 1 ∨ k = -1 := by
  have c := r.coefficient h
  have p : (k : K) = 1 ∨ (k : K) = -1 := by
    rcases sg with e|e
    · rwa [e] at c
    · rw [e, neg_neg] at c
      exact c.symm
  exact_mod_cast p

theorem optical (ha : Rings s f z a) (hz : Price (-fieldOfView s) z)
    (hlen : a.w.len ≤ margin s) (blind : Blind s f z a) (opt : a.g = 0) :
    Clears s a := by
  rcases r.blindness ha hz hlen blind with h | ⟨j, k, h⟩
  · exact h
  · have c := r.coefficient h
    rw [opt, neg_zero, or_self, Int.cast_eq_zero] at c
    rwa [c, zero_smul, sub_zero] at h

omit r in
theorem not_clears (ha : Hard s f a) (h : Clears s a) : False := by
  obtain ⟨_, _, _, he⟩ := h.slow
  exact ha.ne (by rw [he])

/-! ### Testing with samples -/

theorem signal (hz : Price (-fieldOfView s) z) {v} (hv : Sample s f z v) :
    ∃ d, Tangent (m.chart s f) false d ∧ (∀ i, Price (-(h₂ s)) (d i)) ∧
    ∀ w : Word m.Wave, val z (w.dot d) = (↑(w.dot v) : K) := by
  have em (w : Word m.Wave) : w.dot (fun i => (v i : K)) = (↑(w.dot v) : K) :=
    (w.map_dot (Int.castAddHom K) v).symm
  have e : m.rig.readout (fun i => (v i : K)) = 0 := by
    funext j
    rw [Rig.readout, em]
    change (↑(m.rig.readout v j) : K) = 0
    rw [hv.readout, Pi.zero_apply, Int.cast_zero]
  obtain ⟨d, ht, hp, he⟩ := r.ready.signal (z := z) (by dprice s.weight_pos [hz]) e
    (fun i => Price.intCast _) (fun i h => hv.regular i (by exact_mod_cast h))
  refine ⟨d, ht, fun i => by dprice s.weight_pos [hp i], fun w => ?_⟩
  rw [val_dot, funext he, em]

omit r [Request] [Design] [Forecast] in
theorem low_int {k : ℤ} (hk : k ≠ 0) : Low 0 (k : K) :=
  Zed.low_val (x := ⟨k, IntK.intCast k⟩) (fun h => hk (Int.cast_eq_zero.mp (congrArg Zed.val h)))

theorem blind (ha : Hard s f a) (hz : Price (-fieldOfView s) z)
    (hs : Price (1.5*u₂ s) (D s z a)) (hb : Price (u₂ s) (B s z a)) :
    Blind s f z a := by
  intro v hv
  obtain ⟨_, ht, hd, he⟩ := r.signal hz hv
  have hi := r.critical r.sieve.loose (by eprice [s.weight_pos]) (by eprice [s.weight_pos])
    ha hz hs hb ht hd
  rw [he] at hi
  by_contra ne
  exact low_int ne (by dprice s.weight_pos [hi])

end Final

/-! ## Optical resonances -/

structure Light (s : Stage) (f : m.Tuning) (z : K) (a : Alias m) : Prop
    extends Hard s f a where
  opt : a.g = 0
  range : Price (-fieldOfView s) z
  small : Price (950*E s) (D s z a)

theorem Light.rings (ha : Light s f z a) : Rings s f z a :=
  ⟨ha.toLegal, by dprice s.weight_pos [ha.small]⟩

theorem shorter : s.storeCap ≤ margin s := by eprice []

namespace Final
variable (r : Final s m f)
include r

theorem detects (ha : Light s f z a) : ¬ Blind s f z a :=
  fun h => not_clears ha.toHard (r.optical ha.rings ha.range (ha.len.trans shorter) h ha.opt)

/-- Optical resonances are transverse: otherwise all samples
would be silent by the critical-point part of the sieve. -/
theorem slope_low (ha : Light s f z a) : Low (4*E s) (B s z a) := fun h =>
  r.detects ha (r.blind ha.toHard ha.range (by dprice s.weight_pos [ha.small]) h.price)

section
variable (ha : Light s f z a) (hb : Light s f z b)
include ha hb

theorem sample_ratio {v} (hv : Sample s f z v) :
    High (h₃ s) (B s z a * ↑(b.w.dot v) - B s z b * ↑(a.w.dot v)) := by
  obtain ⟨i, e, q, l, x⟩ := r.register ha.toHard ha.range ha.small
    (by eprice [s.weight_pos]) (by eprice [s.weight_pos])
  obtain ⟨j, e', -, l', x'⟩ := r.register hb.toHard hb.range hb.small
    (by eprice [s.weight_pos]) (by eprice [s.weight_pos])
  have low := l.symm ▸ r.slope_low ha
  obtain ⟨d, t, p, g⟩ := r.signal ha.range hv
  rw [← l, ← l', ← e, ← e', ← g, ← g]
  exact r.sieve.cross i j z (by dprice s.weight_pos [ha.range]) q low x x' d t
    (fun i => by dprice s.weight_pos [p i])

/-- Mixed samples have zero determinant, by integrality. -/
theorem det {v u} (hv : Sample s f z v) (hu : Sample s f z u) :
    a.w.dot v * b.w.dot u - b.w.dot v * a.w.dot u = 0 := by
  by_contra ne
  apply ((r.slope_low ha).mul (low_int ne))
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul]
  rw [show _ * (_ - _) =
    ↑(a.w.dot v) * (B s z a * ↑(b.w.dot u) - B s z b * ↑(a.w.dot u)) -
    ↑(a.w.dot u) * (B s z a * ↑(b.w.dot v) - B s z b * ↑(a.w.dot v)) from ?_]
  · dprice s.weight_pos [r.sample_ratio ha hb hu, r.sample_ratio ha hb hv]
  · karith

/-- The two optical aliases are proportional (up to slow sideband). -/
theorem relation : ∃ k l : ℤ, k ≠ 0 ∧ Clears s (k • b - l • a) := by
  have h := r.detects ha
  unfold Blind at h
  push Not at h
  obtain ⟨v, hv, ne⟩ := h
  refine ⟨_, b.w.dot v, ne, r.optical ((hb.rings.zsmul _).sub (ha.rings.zsmul _))
    ha.range ?_ ?_ ?_⟩
  · have bd (w : Word m.Wave) (h : w.len ≤ s.storeCap) :=
      (dot_bound w hv.cost).trans (Nat.mul_le_mul_right _ h)
    apply (Word.len_sub_le (a.w.dot v • b.w) (b.w.dot v • a.w)).trans
    rw [len_zsmul, len_zsmul]
    exact (Nat.add_le_add (Nat.mul_le_mul (bd _ ha.len) hb.len)
      (Nat.mul_le_mul (bd _ hb.len) ha.len)).trans (by eprice [])
  · intro u hu
    change Word.dot (a.w.dot v • b.w - b.w.dot v • a.w) u = 0
    rw [Word.sub_dot, zsmul_dot, zsmul_dot, r.det ha hb hv hu]
  · change a.w.dot v • b.g - b.w.dot v • a.g = 0
    rw [ha.opt, hb.opt, smul_zero, smul_zero, sub_zero]

theorem lattice :
    a.freq.2 * b.j = b.freq.2 * a.j ∧ a.freq.2 * b.h = b.freq.2 * a.h ∧
    Price (s.fy 100) (a.freq.2 * b.freq.1 - b.freq.2 * a.freq.1) := by
  obtain ⟨k, l, hk, h⟩ := r.relation ha hb
  obtain ⟨i, u, v, e⟩ := h.slow
  have q : (k : K)*b.freq.2 - l*a.freq.2 = 0 := by
    simpa only [zsmul_eq_mul] using
      (show k • b.freq.2 - l • a.freq.2 = 0 from congrArg Prod.snd e)
  have ne := (low_int hk).ne_zero
  have g {x y : K} (t : k • y - l • x = 0) : a.freq.2 * y = b.freq.2 * x := by
    rw [zsmul_eq_mul, zsmul_eq_mul] at t
    apply mul_left_cancel₀ ne
    karith [t * a.freq.2, q * x]
  refine ⟨g h.shift, g h.level, ?_⟩
  have c : k • b.freq.1 - l • a.freq.1 = s.sound i := congrArg Prod.fst e
  rw [zsmul_eq_mul, zsmul_eq_mul] at c
  rw [show _ - _ = a.freq.2 * s.sound i / k from ?_]
  · dprice s.weight_pos [r.axial ha.toLegal, r.valid.price_sound_slow u v.2, low_int hk]
  · rw [eq_div_iff ne]
    karith [c * a.freq.2, q * a.freq.1]

end

end Final

theorem of_hit {ν : Freq} {j h : K} (hit : Ray.Hit s (m.album f).toBook m.crew z ν j h) :
    ∃ a, Light s f z a ∧ a.freq = ν ∧ a.j = j ∧ a.h = 2*h := by
  obtain ⟨w, hw, hl, -, i, hi, hp, e⟩ := hit.witness
  let k : Beat := (⟨i, hi⟩, 0)
  let a : Alias m := (w.word, k, ν, j, 0, 2*h)
  have L : Legal s f a := by
    refine ⟨?_, ⟨fun _ => rfl, price_prod_iff.mpr ⟨?_, Price.zero⟩⟩,
      Price.zero, hit.jint, IntK.zero, int2.mul hit.hint, Price.zero, ?_⟩
    · have : s.sound k = i * s.fast := add_eq_left.mpr (zero_mul _)
      simpa only [← this] using e
    · change Price _ i
      dprice s.weight_pos [hp]
    · change Price _ (2*h)
      dprice s.weight_pos [hit.h_price]
  refine ⟨a, ⟨L.hard (w := w) rfl (hw.trans (by eprice [])) hl hit.hard,
    rfl, by dprice s.weight_pos [hit.y_price], ?_⟩, rfl, rfl, rfl⟩
  rw [show D s z a = Ray.divisor s z ν j h by
    dsimp only [D, lab, a, Alias.freq, Alias.j, Alias.g, Alias.h, Ray.divisor]
    karith]
  dprice s.weight_pos [hit.small]

namespace Final
variable (r : Final s m f)
include r

theorem wheel : Ray.Wheel s (m.album f).toBook m.crew where
  slope h := by
    obtain ⟨a, ha, rfl, -⟩ := of_hit h
    rw [mul_comm (Label.q _)]
    exact (r.slope_low ha).mono (by eprice [s.weight_pos])
  pair h h' := by
    obtain ⟨a, ha, rfl, rfl, e⟩ := of_hit h
    obtain ⟨b, hb, rfl, rfl, e'⟩ := of_hit h'
    obtain ⟨u, v, w⟩ := r.lattice ha hb
    rw [e, e'] at v
    exact ⟨u, by karith [v], w⟩

/-! ## Vacuum gaps -/

/-- If a vacuum gap fails, record the resonance. -/
theorem fails {w : Ink m.Wave} {k : Beat} {ν : Freq} {u : ℝ}
    (hw : w.card ≤ s.storeCap) (hl : (m.album f).Local s w)
    (hk : s.Allows s.gapWidth k)
    (he : ν = (m.album f).charge w.word + (s.sound k, 0))
    (hn : ν.2 ≠ 0) (hf : ¬ s.Gap (s.frame.lab ν) u) :
    ∃ a, Hard s f a ∧ a.freq = ν ∧ a.w = w.word ∧ a.beat = k ∧
      UnitSpin a ∧ Price u (D s (lab s a).pitch a) := by
  unfold Stage.Gap Low at hf
  push Not at hf
  obtain ⟨i, hi, hp, h⟩ := hf
  let a := note s w.word k ν i
  have hard : Hard s f a := (note_legal hi hp hk he).hard rfl hw hl hn
  refine ⟨a, hard, rfl, rfl, rfl, hi.spin, ?_⟩
  change Price u (D s (s.frame.lab ν).pitch (note s w.word k ν i))
  rw [note_D (ν:=ν) (r.q hard).ne_zero, sub_self, sq, zero_mul, mul_zero, sub_zero]
  exact h.price

def Slot (s : Stage) (f : m.Tuning) (ν : Freq) :=
  ∃ i k, k.1 = 0 ∧ s.Allows s.gapWidth k ∧
    ν = (m.album f).letterFreq i + (s.sound k, 0)

/-- General vacuum gap, except possibly on slow sidebands of carriers. -/
theorem gap {w : Ink m.Wave} {k : Beat} {ν : Freq}
    (hw : w.card ≤ s.storeCap) (hl : (m.album f).Local s w)
    (hk : s.Allows s.gapWidth k)
    (he : ν = (m.album f).charge w.word + (s.sound k, 0)) (hn : ν.2 ≠ 0) :
    s.Gap (s.frame.lab ν) s.rawGap ∨ Slot s f ν := by
  refine or_iff_not_imp_left.mpr (fun hf => ?_)
  obtain ⟨a, ha, rfl, -, -, sg, p⟩ := r.fails hw hl hk he hn hf
  have hz := r.pitch ha
  have bl := r.blind ha hz (by dprice s.weight_pos [p]) (by rw [r.at_pitch ha]; exact Price.zero)
  rcases r.blindness ⟨ha.toLegal, by dprice s.weight_pos [p]⟩ hz (ha.len.trans shorter) bl
    with c|⟨j, l, c⟩
  · exact (not_clears ha c).elim
  obtain ⟨u, h1, hu, e⟩ := c.slow
  rcases r.unit sg c with rfl|rfl
  · exact ⟨(1, j), u, h1, hu, eq_add_of_sub_eq' e⟩
  · exact ⟨(-1, j), u, h1, hu, eq_add_of_sub_eq' e⟩

/-! ## Two-letter gap

This is requested on a larger divisor scale so we need the strict
plank, with bond constraints active in the permissible tangents.
Handle it by the pin motions. -/

section
variable {i j : m.Wave} {k l : ℤ}

omit r [Request] [Design] [Forecast] in
def pair (i j : m.Wave) (k l : ℤ) : Word m.Wave := Finsupp.single i k + Finsupp.single j l

omit r in
theorem pair_coord (ha : Legal s f a) (w : a.w = pair i j k l) (c : a.beat = 0) :
    (lab s a).1 = k • m.chart s f i + l • m.chart s f j := by
  rw [ha.coord, w, pair, Word.add_dot, Word.single_dot, Word.single_dot,
    c, shiftB, s.sound_zero, mul_zero, mul_zero, Prod.mk_zero_zero, add_zero]

/-- Difference formula off the first carrier pitch. -/
theorem off_first (ha : Hard s f a)
    (e : (lab s a).1 = k • m.chart s f i + l • m.chart s f j) :
    (lab s a).pitch - (m.chart s f i).pitch =
      l * (m.chart s f j).q * ((m.chart s f j).pitch - (m.chart s f i).pitch) /
      (lab s a).q := by
  rw [eq_div_iff (r.q ha).ne_zero, sub_mul, div_mul_cancel₀ _ (r.q ha).ne_zero, Label.b, Label.q,
    e, Prod.fst_add, Prod.snd_add]
  simp only [Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul]
  karith [Coord.pitch_mul (r.shelf.q_pos i).ne' * (k : K),
    Coord.pitch_mul (r.shelf.q_pos j).ne' * (l : K)]

/-- Difference formula off the daughter pitch in the sum case. -/
theorem off_daughter (ha : Hard s f a)
    (e : (lab s a).1 = k • m.chart s f i + k • m.chart s f (m.bond i)) :
    (lab s a).pitch - daughter (m.chart s f) i =
      2 * k * (m.chart s f i).q * ((m.chart s f i).pitch - daughter (m.chart s f) i) /
      (lab s a).q := by
  rw [eq_div_iff (r.q ha).ne_zero, sub_mul, div_mul_cancel₀ _ (r.q ha).ne_zero, Label.b, Label.q,
    e, Prod.fst_add, Prod.snd_add]
  simp only [Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul]
  have h := Coord.pitch_mul (r.ready.pair i).symm.diff.ne
  change daughter _ i * (_ - _) = _ - _ at h
  karith [Coord.pitch_mul (r.shelf.q_pos i).ne' * (k : K), h * (k : K)]

/-- Distinct letters (distinct carrier indices).
A strict tangent with a strong response. -/
theorem distinct (ha : Hard s f a) (w : a.w = pair i j k l) (c : a.beat = 0)
    (hk : k ≠ 0) (hl : l ≠ 0) (ne : i ≠ j) (ok : m.bond i ≠ j ∨ k = l)
    (sm : Price s.pairGap (D s (lab s a).pitch a)) : False := by
  have high {d} (ht : Tangent (m.chart s f) true d) (hd : ∀ u, Price (-2*fee s) (d u))
      (dj : d j = 0) : High (h₁ s) (k * val (lab s a).pitch (d i)) := by
    have u := r.critical r.sieve.strict (by eprice [s.weight_pos]) (by eprice [s.weight_pos])
      ha (r.pitch ha) (by dprice s.weight_pos [sm]) (by rw [r.at_pitch ha]; exact Price.zero)
      ht (fun i => by dprice s.weight_pos [hd i])
    rwa [w, pair, Word.add_dot, Word.single_dot, Word.single_dot, dj, smul_zero, add_zero,
      map_zsmul, zsmul_eq_mul] at u
  have e := pair_coord ha.toLegal w c
  have gap := r.off_first ha e
  have q := r.coord ha.toLegal
  by_cases bond : m.bond i = j
  · subst j
    have := ok.resolve_left (not_not.mpr rfl)
    subst l
    obtain ⟨d, t, p, g, u⟩ := r.ready.pin_two ne
    have h := high t p u
    rw [g, val_two, r.off_daughter ha e, gap] at h
    revert h
    change Low _ _
    dprice s.weight_pos [low_int hk, r.sieve.pitch _ _ ne, q, r.q ha,
      r.shelf.q_cost i, r.shelf.q_cost (m.bond i), r.ready.low i]
  · obtain ⟨d, t, p, g, u⟩ := r.ready.pin_root ne (Ne.symm bond)
    have h := high t p u
    rw [g, val_root, gap] at h
    revert h
    change Low _ _
    dprice s.weight_pos [low_int hk, low_int hl, r.sieve.pitch _ _ ne, q, r.q ha, r.shelf.q_cost j]

/-- On repetition the pitch is the carrier pitch. Spin rules out resonance. -/
theorem repetition (ha : Hard s f a) (w : a.w = pair i i k l) (c : a.beat = 0)
    (hk : k = 1 ∨ k = -1) (hl : l = 1 ∨ l = -1) (sg : UnitSpin a)
    (sm : Price s.pairGap (D s (lab s a).pitch a)) : False := by
  have hz : Price (sniff s) ((lab s a).pitch - (m.chart s f i).pitch) := by
    rw [r.off_first ha (pair_coord ha.toLegal w c), sub_self, mul_zero, zero_div]
    exact Price.zero
  have h : Rings s f (lab s a).pitch a := ⟨ha.toLegal, by dprice s.weight_pos [sm]⟩
  have hw : (a - (k+l) • carrier s f i).w = 0 := by
    change a.w - (k+l) • Word.one i = 0
    rw [w, pair, Word.one, Finsupp.smul_single, ← Finsupp.single_add, zsmul_eq_mul,
      Int.cast_id, mul_one, sub_self]
  have := r.unit sg (r.collapse (h.sub ((r.carrier_rings hz).zsmul (k+l))) (r.pitch ha)
    (by rw [hw, Word.len_zero]; exact Nat.zero_le _)
    (by rw [hw, Rig.shadow_zero]))
  omega

end

theorem nonres : (m.album f).Nonres s where
  gap _ _ hw hl hn hk := r.gap hw hl hk rfl (by rwa [Prod.snd_add, add_zero])
  gap_pair u v ok close := by
    have hl : (m.album f).Local s ({u} + {v}) :=
      (Book.Local.singleton _).add (Book.Local.singleton _) (by simpa using close)
    intro ν hn
    by_contra hf
    refine (r.fails ?hw hl .zero ?he hn hf).elim ?_
    · erw [Multiset.card_add]
      change 1 + 1 ≤ s.storeCap
      eprice []
    · erw [Ink.word_add, Book.charge_add, Book.charge_singleton, Book.charge_singleton,
        s.sound_zero, Prod.mk_zero_zero, add_zero]
    · rintro a ⟨ha, -, w, c, sg, sm⟩
      erw [Ink.word_add, Ink.word_singleton, Ink.word_singleton] at w
      by_cases e : u.2 = v.2
      · rw [e] at w
        have one (k : ℤˣ) : (k : ℤ) = 1 ∨ (k : ℤ) = -1 :=
          (Int.units_eq_one_or k).imp (congrArg _) (congrArg _)
        exact r.repetition ha w c (one _) (one _) sg sm
      · exact r.distinct ha w c u.1.ne_zero v.1.ne_zero e (ok.imp_right (congrArg _)) sm

end Final

/-! ## Construction -/

omit [Zoom] in
public theorem build [PlaneTheory] [GenericTheory] : GapTheory where
  perturb {_ s m t x} hs _ h := by
    have hb := hs.frame.plane.bounds
    have r : Staged s x :=
      ⟨⟨h.usable, h.bench, h.fixed.fastened, hb.κ.exactPrice.low, hb.c.price⟩, h.q_pos, h.paid⟩
    obtain ⟨y, hy, g⟩ := (Tests.valid hs hb (h.shelf hs)).ledger r
    refine ⟨y, hy, fun f hf => ?_⟩
    have fin : Final s m f := ⟨⟨h.finish hs hy hf, hs, hb⟩, (g f hf).1, (g f hf).2⟩
    exact ⟨fin.nonres, fin.wheel⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Fab.Gap.build

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Gap
