module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorBreeze
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Decoding hard harmonics

Decode a prism frequency as an optical packet on each active leg,
including any correction needed to center the diffraction. The
correction itself only builds soft wave factors. This file also
handles estimates for combining the legs (frequency gaps near the
optical belt).

* `Etching`: decoding the hand angle charges as a frequency, tilt
  and remainder, plus correction.
* `Mode`: legal mode at a point. When two layers overlap on
  one leg, we can package the slower as part of the packet for
  the faster.
* `Chorale`: through a family of such modes, including varying
  the dummy frequencies.
* `horn`: resulting packet per active leg.
* `Floor`, `Hall`: applying this construction for resolver certificates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell

set_option autoImplicit false
set_option genSizeOf false

-- Proof module; keep standard contract arguments.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped KArith RealArith

section

open ZoomCalc Set Profile

open scoped FastAdd FastOrder

variable [Zoom] {I I₀ : Type} [Reps I I₀] {P : Pad I}

/-- Hand contribution: frequency, tilt, remainder and correction. -/
abbrev Etching := K × KV 3 × Script × Script

namespace Etching

variable (e : Etching)

abbrev L := e.1
abbrev b := e.2.1
abbrev R := e.2.2.1
abbrev extra := e.2.2.2

def trace := partit e.L e.b + e.R - e.extra

theorem trace_zero : trace 0 = 0 := by
  simp [trace, L, b, R, extra, partit]

end Etching

theorem std_price {x} (h : StdZ x) : Price 0 x := by
  obtain ⟨n,rfl⟩ := h
  exact .intCast n

theorem std_int {x} (h : StdZ x) : IntK x := by
  obtain ⟨n,rfl⟩ := h
  exact .intCast n

theorem Level.sub {x y} (h : Level x) (k : Level y) : Level (x-y) :=
  show x.2.2 - y.2.2 = 0 by rw [h, k, sub_zero]

theorem curl_smul (x L : K) (b) :
    curl (x * L) (x • b) = x • curl L b := by
  unfold curl
  ext i j
  · simp
  · simp
  · simp only [Prod.smul_mk, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm x _ x]
    by_cases h : x = 0
    · simp [h]
    rw [mul_assoc, mul_div_mul_left _ _ h, mul_div_assoc]

structure Strong (d : Day) (c : Concert) (u : Bool) (e : Etching) : Prop where
  exact_L : ExactPrice (-1) e.L
  spectrum : ∃ x ∈ d.now.spectrum u, e.L = mon (-1) * x
  tilt : Price (-51/100) e.b
  r : Price (-12/100) e.R
  correction : Price (-c.rate) e.extra
  focus : Level (e.R - curl e.L e.b)
  light : c.guest = true → Level e.trace

theorem Strong.price {d c u e} (h : Strong d c u e) (ok : c.Ok) :
    Price (-1) e.trace :=
  ((Catalyst.price_partit h.exact_L.price (h.tilt.mono (by rarith))).add
    (h.r.mono (by rarith))).sub (h.correction.mono (by rarith [ok.rate.2]))

section

variable (d : Day) (m : WSlot K) (a : Fin 2 → K)

def tunedHz : K := ∑ i, a i • d.now.hz 1 m i.castSucc
def tunedTilt : KV 3 := ∑ i, a i • incline d.now 1 m i.castSucc
def tunedCurl : Script := curl (tunedHz d m a) (tunedTilt d m a)
def tunedExtra (c : Concert) : Script :=
  if c.shelter m = none then tunedCurl d m a else 0
def slip (c : Concert) : Script :=
  slant 1 m (tunedHz d m a) + ∑ i, a i • d.overhang c m i

def carving (c : Concert) : Etching :=
  (tunedHz d m a, tunedTilt d m a, slip d m a c + tunedExtra d m a c, tunedExtra d m a c)

end

structure Keyed (d : Day) (c : Concert) (m : WSlot K) (a : Fin 2 → K) : Prop where
  mem : m ∈ d.venue
  active : ∃ l, c.Active l m
  std : ∀ i, StdZ (a i)
  nz : a ≠ 0
  single {i} : c.shelter m = some i → ∃ x : K, a = x • charge i

variable [Catalyst.Theory] [WindowTheory] [SpoolTheory] [PorchTheory]
  [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [Profile.Theory]

namespace Keyed

variable {d : Day} (h : d.Sound) {m : WSlot K} {a : Fin 2 → K}
  {c : Concert} (g : Keyed d c m a)

theorem trace_eq : (carving d m a c).trace = ∑ i, a i • d.stanza c m i := by
  rw [Etching.trace, carving]
  simp only [Etching.L, Etching.b, Etching.R, Etching.extra, slip]
  simp only [Day.stanza, plain, smul_add, Finset.sum_add_distrib, bare_mix,
    tunedHz, tunedTilt]
  rw [← add_assoc, add_sub_cancel_right, ← add_assoc]
  rfl

theorem freq : tunedHz d m a =
    mon (-1) * (Catalyst.combo (a 0) (a 1) * d.now.rate m.z m.dil) := by
  simp [tunedHz, Catalyst.combo, Catalyst.hz, Catalyst.tone, lambda]
  ring

include g

theorem exact_combo : ExactPrice 0 (Catalyst.combo (a 0) (a 1)) :=
  Catalyst.Theory.triad.combo_exact (std_int (g.std _)) (std_int (g.std _))
    (std_price (g.std _)) (std_price (g.std _))
    (by
      by_contra! k
      exact g.nz (funext fun i => by fin_cases i; exact k.1; exact k.2))

include h

theorem exactHz : ExactPrice (-1) (tunedHz d m a) := by
  rw [freq]
  have t := h.bell_now.slot g.mem
  simpa only [add_zero] using
    (ExactPrice.mon (-1)).mul (g.exact_combo.mul ⟨t.rate_sharp h.sharp, t.rate_low⟩)

theorem priceTilt : Price (-pitchRate m.index / 2 - 1/2) (tunedTilt d m a) :=
  .sum fun i _ =>
    ((std_price (g.std _)).smul ((h.bell_now.slot g.mem).price_incline _)).mono (by rarith)

theorem priceCurl : Price (-pitchRate m.index) (tunedCurl d m a) :=
  (Catalyst.price_curl (g.exactHz h).low (g.priceTilt h)).mono (by rarith)

omit h g

theorem slanted {r n L} : Level (slant r n L) := rfl

theorem straight (k : c.shelter m = none) : Level (slip d m a c) := by
  simpa [slip, Day.overhang, k] using slanted

theorem bent {i} (k : c.shelter m = some i) {x : K} (b : a = x • charge i) :
    Level (slip d m a c - tunedCurl d m a) := by
  subst a
  rw [slip, add_sub_assoc]
  refine slanted.add ?_
  simp only [Day.overhang, k, tunedCurl, tunedHz, tunedTilt,
    Pi.smul_apply, smul_assoc, ← Finset.smul_sum]
  rw [charge_sum _ (hz_sum ..), charge_sum _ (incline_sum ..)]
  rw [smul_eq_mul, curl_smul, ← smul_sub]
  refine Level.smul ?_ _
  simp only [smul_smul, ← Finset.sum_smul]
  rw [← dotProduct, dual_dot, one_smul, early, add_sub_cancel_right]
  exact Level.side ..

theorem open_hand (ok : c.Ok) (v : c.guest = true) :
    c.shelter m = none := by
  cases c
  · rfl
  · simp [Concert.shelter, ok.2 v]
  · rfl

include h g

theorem priceExtra : Price (-c.rate) (tunedExtra d m a c) := by
  obtain ⟨_, b⟩ := g.active
  unfold tunedExtra
  split
  · exact (g.priceCurl h).mono (neg_le_neg (Concert.pitch_all b ‹_›
      (h.bell_now.slot g.mem).index_lt))
  · exact .zero

theorem strong (ok : c.Ok) : Strong d c (color m.chord) (carving d m a c) where
  exact_L := g.exactHz h
  spectrum := by
    have b := h.bell_now.slot g.mem
    refine ⟨_, ⟨_, b.mirror, _, b.dilation, _, ?_, rfl⟩, freq⟩
    obtain ⟨n, en⟩ := g.std 0
    obtain ⟨m, em⟩ := g.std 1
    rw [en, em]
    exact ⟨n, m, rfl⟩
  tilt := (g.priceTilt h).mono (by rarith [(h.bell_now.slot g.mem).pitch_hi])
  r := by
    have t := h.bell_now.slot g.mem
    refine .add (.add ((t.price_slant (g.exactHz h).price).mono (by rarith)) (.sum ?_))
      ((g.priceExtra h).mono (by rarith [ok.rate.2]))
    exact fun i _ => ((std_price (g.std i)).smul
      (h.price_overhang c g.mem i)).mono (by rarith [t.pitch_hi])
  correction := g.priceExtra h
  focus := by
    change Level (slip .. + tunedExtra d m a c - tunedCurl ..)
    unfold tunedExtra
    cases k : c.shelter m
    · simpa using straight k
    · obtain ⟨_, e⟩ := g.single k
      simpa using bent k e
  light v := by
    change Level (partit .. + (slip .. + _) - tunedExtra ..)
    rw [← add_assoc, add_sub_cancel_right]
    exact .add (.partit ..) (straight (open_hand ok v))

end Keyed

namespace Discrete

theorem sum {A A₀ J : Type} [Reps A A₀] [AddCommGroup A] [AddCommGroup A₀] [RepsGroup A A₀]
    {s : Finset J} {f : I → J → A} (h : ∀ j, Discrete P (fun i => f i j)) :
    Discrete P (fun i => ∑ j ∈ s, f i j) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | cons j _ _ ih => simp only [Finset.sum_cons]; exact (h j).add ih

theorem carving {d : Day} (h : d.Sound) {m a c} (e : Discrete P m) (b : Discrete P a)
    (g : ∀ i ∈ P.s, Keyed d c (m i) (a i)) :
    Discrete P (fun i => carving d (m i) (a i) c) := by
  have r : d.Rolled P m := ⟨h.bell_now, e, fun _ hi => (g _ hi).mem⟩
  have L : Discrete P (fun i => tunedHz d (m i) (a i)) :=
    .sum fun _ => (b.apply _).smul (r.hz _)
  have u : Discrete P (fun i => tunedTilt d (m i) (a i)) :=
    .sum fun _ => (b.apply _).smul (r.incline _)
  have x : Discrete P (fun i => tunedExtra d (m i) (a i) c) := by
    refine (r.shelter c).select_discrete (g := fun i s =>
      if s = none then tunedCurl d (m i) (a i) else 0) ?_
    intro s
    by_cases es : s = none <;> simp only [es, ↓reduceIte]
    · exact L.curl u fun i hi => ((g i hi).exactHz h).ne_zero
    · exact .const _
  refine L.pair (u.pair ((Discrete.add (e.slant L 1)
    (.sum fun j => (b.apply j).smul (Day.Sound.overhang_disc r c j))).add x |>.pair x))

end Discrete

/-! ## Reading a marker -/

section

variable (m : WSlot K)

/-- Place in the active pair. -/
def pluck (v : Fin 2 → K) : Palm :=
  fun i => if i.1 = m.act then v i.2 else 0

theorem pair_pluck (v) : m.pair (pluck m v) = v := by
  funext; simp [pluck, WSlot.pair]

theorem dot_pluck (a v) : a ⬝ᵥ pluck m v = m.pair a ⬝ᵥ v := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp [pluck, dotProduct, WSlot.pair]

theorem dot_reduce {a} (h : ∀ v, m.pair v = 0 → a ⬝ᵥ v = 0) (v) :
    a ⬝ᵥ v = m.pair a ⬝ᵥ m.pair v := by
  rw [← dot_pluck, ← sub_eq_zero, ← dotProduct_sub]
  exact h _ (show m.pair v - m.pair (pluck m (m.pair v)) = 0 by rw [pair_pluck, sub_self])

theorem scalar_charge {a} {i}
    (h : ∀ v, m.soloKey i v = 0 → a ⬝ᵥ v = 0) :
    ∃ x : K, m.pair a = x • charge i := by
  use m.pair a ⬝ᵥ dualCharge i
  funext j
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  have b := h (pluck m (Pi.single j 1 - charge i j • dualCharge i))
    (by rw [WSlot.soloKey, pair_pluck, dotProduct_sub, dotProduct_single, dotProduct_smul,
      dual_dot, smul_eq_mul, sub_self])
  rw [dot_pluck, dotProduct_sub, dotProduct_single, mul_one, dotProduct_smul, sub_eq_zero] at b
  exact b

end

structure Item (d : Day) (c : Concert) (l : Label K) (k : Ang) : Prop where
  standard : ∀ i, i.fine → StdZ (k i)
  knows : ∀ p, Live p k → Knows (d.stagePrism c l) p k

def point (d : Day) (p : Plane) (k : Ang) := d.readTag (mark p k)
def entryK (d : Day) (p : Plane) (k : Ang) := (point d p k).pair (key p k)

open Classical in
def hit (d : Day) (c : Concert) (p : Plane) (k : Ang) : Etching :=
  if key p k = 0 then 0 else carving d (point d p k) (entryK d p k) c

namespace Item

variable {d : Day} {c : Concert} {l : Label K} {p : Plane} {k : Ang}
  (h : d.Sound) (g : Item d c l k) (a : Live p k)
include g

theorem std (i) : StdZ (key p k i) := g.standard (.key p i) trivial

include a

theorem ne_zero : key p k ≠ 0 := (g.knows p a).ne_zero

theorem lock {v} (e : v ∈ d.keyLocks c (mark p k)) :
    key p k ⬝ᵥ v = 0 := (g.knows p a).ortho v e

theorem dot (v) :
    key p k ⬝ᵥ v = entryK d p k ⬝ᵥ (point d p k).pair v := by
  refine dot_reduce _ ?_ v
  intro x e
  apply g.lock a
  unfold Day.keyLocks
  change (d.readTag (mark p k)).pair x = 0 at e
  dsimp only
  cases c.shelter _
  · exact e
  · simp [WSlot.soloKey, e]

include h

theorem reads :
    point d p k ∈ d.venue ∧ c.Active l (point d p k) ∧
    p.2 = color (point d p k).chord ∧ IntK (mark p k) := by
  obtain ⟨_, m, e, t, x, y, _⟩ := (g.knows p a).mask
  rw [point, ← t, h.tag_read e]
  exact ⟨e, y, x, h.tag_int e⟩

theorem keyed : Keyed d c (point d p k) (entryK d p k) where
  mem := (g.reads h a).1
  active := ⟨l, (g.reads h a).2.1⟩
  std _ := g.std _
  nz e := g.ne_zero a (funext fun j => by
    have w := g.dot a (Pi.single j 1)
    rw [dotProduct_single, mul_one, e, zero_dotProduct] at w
    exact w)
  single s := scalar_charge _ fun v ev => by
    apply g.lock a
    unfold point at s
    simp only [Day.keyLocks, s]
    exact ev

theorem strong (ok : c.Ok) : Strong d c p.2 (hit d c p k) := by
  rw [hit, ite_eq_right (g.ne_zero a)]
  exact (g.reads h a).2.2.1.symm ▸ (g.keyed h a).strong h ok

omit h a

theorem trace (s x) :
    key p k ⬝ᵥ d.mural c s (point d p k) x =
      latch (hit d c p k).trace (d.socket .flat s x) := by
  by_cases e : key p k = 0
  · rw [hit, ite_eq_left e, Etching.trace_zero, map_zero, e, zero_dotProduct]
    rfl
  · rw [g.dot (.inl e), d.mural_pair, hit, ite_eq_right e, Keyed.trace_eq]

end Item

theorem no_hit {p k} (u : ¬ Live p k) (d c) : hit d c p k = 0 := by
  rw [hit, ite_eq_left (not_ne_iff.mp (fun v => u (.inl v)))]

/-! ## Lifts with the zero convention -/

open Ultra in
theorem null_flags : Catalyst.Flags (fun x : K => decide (x = 0)) {x | x = 0 ∨ 1 ≤ x} := by
  have c := Reads.rep (2⁻¹:K)
  use fun r => decide (r < rep (2⁻¹:K))
  rintro x (rfl|h) y hy
  · exact (hy.ev_lt c (by norm_num)).mono fun h => by simp [h]
  · have n := (zero_lt_one.trans_le h).ne'
    exact (c.ev_lt hy ((by norm_num : (2⁻¹:K) < 1).trans_le h)).mono
      fun g => by simp [n, g.not_gt]

theorem dot_one {A : Type} [Fintype A] {v : A → K} (h : ∀ i, StdZ (v i)) :
    v ⬝ᵥ v = 0 ∨ 1 ≤ v ⬝ᵥ v := by
  by_cases k : ∀ i, v i = 0
  · exact .inl (dotProduct_self_eq_zero.mpr (funext k))
  push Not at k
  obtain ⟨i, hi⟩ := k
  obtain ⟨x, hx⟩ := h i
  rw [hx] at hi
  have nx : x ≠ 0 := by exact_mod_cast hi
  have u : 1 ≤ x * x := by have := mul_self_pos.mpr nx; omega
  right
  rw [dotProduct]
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i))
  rw [hx]
  exact_mod_cast u

namespace Discrete

theorem dot {A : Type} [Fintype A] {f g : I → A → K}
    (h : Discrete P f) (k : Discrete P g) : Discrete P (fun i => f i ⬝ᵥ g i) :=
  .sum fun j => (h.apply j).mul (k.apply j)

theorem hand {k : I → Ang} (f : Discrete P k) (p) :
    Discrete P (fun i => key p (k i)) :=
  .pi fun _ => f.apply _

variable {d : Day} {c : Concert} {l : I → Label K} {k : I → Ang} {p : Plane}
  (h : d.Sound) (f : Discrete P k)
  (g : ∀ i ∈ P.s, Item d c (l i) (k i))
include h f g

theorem hit_on (a : ∀ i ∈ P.s, Live p (k i)) :
    Discrete P (fun i => hit d c p (k i)) := by
  have v := f.hand p
  have n i hi := (g i hi).ne_zero (a i hi)
  have m : Discrete P (fun i => point d p (k i)) := by
    obtain ⟨b, _, e⟩ := h.bell_badge
    have t : Discrete P (fun i => tagAng p (k i)) := .pi fun _ => f.apply _
    exact ((v.dot t).div (v.dot v) (fun i hi z => n i hi (dotProduct_self_eq_zero.mp z))).post
      (e ▸ b.read_lifts) (fun _ hi => ((g _ hi).reads h (a _ hi)).2.2.2)
  have r : d.Rolled P (fun i => point d p (k i)) :=
    ⟨h.bell_now, m, fun _ hi => ((g _ hi).reads h (a _ hi)).1⟩
  have e : Discrete P (fun i => entryK d p (k i)) :=
    .pi fun j => r.act.select_discrete (g := fun i t => key p (k i) (t,j)) fun _ => v.apply _
  exact (carving h m e (fun i hi => (g i hi).keyed h (a i hi))).congr fun i hi =>
    by rw [hit, ite_eq_right (n i hi)]

theorem hit (p : Plane) :
    Discrete P (fun i => hit d c p (k i)) := by
  have v := f.hand p
  refine ((v.dot v).frozen null_flags
    (fun _ hi => dot_one (g _ hi).std)).split_discrete ?_
  rintro (_|_)
  · exact hit_on h (f.reindex (.of_le Pad.cut_le)) (fun _ hi => g _ hi.1)
      (fun _ hi => .inl (mt dotProduct_self_eq_zero.mpr (of_decide_eq_false hi.2)))
  · exact (const 0).congr fun i hi => by
      rw [Bell.hit, ite_eq_left (dotProduct_self_eq_zero.mp (of_decide_eq_true hi.2))]

end Discrete

/-! ## Packet selection on a leg -/

structure Mode (d : Day) (c : Concert) (σ : Signal)
    (l : Label K) (w : Token) (x : KV 4) : Prop
    extends Hello σ (d.stagePrism c l) w.1 x where
  valid : d.Valid c l
  auth : Authorized w

section

variable (d : Day) (c : Concert) (l : Label K) (w : Token) (s : Bool)

/-- Hand and clock. -/
def hand : Etching := ∑ p, hit d c (s,p) w.1

def tempo : K := ∑ p, w.2 (s,p) * clockHz 1 p

def meter : Script := partit (tempo w s) 0

def script : Script :=
  meter w s + (hand d c w s).trace + visitor s w.1 • page d.soon HG l

def Packet.ofClock (L : K) : Packet := ⟨L⁻¹, 0, 0⟩

def Etching.emit (e : Etching) : Packet :=
  ⟨e.L⁻¹, e.L⁻¹ • e.b, e.R⟩

/-- Packet decoded on this leg. (We require a non-low layer.) -/
def call : Layer → Packet
  | .hard => (hand d c w s).emit.coda (meter w s)
  | .visit =>
      ((single d.soon HG l).multiple (visitor s w.1)).coda
        (meter w s + (hand d c w s).trace)
  | .low | .tick => Packet.ofClock (tempo w s)

def extra : Layer → Script
  | .hard => (hand d c w s).extra
  | .low | .tick | .visit => 0

end

theorem Etching.L_emit (e : Etching) : e.emit.L = e.L := inv_inv _

namespace Strong

variable {d c u e} (g : Strong d c u e)
include g

theorem paper : e.emit.paper = e.trace + e.extra := by
  rw [Packet.paper, e.L_emit, Etching.trace, sub_add_cancel]
  simp only [Etching.emit, smul_smul, mul_inv_cancel₀ g.exact_L.ne_zero, one_smul]

theorem focused : e.emit.Focused := by
  have v := Packet.launch_focused g.exact_L.ne_zero e.b g.focus
  simpa only [Etching.emit, Packet.launch, sub_add_cancel] using v

end Strong

theorem int_low {x : K} (h : IntK x) (n : x ≠ 0) : Low 0 x := by
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  rcases lt_or_gt_of_ne n with e | e
  · rw [abs_of_neg e]
    simpa using IntK.zero.add_one_le h.neg (neg_pos.mpr e)
  · rw [abs_of_pos e]
    simpa using IntK.zero.add_one_le h e

def peal (u : Bool) : ℝ := if u then -102/1000 else -1/10

theorem exact_clock (u) : ExactPrice (peal u) (clockHz 1 u) := by
  rw [clockHz, one_mul]; exact .mon _

namespace Mode

variable {d c σ l w x} (h : d.Sound) (g : Mode d c σ l w x) {s : Bool}
include g

theorem item : Item d c l w.1 := ⟨g.std, g.knows⟩

theorem visitor_ne : visitor s w.1 ≠ 0 ↔ σ s = .visit := by
  rw [← g.grade_eq, grade]; split_ifs <;> simp_all

theorem hard (k : σ s = .hard) : ∃ u, Live (s,u) w.1 := by
  rw [← g.grade_eq, grade] at k; split_ifs at k; trivial

theorem dead (k : σ s ≤ .tick) (u) : ¬ Live (s,u) w.1 := by
  intro a
  have e : ∃ v, Live (s,v) w.1 := ⟨_, a⟩
  rw [← g.grade_eq, grade, ite_eq_left e] at k
  split at k
  · exact (by decide : ¬ (Layer.visit ≤ .tick)) k
  · exact (by decide : ¬ (Layer.hard ≤ .tick)) k

theorem tower {u} (k : Active (s,u) w.1) : σ s ≠ .low := by
  intro e
  have n := g.dead (s := s) (by rw [e]; exact bot_le) u
  have a : ∃ v, clk (s,v) w.1 ≠ 0 := ⟨_, k.resolve_right n⟩
  rw [← g.grade_eq, grade, ite_eq_left a] at e
  split_ifs at e

theorem tick (k : σ s = .tick) : ∃ u, clk (s,u) w.1 ≠ 0 := by
  rw [← g.grade_eq, grade] at k; split_ifs at k; trivial

theorem hand_zero (f : ∀ u, ¬ Live (s,u) w.1) : hand d c w s = 0 :=
  Finset.sum_eq_zero fun _ _ => no_hit (f _) ..

theorem off {p} (k : ¬ Active p w.1) : w.2 p = 0 := by
  rw [g.auth.eq _ fun a => k (.inr a)]
  exact not_ne_iff.mp fun n => k (.inl n)

theorem outer (k : σ s = .visit) : c.guest = true ∧ d.playing s l.slot.chord x :=
  g.hosting _ (g.visitor_ne.mpr k)

theorem visitor_price (k : σ s = .visit) : ExactPrice 0 (visitor s w.1) :=
  ⟨std_price (g.std _ trivial), int_low (std_int (g.std _ trivial)) (g.visitor_ne.mpr k)⟩

theorem lamp {u} (a : Active (s,u) w.1) :
    ∃ j ∈ d.booth.ringZ, d.playing s j x ∧ color j = u := by
  obtain ⟨j, kj, e, b, -⟩ := g.lit _ a
  exact ⟨_, kj, b, e.symm⟩

include h

theorem unique {u v} (a : Active (s,u) w.1) (b : Active (s,v) w.1) : u = v := by
  obtain ⟨j, kj, t, rfl⟩ := g.lamp a
  obtain ⟨i, ki, q, rfl⟩ := g.lamp b
  rw [h.opaline.opal_unique (by norm_num) kj ki t q]

theorem outer_label (k : σ s = .visit) : d.soon.LabelFacts d.booth.beats HG l :=
  h.bell_soon.label (g.valid.guest (g.outer k).1)

theorem outer_chord (k : σ s = .visit) : l.slot.chord ∈ d.booth.ringZ :=
  (g.outer_label h k).slotFacts.chord

theorem window (k : σ s ≠ .low) : ∃ j ∈ d.booth.ringZ, d.playing s j x := by
  cases e : σ s with
  | low => contradiction
  | visit => exact ⟨_, g.outer_chord h e, (g.outer e).2⟩
  | tick =>
    obtain ⟨_, a⟩ := g.tick e
    obtain ⟨_, b, v, -⟩ := g.lamp (.inl a)
    exact ⟨_, b, v⟩
  | hard =>
    obtain ⟨_, a⟩ := g.hard e
    obtain ⟨_, b, v, -⟩ := g.lamp (.inr a)
    exact ⟨_, b, v⟩

theorem single_plane {u} (a : Live (s,u) w.1) : hand d c w s = hit d c (s,u) w.1 :=
  Fintype.sum_eq_single u (fun _ n =>
    no_hit (fun b => n (g.unique h (.inr b) (.inr a))) ..)

theorem hand_strong {u} (a : Live (s,u) w.1) :
    Strong d c u (hand d c w s) := by
  rw [g.single_plane h a]
  exact g.item.strong h a g.valid.ok

theorem shelf (k : σ s = .hard) : ∃ u, Strong d c u (hand d c w s) :=
  let ⟨_, a⟩ := g.hard k
  ⟨_, g.hand_strong h a⟩

theorem hand_light (k : σ s = .visit) :
    Level (hand d c w s).trace ∧ Price (-1) (hand d c w s).trace := by
  by_cases a : ∃ u, Live (s,u) w.1
  · obtain ⟨_, a⟩ := a
    exact ⟨(g.hand_strong h a).light (g.outer k).1, (g.hand_strong h a).price g.valid.ok⟩
  rw [g.hand_zero (not_exists.mp a), Etching.trace_zero]
  exact ⟨.zero, .zero⟩

theorem tempo_one {u} (a : Active (s,u) w.1) :
    tempo w s = w.2 (s,u) * clockHz 1 u :=
  Fintype.sum_eq_single u (fun _ n => by rw [g.off (fun b => n (g.unique h b a)), zero_mul])

theorem tick_scale (k : σ s = .tick) {u} (a : clk (s,u) w.1 ≠ 0) :
    Low (peal u) (tempo w s) ∧ Price (peal u - 1/1000) (tempo w s) := by
  rw [g.tempo_one h (.inl a), g.auth.eq _ (g.dead k.le u)]
  exact ⟨((int_low (cartInt_ang.mp g.int _) a).mul (exact_clock u).low).mono (by rarith),
    ((g.price (.clk _)).mul (exact_clock u).price).mono (by rarith)⟩

theorem tick_coarse (k : σ s = .tick) :
    Low (-1/10) (tempo w s) ∧ Price (-103/1000) (tempo w s) := by
  obtain ⟨u, a⟩ := g.tick k
  obtain ⟨b, p⟩ := g.tick_scale h k a
  exact ⟨b.mono (by unfold peal; split <;> rarith), p.mono (by unfold peal; split <;> rarith)⟩

/-! ## Atoms -/

omit h

theorem low (k : σ s = .low) : script d c l w s = 0 := by
  have t : tempo w s = 0 :=
    Finset.sum_eq_zero fun _ _ => by rw [g.off (fun a => g.tower a k), zero_mul]
  have v : visitor s w.1 = 0 := by by_contra n; have := g.visitor_ne.mp n; rw [k] at this; cases this
  rw [script, g.hand_zero (g.dead (by rw [k]; exact bot_le)),
    Etching.trace_zero, v, zero_smul, add_zero, add_zero, meter, t]
  rfl

include h

theorem paper (k : σ s ≠ .low) :
    (call d c l w s (σ s)).paper = script d c l w s + extra d c w s (σ s) := by
  have n : σ s ≠ .visit → visitor s w.1 = 0 := fun ne =>
    not_ne_iff.mp (mt g.visitor_ne.mp ne)
  cases t : σ s with
  | low => contradiction
  | visit =>
    rw [call, extra, script, Packet.coda_paper, Packet.multiple_paper,
      single_paper, add_zero, add_comm]
  | tick =>
    rw [script, n (by simp [t]), zero_smul, add_zero, call, extra, add_zero,
      g.hand_zero (g.dead t.le), Etching.trace_zero, add_zero]
    simp [Packet.paper, Packet.L, Packet.ofClock, meter]
  | hard =>
    obtain ⟨_, b⟩ := g.shelf h t
    rw [script, n (by simp [t]), zero_smul, add_zero, call, extra, Packet.coda_paper,
      b.paper, add_comm, add_assoc]

theorem focused (k : σ s ≠ .low) :
    (call d c l w s (σ s)).Focused := by
  cases t : σ s with
  | low => contradiction
  | visit =>
    exact ((single_focused (g.outer_label h t)).multiple
      (g.visitor_ne.mpr t)).coda (.add (.partit ..) (g.hand_light h t).1)
  | tick =>
    exact ⟨inv_ne_zero (g.tick_coarse h t).1.ne_zero, by simp [call, Packet.ofClock]⟩
  | hard =>
    obtain ⟨_, b⟩ := g.shelf h t
    exact b.focused.coda (.partit ..)

theorem price_extra : Price (-c.rate) (extra d c w s (σ s)) := by
  cases k : σ s <;> try exact Price.zero
  obtain ⟨_, b⟩ := g.shelf h k
  exact b.correction

end Mode

theorem Etching.trace_add (x y) : Etching.trace (x+y) = x.trace + y.trace := by
  rw [trace, trace, trace, sub_add_sub_comm, add_add_add_comm (partit x.L x.b)]
  have b : partit (L (x+y)) (b (x+y)) = partit x.L x.b + partit y.L y.b := by
    simp [partit, L, b]
  rw [b]
  rfl

namespace Mode

variable {d c σ l w x} (g : Mode d c σ l w x)
include g

theorem ring_leg (s t y) :
    let p := d.stagePrism c l
    latch (script d c l w s) (d.socket .flat t y) =
      (∑ u, (w.2 (s,u) * p.C (t,u) y +
        key (s,u) w.1 ⬝ᵥ p.ink (t,u) (mark (s,u) w.1) y)) +
        visitor s w.1 * p.Ψ t y := by
  dsimp only
  rw [script, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp only [Day.stagePrism, d.clockPhase_eq, meter, latch_partit,
      tempo, Finset.sum_mul, mul_assoc, zero_dotProduct, add_zero]
  · rw [hand, Fintype.sum_bool, Etching.trace_add, map_add, LinearMap.add_apply, Fintype.sum_bool]
    exact congrArg₂ (· + ·) (g.item.trace _ _).symm (g.item.trace _ _).symm
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← d.guestPhase_eq]
    by_cases a : visitor s w.1 = 0
    · simp [a]
    simp [Day.stagePrism, (g.hosting s a).1]

theorem ring (y) :
    chime (d.stagePrism c l) w y =
      ∑ s, latch (script d c l w s) (d.socket .flat s y) := by
  simp only [g.ring_leg, Finset.sum_add_distrib]
  rw [chime, Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib]

theorem ring_swap (y) :
    chime (d.stagePrism c l).swap w y =
      ∑ s, latch (script d c l w s) (d.socket .flat (!s) y) := by
  rw [chime, Fintype.sum_prod_type]
  simp only [g.ring_leg, Profile.Prism.swap, Finset.sum_add_distrib]

end Mode

/-! ## Regularity in the solver parameters -/

/-- A family of legal prism tokens. We will use the pad of tokens on
which the mode can sound somewhere. In particular the estimates are
joint through the variation of the dummy frequencies. -/
structure Chorale (d : Day) (c : Concert) (σ : Signal) (P : Pad I)
    (l : I → Label K) (w : I → Token) : Prop where
  ok : c.Ok
  label : Discrete P l
  digit : Discrete P (fun i => (w i).1)
  dial : Fringe P (-(1/500)) (fun i => (w i).2)
  plays : ∀ i ∈ P.s, ∃ x, Mode d c σ (l i) (w i) x

namespace Chorale

variable {d c σ} {l : I → Label K} {w : I → Token} (h : d.Sound) (f : Chorale d c σ P l w)

include f

theorem on_pad {i} (hi : i ∈ P.s) : Mode d c σ (l i) (w i) (f.plays _ hi).choose :=
  (f.plays _ hi).choose_spec

theorem tempo_fringe (s) : Fringe P (-12/100) (fun i => tempo (w i) s) :=
  .sum fun u _ =>
    ((f.dial.apply _).mul (.const (exact_clock u).price)).mono (by unfold peal; split <;> rarith)

theorem meter_fringe (s) : Fringe P (-12/100) (fun i => meter (w i) s) :=
  (f.tempo_fringe s).pair (.const .zero)

theorem tick_freq {s} (k : σ s = .tick) :
    Discrete P (fun i => tempo (w i) s) := by
  refine .sum fun u => .mul ?_ (.const _)
  exact (f.digit.apply (.clk _)).congr fun _ hi =>
    ((f.on_pad hi).auth.eq _ ((f.on_pad hi).dead k.le _)).symm

theorem charge (s) : Discrete P (fun i => visitor s (w i).1) :=
  f.digit.apply _

variable {s : Bool}
include h

theorem scratch : Discrete P (fun i => hand d c (w i) s) :=
  .sum fun _ => f.digit.hit h (fun _ hi => (f.on_pad hi).item) _

theorem extra_discrete : Discrete P (fun i => extra d c (w i) s (σ s)) := by
  cases σ s <;> try exact .const _
  exact (f.scratch h).snd.snd.snd

theorem guest_book (k : σ s = .visit) : Books d.soon d.booth.beats HG P l :=
  ⟨h.bell_soon, f.label, fun _ hi =>
    (f.on_pad hi).valid.guest ((f.on_pad hi).outer k).1⟩

theorem frequency (k : σ s ≠ .low) :
    Discrete P (fun i => (call d c (l i) (w i) s (σ s)).L) := by
  cases e : σ s with
  | low => contradiction
  | tick => exact (f.tick_freq e).congr fun _ _ => (inv_inv _).symm
  | hard => exact (f.scratch h).fst.congr fun _ _ => (inv_inv _).symm
  | visit =>
    refine ((f.charge s).mul (f.guest_book h e).hz).congr fun _ _ => ?_
    beta_reduce
    rw [← single_L, ← Packet.multiple_L]
    rfl

theorem tone (k : σ s = .tick) :
    Shine P (fun i => Packet.ofClock (tempo (w i) s)) 0 0.09 := by
  have a i (hi : i ∈ P.s) := ((f.on_pad hi).tick_coarse h k).1
  refine ⟨le_rfl, by norm_num, by norm_num, ?_, .const .zero, .const .zero⟩
  exact ((f.tick_freq k).inv (fun i hi => (a i hi).ne_zero)).fringe
    fun i hi => (a i hi).inv.mono (by norm_num)

theorem force (k : σ s = .hard) :
    Shine P (fun i => (hand d c (w i) s).emit) (12/100) (1/10) := by
  have a i (hi : i ∈ P.s) := ((f.on_pad hi).shelf h k).choose_spec
  have e := f.scratch h (s := s)
  have b := e.fst.inv (fun i hi => (a i hi).exact_L.ne_zero)
  exact ⟨by norm_num, by norm_num, by norm_num,
    b.fringe fun i hi => (a i hi).exact_L.inv.price.mono (by norm_num),
    (b.smul e.snd.fst).fringe fun i hi =>
      ((a i hi).exact_L.inv.price.smul (a i hi).tilt).mono (by norm_num),
    e.snd.snd.fst.fringe fun i hi => (a i hi).r.mono (by norm_num)⟩

theorem low_field (k : σ s = .visit) :
    Fringe P (-1) (fun i => (hand d c (w i) s).trace) := by
  have e := f.scratch h (s := s)
  have a : Discrete P (fun i => (hand d c (w i) s).trace) :=
    (((e.fst.partit e.snd.fst).add e.snd.snd.fst).add
      ((Discrete.const (-1:K)).smul e.snd.snd.snd)).congr fun _ _ => by
        beta_reduce; rw [neg_one_smul, ← sub_eq_add_neg]; rfl
  exact a.fringe fun _ hi => ((f.on_pad hi).hand_light h k).2

theorem voice (k : σ s ≠ .low) :
    Voice P univ (fun i => call d c (l i) (w i) s (σ s)) where
  focused hi _ := (f.on_pad hi).focused h k
  shine := by
    cases e : σ s with
    | tick => exact ⟨_, _, f.tone h e⟩
    | low => contradiction
    | hard =>
      exact ⟨_, _, (f.force h e).coda ((f.meter_fringe s).mono (by norm_num))⟩
    | visit =>
      have p i (hi : i ∈ P.s) := (f.on_pad hi).visitor_price e
      have z := ((f.guest_book h e).shine (by rarith)).multiple
        ((f.charge s).fringe (fun i hi => (p i hi).price)) (fun i hi => (p i hi).low)
      exact ⟨_, _, z.coda (((f.meter_fringe s).mono (by rarith)).add
        ((f.low_field h e).mono (by rarith)))⟩

end Chorale

/-! ## Frequency ratios -/

abbrev horn (d : Day) (c : Concert) (σ : Signal) (s : Bool)
    (l : Label K) (w : Token) := call d c l w s (σ s)

namespace Mode

variable {d c σ l w x} (h : d.Sound) (g : Mode d c σ l w x) {s t : Bool}
include h g

theorem nz (k : σ s ≠ .low) : (horn d c σ s l w).L ≠ 0 :=
  inv_ne_zero (g.focused h k).nonzero

theorem hard_exact (k : σ s = .hard) : ExactPrice (-1) (horn d c σ s l w).L := by
  obtain ⟨_, b⟩ := g.shelf h k
  rw [horn, k]
  exact (hand d c w s).L_emit.symm ▸ b.exact_L

omit h g in
theorem tick_L (k : σ s = .tick) : (horn d c σ s l w).L = tempo w s := by
  rw [horn, k]; exact inv_inv _

theorem tick_Low (k : σ s = .tick) : Low (-1/10) (horn d c σ s l w).L :=
  tick_L k ▸ (g.tick_coarse h k).1

theorem tick_Price (k : σ s = .tick) : Price (-103/1000) (horn d c σ s l w).L :=
  tick_L k ▸ (g.tick_coarse h k).2

omit h g in
theorem visit_L (k : σ s = .visit) :
    (horn d c σ s l w).L = visitor s w.1 * d.soon.labelHz HG l := by
  rw [horn, k, ← single_L, ← Packet.multiple_L]
  rfl

theorem visit_low (k : σ s = .visit) : Low (-HG) (horn d c σ s l w).L := by
  rw [visit_L k]
  exact ((g.visitor_price k).low.mul ((g.outer_label h k).slotFacts.hz_low _)).mono (by rarith)

theorem dropped (k : σ t ≠ .low) (u : σ t < σ s) :
    High 0 ((horn d c σ t l w).L / (horn d c σ s l w).L) := by
  revert k u
  cases a : σ t <;> cases b : σ s <;> try exact fun _ u => (not_lt.mpr (by decide) u).elim
  all_goals intro k _; try contradiction
  · exact ((g.tick_Price h a).div (g.hard_exact h b).low).high (by rarith)
  · exact ((g.tick_Price h a).div (g.visit_low h b)).high (by rarith)
  · exact ((g.hard_exact h a).price.div (g.visit_low h b)).high (by rarith)

theorem ratio (k : σ t ≠ .low) (u : σ t ≤ σ s) :
    Price (-0.005) ((horn d c σ t l w).L / (horn d c σ s l w).L) := by
  rcases u.lt_or_eq with u|u
  · exact (g.dropped h k u).price.mono (by norm_num)
  cases a : σ t
  · contradiction
  · exact ((g.tick_Price h a).div (g.tick_Low h (u.symm.trans a))).mono (by norm_num)
  · exact ((g.hard_exact h a).price.div (g.hard_exact h (u.symm.trans a)).low).mono (by norm_num)
  · rw [visit_L a, visit_L (u.symm.trans a), Catalyst.labelHz,
      mul_div_mul_right _ _ ((g.outer_label h a).slotFacts.hz_low _).ne_zero]
    exact ((g.visitor_price a).price.div (g.visitor_price (u.symm.trans a)).low).mono (by norm_num)

end Mode

theorem Chorale.ratio {d c σ l w} (f : Chorale d c σ P l w)
    (h : d.Sound) (b : σ.both) {s t} (k : σ t ≤ σ s) :
    let p := fun u i => horn d c σ u (l i) (w i)
    Ratio P univ (p s) (p t) (fun i => (p t i).L / (p s i).L) where
  fringe := ((f.frequency h (b _)).div (f.frequency h (b _))
      (fun _ hi => (f.on_pad hi).nz h (b _))).fringe
    fun _ hi => (f.on_pad hi).ratio h (b _) k
  mul hi _ := by
    rw [div_mul_eq_mul_div, Packet.L, inv_mul_cancel₀ ((f.on_pad hi).focused h (b t)).nonzero,
      Packet.L, one_div, inv_inv]

/-! ## Optical gap -/

def Clears (m x y : K) := m * (|x| + |y|) ≤ |x+y|

namespace Clears

variable {m x y : K}

theorem swap (h : Clears m x y) : Clears m y x := by
  simpa only [Clears, add_comm] using h

theorem shrink (h : Clears m x y) {r} (k : r ≤ m) : Clears r x y :=
  (mul_le_mul_of_nonneg_right k (by positivity)).trans h

theorem mul (h : Clears m x y) (b : K) : Clears m (b*x) (b*y) := by
  rw [Clears, ← mul_add, abs_mul, abs_mul, abs_mul, ← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem wind (k : m ≤ 0.001) (n : x ≠ 0) (h : High 0 (y / x)) : Clears m x y := by
  have q := (Price.ofNat 2).mul_high h
  have p := ((q.mono (zero_add _).ge).abs_lt ExactPrice.one.low)
  rw [abs_mul, abs_div, abs_one, abs_of_pos (by norm_num : (0:K) < 2),
    ← mul_div_assoc, div_lt_one (abs_pos.mpr n)] at p
  apply shrink _ k
  have h' : |x| ≤ |x+y| + |y| := by simpa using abs_sub (x+y) y
  unfold Clears
  karith [p, h', abs_nonneg y]

end Clears

open AxK

structure NearBand (d : Day) (x : KV 4) : Prop where
  dom : x ∈ d.booth.Dom d.ret
  small : srad x ≤ 6 * d.booth.m

theorem oppose {d : Day} (h : d.Sound) {x} (r : NearBand d x)
    {i j} (u : i ∈ d.booth.ringZ) (v : j ∈ d.booth.ringZ)
    (a : d.playing true i x) (b : d.playing false j x) :
    color i = !(color j) := by
  have e : (0.45:K) + 0.001 ≤ 2 := by karith
  have gi := (h.opaline.ring.mp u).1
  have gj := (h.opaline.ring.mp v).1
  obtain ⟨l, kl, dlt⟩ := h.ground.report.chords
    (t := .flat) (t' := .flat) r.dom r.small gi gj
    (h.opaline.opal_near e a) (h.opaline.opal_near e b)

  rw [← Catalyst.Theory.triad.color_add_one gj]
  have p : IntK (i/2) ↔ IntK ((j+1)/2) := by
    have k := kl.mul h.ground.ticks.beats_int
    constructor
    · rw [show (j+1)/2 = i/2 - l*(d.booth.beats/2) by linear_combination -dlt / 2]
      exact fun f => f.sub k
    · rw [show i/2 = (j+1)/2 + l*(d.booth.beats/2) by linear_combination dlt / 2]
      exact fun f => f.add k
  exact decide_eq_decide.mpr (not_congr p)

namespace Mode

variable {d c σ l w x} (h : d.Sound) (g : Mode d c σ l w x)
  (r : NearBand d x)
include h g r

theorem opposite {u v} (a : Active (true,u) w.1) (b : Active (false,v) w.1) : u = !v := by
  obtain ⟨_, gi, pi, rfl⟩ := g.lamp a
  obtain ⟨_, gj, pj, rfl⟩ := g.lamp b
  exact oppose h r gi gj pi pj

theorem tick_gap (p : σ true = .tick) (q : σ false = .tick) :
    Clears d.booth.slack (horn d c σ true l w).L (horn d c σ false l w).L := by
  obtain ⟨u, a⟩ := g.tick p
  obtain ⟨v, b⟩ := g.tick q
  obtain rfl := g.opposite h r (.inl a) (.inl b)
  rw [tick_L p, tick_L q]
  obtain ⟨ap, aq⟩ := g.tick_scale h p a
  obtain ⟨bp, bq⟩ := g.tick_scale h q b
  cases v
  · exact Clears.wind h.ground.ticks.slack_le ap.ne_zero
      ((bq.div ap).high (by norm_num [peal]))
  · exact (Clears.wind h.ground.ticks.slack_le bp.ne_zero
      ((aq.div bp).high (by norm_num [peal]))).swap

omit r in
theorem hard_spectrum {s u} (p : σ s = .hard) (a : Live (s,u) w.1) :
    ∃ y ∈ d.now.spectrum u, (horn d c σ s l w).L = mon (-1) * y := by
  rw [horn, p]
  exact (hand d c w s).L_emit.symm ▸ (g.hand_strong h a).spectrum

theorem hard_gap (p : σ true = .hard) (q : σ false = .hard) :
    Clears d.booth.slack (horn d c σ true l w).L (horn d c σ false l w).L := by
  obtain ⟨u, a⟩ := g.hard p
  obtain ⟨v, b⟩ := g.hard q
  obtain rfl := g.opposite h r (.inr a) (.inr b)
  obtain ⟨_, ap, e⟩ := g.hard_spectrum h p a
  obtain ⟨_, bp, f⟩ := g.hard_spectrum h q b
  rw [e, f]
  exact Clears.mul ((Clears.shrink (h.sharp.gap v _ bp _ ap)
    (by karith [h.ground.ticks.slack_pos])).swap) _

theorem gap (k : σ.both) :
    Clears d.booth.slack (horn d c σ true l w).L (horn d c σ false l w).L := by
  have m := h.ground.ticks.slack_le
  rcases lt_trichotomy (σ false) (σ true) with e|e|e
  · exact Clears.wind m (g.nz h (k _)) (g.dropped h (k _) e)
  · rcases p : σ true with _ | _ | _ | _
    · exact absurd p (k _)
    · exact g.tick_gap h r p (e.trans p)
    · exact g.hard_gap h r p (e.trans p)
    have u := g.outer_chord h p
    have v := oppose h r u u (g.outer p).2 (g.outer (e.trans p)).2
    simp at v
  · exact (Clears.wind m (g.nz h (k _)) (g.dropped h (k _) e)).swap

end Mode

end

/-! ## Prism phase certificates on each aperture -/
section

open ZoomCalc Profile Mono AxK Set
open scoped FastAdd FastOrder

variable [Zoom] {I I₀ : Type}

section Floor

variable {X X₀ : Type}

/-- Projection of a desk onto the parameters which can actually
participate (on the given support). -/
def pit (D : Desk I X) :=
  D.P.cut {i | ∃ x ∈ D.M.s, (i,x) ∈ D.W}

variable (d : Day) (c : Concert) (l : I → Label K) (u : X → KV 4)

abbrev baseMap := fun i => (d.stagePrism c (l i)).pull u

abbrev rowPacket (σ s) (i : I × Token) := horn d c σ s (l i.1) i.2

abbrev stanzaLine (σ s t) (i : I × Token) (x) :=
  d.play .flat t (rowPacket d c l σ s i) (u x)

abbrev linePhase (σ s) := stanzaLine d c l u σ s s

abbrev correction (σ : Signal) (s t) (p : (I × Token) × X) :=
  latch (extra d c p.1.2 s (σ s)) (d.socket .flat t (u p.2))

abbrev stagePad := Mesh.disc c.rate (d.booth.Ice d.ret)

abbrev floorDesk (σ) (P : Pad I) (M) := canvas P M (baseMap d c l u) σ

variable [Reps I I₀] [Reps X X₀] [Arcs X]

structure Floor (σ : Signal) (P : Pad I) (M : Mesh X) : Prop where
  sound : d.Sound
  visible : d.Visible c P l
  seat : M.pad.Map (stagePad d c).pad u

theorem pit_fst {D : Desk I X} : (sector D).Map (pit D) Prod.fst :=
  sector_fst.cut fun _ hi => ⟨_, hi.1.2, hi.2⟩

theorem pit_venue (D : Desk I X) : Day.Venue (pit D) univ D :=
  ⟨pit_fst, subset_univ _⟩

namespace Floor

variable {d c l u} {σ} {P : Pad I} {M : Mesh X} (f : Floor d c l u σ P M)
include f

theorem seat_mode {z} (hz : z ∈ (sector (floorDesk d c l u σ P M)).s) :
    Mode d c σ (l z.1.1) z.1.2 (u z.2) := by
  obtain ⟨a,b,p,g,n,e,t⟩ := hz.2
  refine ⟨⟨a,b,p,g,?_,e,t⟩, f.visible.valid _ hz.1.1.1, hz.1.1.2⟩
  intro p h
  have k := n p h
  exact ⟨k.ne_zero,k.tag_eq,k.mask,k.ortho⟩

theorem on_stage {i} (hi : i ∈ (pit (floorDesk d c l u σ P M)).s) :
    ∃ x ∈ M.s, Mode d c σ (l i.1) i.2 (u x) := by
  obtain ⟨x, hx, k⟩ := hi.2
  exact ⟨x, hx, f.seat_mode (z := (i,x)) ⟨⟨hi.1, hx⟩, k⟩⟩

theorem stars :
    Chorale d c σ (pit (floorDesk d c l u σ P M)) (fun i => l i.1) Prod.snd where
  ok := f.visible.ok
  label := f.visible.discrete.reindex (Pad.Map.of_le Pad.cut_le).fst
  digit := ⟨LiftsOn.id.snd.fst, fun _ hg => hg.plot.2.1⟩
  dial := ⟨LiftsOn.id.snd.snd, fun hi =>
    let ⟨_, _, g⟩ := f.on_stage hi
    g.auth.price g.price, fun hg => hg.plot.2.2⟩
  plays _ hi := let ⟨_, _, g⟩ := f.on_stage hi; ⟨_, g⟩

variable [Catalyst.Theory] [WindowTheory] [SpoolTheory] [PorchTheory]
  [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [Profile.Theory]

theorem voice {s} (k : σ s ≠ .low) :
    Voice (pit (floorDesk d c l u σ P M)) univ (rowPacket d c l σ s) :=
  f.stars.voice f.sound k

theorem call {s} (k : σ s ≠ .low) {z}
    (hz : z ∈ (sector (floorDesk d c l u σ P M)).s) :
    d.Call s (u z.2) := by
  obtain ⟨j, a, b⟩ := (f.seat_mode hz).window f.sound k
  exact ⟨j, (f.sound.opaline.ring.mp a).1, f.sound.opaline.opal_mono (by karith) b⟩

theorem light (s t) :
    Tor.Light (sector (floorDesk d c l u σ P M)) 0 (correction d c u σ s t) :=
  latch_light ((f.stars.extra_discrete f.sound).reindex pit_fst)
    (fun _ hi => (f.seat_mode hi).price_extra f.sound)
    ((f.sound.socket_fast f.visible.ok.rate.1 _ _).comp (f.seat.comp sector_snd))

theorem off {s} (k : σ s ≠ .low) (t) {z}
    (hz : z ∈ (sector (floorDesk d c l u σ P M)).s) :
    stanzaLine d c l u σ s t z.1 z.2 =
      latch (script d c (l z.1.1) z.1.2 s) (d.socket .flat t (u z.2)) +
        correction d c u σ s t z := by
  rw [stanzaLine, Day.play, rowPacket, horn, (f.seat_mode hz).paper f.sound k, map_add]
  rfl

theorem mixed_shift (b : σ.both) (s : Bool) :
    Shift (floorDesk d c l u σ P M) (baseMap d c l u)
      (fun i x => linePhase d c l u σ s i x + linePhase d c l u σ (!s) i x) := by
  refine (play_wave ((f.light s s).add (f.light (!s) (!s)))).congr fun z hz => ?_
  apply congrArg KC.wave
  change _ = _ + _ - chime (d.stagePrism c (l z.1.1)) z.1.2 (u z.2)
  rw [linePhase, linePhase, f.off (b s) _ hz, f.off (b _) _ hz, (f.seat_mode hz).ring, Fintype.sum_bool]
  cases s <;> simp only [Bool.not_false, Bool.not_true] <;> abel

theorem single_shift {s} (k : σ s ≠ .low) (a : σ (!s) = .low) :
    Shift (floorDesk d c l u σ P M) (baseMap d c l u) (linePhase d c l u σ s) := by
  refine (play_wave (f.light s s)).congr fun z hz => ?_
  apply congrArg KC.wave
  change _ = _ - chime (d.stagePrism c (l z.1.1)) z.1.2 (u z.2)
  rw [linePhase, f.off k _ hz, (f.seat_mode hz).ring, Fintype.sum_bool]
  have e := (f.seat_mode hz).low a
  cases s <;> simp only [Bool.not_false, Bool.not_true] at e <;> simp [e]

theorem bounce_shift (k : σ true ≠ .low) (a : σ false = .low) :
    Shift (floorDesk d c l u σ P M) (fun i => (baseMap d c l u i).swap)
      (stanzaLine d c l u σ true false) := by
  refine (play_wave (f.light true false)).congr fun z hz => ?_
  apply congrArg KC.wave
  change _ = _ - chime (d.stagePrism c (l z.1.1)).swap z.1.2 (u z.2)
  rw [f.off k _ hz, (f.seat_mode hz).ring_swap, Fintype.sum_bool, (f.seat_mode hz).low a]
  simp

end Floor
end Floor

/-! ## Spacetime certificates -/

variable [Reps I I₀]
variable [Catalyst.Theory] [WindowTheory] [SpoolTheory] [PorchTheory]
  [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [Profile.Theory]

theorem split_signal {σ : Signal} (h : σ ≠ .low) :
    σ.both ∨ ∃ s, σ s ≠ .low ∧ σ (!s) = .low := by
  by_cases a : σ true = .low <;> by_cases b : σ false = .low
  · exact (h (funext fun s => by cases s <;> assumption)).elim
  · exact .inr ⟨false, b, a⟩
  · exact .inr ⟨true, a, b⟩
  · exact .inl (fun s => by cases s <;> assumption)

theorem first_leg (σ : Signal) :
    ∃ s, σ (!s) < σ s ∨ s = true ∧ σ true = σ false := by
  rcases lt_trichotomy (σ false) (σ true) with h|h|h
  · exact ⟨true,.inl h⟩
  · exact ⟨true,.inr ⟨rfl,h.symm⟩⟩
  · exact ⟨false,.inl h⟩

structure Hall (d : Day) (c : Concert) (l : I → Label K) (P : Pad I)
    (M : Mesh (KV 4)) : Prop where
  sound : d.Sound
  visible : d.Visible c P l
  small : M ≤ stagePad d c

namespace Hall

variable {d c} {l : I → Label K} {P M} (e : Hall d c l P M)
include e

theorem floor (σ) : Floor d c l id σ P M :=
  ⟨e.sound, e.visible, Pad.Map.of_le (Mesh.pad_mono e.small)⟩

theorem sess (σ) :
    let D := floorDesk d c l id σ P M
    d.Session (pit D) univ D :=
  ⟨pit_venue _, e.sound, e.small.trans (Mesh.disc_mono e.visible.ok.rate.1 (Subset.refl _))⟩

variable {σ : Signal}

theorem audible {s} (k : σ s ≠ .low) :
    d.Audition (floorDesk d c l id σ P M) s :=
  fun _ hz => (e.floor σ).call k hz

omit e in
theorem diff {s} (h : σ s ≠ σ (!s)) : σ true ≠ σ false := by
  cases s
  · exact h.symm
  exact h

theorem mixed (b : σ.both) :
    let a i := d.stagePrism c (l i)
    let D := canvas P M a σ
    ∃ φ μ θ ρ Δ, Shift D a φ ∧ Mixed D (fun _ => d.soloG) φ μ θ ρ Δ ∧
      Slice D θ (fun _ => d.stem σ) := by
  obtain ⟨s, k⟩ := first_leg σ
  have u : σ (!s) ≤ σ s := by
    rcases k with k|⟨rfl, k⟩
    · exact k.le
    · exact k.ge
  have f := e.floor σ
  have v := f.voice (b s)
  have w := f.voice (b (!s))
  have r := f.stars.ratio e.sound b u
  have aud t := e.audible (b t)
  refine ⟨_,_,_,_,_, f.mixed_shift b s, (e.sess σ).mixed v w .flat r (aud s) (aud _), ?_⟩
  rcases k with k|⟨rfl,k⟩
  · rw [Day.stem, ite_eq_right (diff k.ne')]
    exact (e.sess σ).slice_lower v w .flat r (aud s)
      fun _ hi => (f.stars.on_pad hi).dropped e.sound (b _) k
  · rw [Day.stem, ite_eq_left k]
    exact (e.sess σ).slice_ray v w .flat r aud

end Hall

theorem in_yard {d c} (h : d.Sound) {P : Pad I} {l} (v : d.Visible c P l) :
    Hall d c l P (Mesh.wall c.rate Yard) :=
  ⟨h, v, Mesh.cord_le_disc.trans (Mesh.disc_mono le_rfl yard_subset_ice)⟩

theorem canon {d : Day} {c : Concert} (h : d.Sound) {P : Pad I} {l} (v : d.Visible c P l) :
    Canon P c.rate (fun i => d.stagePrism c (l i)) d.soloG where
  mixed _ b := by
    obtain ⟨_,_,_,_,_, t, m, _⟩ := (in_yard h v).mixed b
    exact ⟨_,_,_,_,_, t, m⟩
  pure j hj := by
    have k : Signal.solo true j true ≠ .low := hj
    have e := in_yard h v
    have f := e.floor (.solo true j)
    refine ⟨_,_,_,_, ?_, ?_, (e.sess _).bounce (f.voice k) .flat ?_⟩
    · exact f.single_shift k rfl
    · exact f.bounce_shift k rfl
    intro s z hz
    obtain ⟨n, kn, a⟩ := (f.seat_mode hz).window h k
    have p := hz.1.2
    have g := (h.play_wall p s s n).mpr ((h.play_wall p true s n).mp a)
    exact ⟨n, (h.opaline.ring.mp kn).1, h.opaline.opal_mono (by karith) g⟩

/-- In a pure sector, permission is determined by the active
leg coordinate alone. -/
theorem carry {d c} {l : Label K} {w σ x y}
    (m : Mode d c σ l w x) {s} (a : σ (!s) = .low)
    (e : d.pencil.q s y = d.pencil.q s x) :
    Hello σ (d.stagePrism c l) w.1 y := by
  have leg {t} (k : σ t ≠ .low) : t = s := by
    cases s <;> cases t <;> first | rfl | exact absurd a k
  refine { m.toHello with lit := ?_, hosting := ?_ }
  · rintro ⟨t,u⟩ h
    obtain rfl := leg (m.tower h)
    obtain ⟨j,b,c,p,l⟩ := m.lit _ h
    refine ⟨_,b,c,?_,l⟩
    change d.playing t j y
    rw [Day.playing,e]
    exact p
  · intro t h
    obtain rfl := leg (t := t) (by rw [m.visitor_ne.mp h]; decide)
    refine ⟨(m.hosting _ h).1, ?_⟩
    rw [Day.playing,e]
    exact (m.hosting _ h).2

namespace Hall

variable {d c} {l : I → Label K} {P : Pad I} {M} {σ : Signal}
  (e : Hall d c l P M)
include e

theorem curtain {s} (k : σ s ≠ .low) (a : σ (!s) = .low)
    {p} (hp : p ∈ Icc (0.2:K) 2) (u : K) :
    let D := canvas P M (fun i => d.stagePrism c (l i)) σ
    Curtain (mute D (Foam p)) (d.venueSea c u) .flat s := by
  intro D
  have f := e.floor σ
  have o := e.sound.opaline
  refine ⟨p, hp, fun i hi => ⟨d.pencil.q s '' {x | x ∈ D.M.s ∧ (i,x) ∈ D.W}, ?_, ?_⟩⟩
  · rintro _ ⟨x, ⟨u,v⟩, rfl⟩
    obtain ⟨j,b,p⟩ := (f.seat_mode (z := (i,x)) ⟨⟨hi,u⟩,v⟩).window e.sound k
    obtain ⟨n,h,t⟩ := o.opal_near (d' := 0.9) (by karith) p
    refine ⟨_, (o.ring.mp b).1.add (h.mul o.beats_int), ?_⟩
    simp only [o.center_period, ← sub_sub]
    exact t
  · intro x hx
    refine and_congr_left' ⟨fun w => ⟨x, ⟨hx, w⟩, rfl⟩, ?_⟩
    rintro ⟨y, ⟨b,c⟩, t⟩
    exact carry (f.seat_mode (z := (i,y)) ⟨⟨hi,b⟩,c⟩) a t.symm

end Hall

variable {d : Day} {c : Concert} {l : I → Label K} {P : Pad I} {u : K}

theorem sea_le (h : d.Sound) (hu : u ∈ Icc d.ret 1) (c : Concert) :
    (d.venueSea c u).sea ≤ stagePad d c :=
  Mesh.cord_le_disc.trans (Mesh.disc_mono le_rfl
    (sea_subset_ice.trans (ice_mono h.ground.ticks hu.1)))

theorem resounds (h : d.Sound) (v : d.Visible c P l) (hu : u ∈ Icc d.ret 1)
    {σ : Signal} (b : σ ≠ .low) :
    Resounds P (d.venueSea c u) (fun i => d.stagePrism c (l i)) σ (d.stem σ) := by
  have e : Hall d c l P (d.venueSea c u).sea := ⟨h,v,sea_le h hu c⟩
  rcases split_signal b with m | ⟨s,k,a⟩
  · obtain ⟨_,_,_,_,_, t, w, r⟩ := e.mixed m
    exact ⟨_,_,_, t, r, .inl ⟨_,_,w⟩⟩
  · have f := e.floor σ
    have z := f.voice k
    have y := e.sess σ
    rw [Day.stem, ite_eq_right (Hall.diff (a ▸ k))]
    exact ⟨_,_,_, f.single_shift k a, y.slice z .flat (e.audible k),
      .inr ⟨_, .flat, s, y.single z .flat (e.audible k), y.leading z .flat s,
        fun _ hr => e.curtain k a hr u⟩⟩

/-! ## Optical certificates -/

theorem reel_band (h : d.Sound) (hu : u ∈ Icc d.ret 1) {x} (hx : x ∈ d.booth.Reel u) :
    NearBand d (d.booth.seat x) :=
  let r := h.ground.report.reel h.hues hu x hx
  ⟨r.1, r.2.radius.2.trans (by karith [h.ground.ticks.m_pos])⟩

theorem reel_le (h : d.Sound) (hu : u ∈ Icc d.ret 1) (v : c.Ok) :
    Mesh.disc c.rate (d.booth.Reel u) ≤ d.soloReel :=
  Mesh.disc_mono v.rate.1 (Booth.reel_mono h.ground.ticks hu.1)

theorem rings (h : d.Broadcast) (v : d.Visible c P l) (hu : u ∈ Icc d.ret 1)
    {σ : Signal} (b : σ ≠ .low) :
    Rings P (Mesh.disc c.rate (d.booth.Reel u))
      (fun i => d.optPrism c (l i)) σ d.soloV := by
  let M := Mesh.disc c.rate (d.booth.Reel u)
  let D := floorDesk d c l d.booth.seat σ P M
  have f : Floor d c l d.booth.seat σ P M :=
    ⟨h.sound, v, (h.sound.bell_plain.seat_map_ice (abs_le.mpr (h.sound.big_e hu))
      (sigma_pos.le.trans v.ok.rate.1)).mono_right (Mesh.pad_mono
        (Mesh.cord_le_disc.trans (Mesh.disc_mono le_rfl
          (ice_mono h.sound.ground.ticks hu.1))))⟩
  have e : d.SetUp (pit D) univ D := ⟨pit_venue _, h, reel_le h.sound hu v.ok⟩
  have aud {s} (k : σ s ≠ .low) : d.Hears D s := fun _ => f.call k

  rcases split_signal b with k | ⟨s,k,a⟩
  · have fr s := f.stars.frequency h.sound (k s)
    obtain ⟨_,_,n⟩ := e.two (f.voice (k true)) (f.voice (k false))
      .flat (fun _ => aud (k _)) (fr _) (fr _)
      (fun _ hi =>
        let ⟨_, hx, g⟩ := f.on_stage hi
        g.gap h.sound (reel_band h.sound hu hx) k)
    exact ⟨_,_,_, f.mixed_shift k true, n⟩
  · obtain ⟨_, n⟩ := e.solo (f.voice k) .flat (aud k)
    exact ⟨_,_,_, f.single_shift k a, n⟩

theorem festival (h : d.Broadcast) (v : d.Visible c P l) :
    d.Festival c P l where
  toOrchestra := h.sound.orchestra v
  canon := canon h.sound v
  ready k := ⟨h.sound.ground,k,v.ok.rate⟩
  resounds k := resounds h.sound v k
  velocity k := h.velocity.restrict (Mesh.pad_mono (reel_le h.sound k v.ok))
  rings k := rings h v k
  stem k s := (h.sound.bell_stem s).restrict (Mesh.pad_mono
    (Mesh.cord_mono v.ok.rate.1 le_rfl
      (sea_subset_ice.trans (ice_mono h.sound.ground.ticks k.1))))

end

section

open ZoomCalc

variable [Catalyst.Theory] [WindowTheory] [SpoolTheory] [PorchTheory]
  [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [Profile.Theory]

theorem broadcast [Zoom] {d : Day} (h : d.Sound) : d.Broadcast where
  sound := h
  velocity := h.optics.velocity (by rarith)
  flight k := h.optics.flight k
  safe k := h.optics.safe k

theorem phaseDictionary : Theory where
  plump h := h.makePlump
  catalog h := h.makeCatalog
  singles h := (broadcast h).makeSingles
  crests h := (broadcast h).makeCrestSet
  festival h := festival (broadcast h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Bell.phaseDictionary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell
