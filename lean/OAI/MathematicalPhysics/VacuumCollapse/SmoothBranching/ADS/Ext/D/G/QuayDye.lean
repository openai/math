module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadStream
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutInvoice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayBill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellAgate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.TensorTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KHullArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesAgenda

/-!
# Raw poses in two regimes

We verify yard geography and the interface with phase factoring
in the larger regime. First the phase factoring; then the geography.
Finally we build the many-color grammar in that regime.
-/

/-!
# I. Weather via the additive stream

In the larger transition regime (ADS dann), convert the weather
condition using chart gears to one using Cartesian phases. The
latter are the music-and-mask phases ("stream") evaluated at an
axially shifted position.

Assuming a proper yard.

* exact phases including a mask frequency increment
* deck changes
* through nearby poses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

section

-- One internal signature through the file.

set_option linter.unusedSectionVars false

variable [Zoom]

open T.Glide Rotate Yard
open scoped ComplexConjugate

namespace Wharf
open scoped ZoomCalc.ZRead

/-- Position including shift from the weather parameter. -/
def spun (A : KV 3) (x : K4) : K4 := AxK.shiftT (A 0) (AxK.rot (A 1) x)

private theorem spun_eq (A x) : spun A x =
    ![x 0 + A 0,
      K.cos (A 1) * x 1 - K.sin (A 1) * x 2,
      K.sin (A 1) * x 1 + K.cos (A 1) * x 2,
      x 3] := by funext j; fin_cases j <;> rfl

theorem lifted : Lifts (Function.uncurry spun) := by
  change Lifts (fun z : KV 3 × K4 => spun z.1 z.2)
  simp only [spun_eq]
  zread

theorem hol [ElemTheory] {p : ℝ} (w : 0 ≤ p) (A x) :
    Hol (Function.uncurry spun) (disc p (A, x)) := by
  rintro a g h
  have side : ∀ t ∈ delta, Price 0 ((a t).1 1 - (a 0).1 1) := by
    rw [← disc_eq (h zero_mem_delta)] at h
    exact fun _ ht => ((h ht).fst.apply 1).price.mono w
  simp only [Function.uncurry, spun_eq]
  have v := g.fst.apply 1
  intro j; fin_cases j
  · exact (g.snd.apply 0).add (g.fst.apply 0)
  · exact ((v.cos side).mul (g.snd.apply 1)).sub ((v.sin side).mul (g.snd.apply 2))
  · exact ((v.sin side).mul (g.snd.apply 1)).add ((v.cos side).mul (g.snd.apply 2))
  · exact g.snd.apply 3

theorem spin_disc {A x p} (w : Price 0 (x 1)) (u : Price 0 (x 2)) :
    Set.MapsTo (Function.uncurry spun) (disc p (A, x)) (disc p (spun A x)) := by
  rintro ⟨B, y⟩ h
  obtain ⟨q, pq, r⟩ := h
  refine ⟨q, pq, ?_⟩
  simp only [Function.uncurry, spun_eq]
  have d : Price q (B 1 - A 1) := r.fst.apply 1
  apply price_pi_iff.mpr
  have mul (j) {a b : K} (ha : Price 0 a) (h : Price q (a - b)) (v : Price 0 (x j)) :
      Price q (a * y j - b * x j) := by
    rw [show a * y j - b * x j = a * (y j - x j) + (a - b) * x j by ring]
    exact (show Price q _ by simpa using ha.mul (r.snd.apply j)).add (by simpa using h.mul v)
  intro j; fin_cases j <;> simp
  · rw [add_sub_add_comm]
    exact (r.snd.apply 0).add (r.fst.apply 0)
  · rw [sub_sub_sub_comm]
    exact (mul _ (.cos _) d.cos_sub w).sub (mul _ (.sin _) d.sin_sub u)
  · rw [add_sub_add_comm]
    exact (mul _ (.sin _) d.sin_sub w).add (mul _ (.cos _) d.cos_sub u)
  · exact r.snd.apply 3

namespace Valid

variable [Camera] [Flute] [E.Size] [Pen.Press] [Heads] [CameraLaw] [Return] [Streams]
variable {i : Issue} {g : Wharf i} (v : g.Valid)
include v

theorem coast (h) : i.roll.Coast i.ann h := v.credible.ready.coast h
theorem streams : i.roll.Streams i.y.f := v.credible.ready.streams

omit v in
theorem dye_eq (g : Wharf i) (A x s) : g.dyeG A x s = conj (i.roll.stream s (spun A x)) := by
  have e : Finset.univ.filter (fun h => s.hard h ≠ 0) = s.allHard := by
    ext; simp [Score.allHard]
  rw [dyeG, e]
  rfl

theorem liftsOn : LiftsOn
    (fun z : KV 3 × K4 × Head.Score i.menu K => g.dyeG z.1 z.2.1 z.2.2)
    {z | z.2.2.Keys} := by
  let X := KV 3 × K4 × Head.Score i.menu K
  let p (z:X) := (z.2.2, spun z.1 z.2.1)
  have h : LiftsOn p {z | z.2.2.Keys} := .pair LiftsOn.id.snd.snd (lifted.comp
      (LiftsOn.id.fst.pair LiftsOn.id.snd.fst) (Set.mapsTo_univ _ _))
  exact ((v.streams.lifts.comp h (fun _ => id)).conj).congr fun z _ => (dye_eq g _ _ _).symm

variable {h : Hue i.menu} {x : K4} {a : Coord K}

theorem tally (t z) :
    (i.drift t z).1 * i.ann.pocketUnit * i.ann.red = t ∧
    (i.drift t z).2 * i.ann.pocketUnit / 3 = z := by
  have u := v.credible.regular.toSizes
  simp [u.red_pos.ne', u.pocketUnit_pos.ne']

end Valid

variable {i : Issue} [Camera] [Flute] [E.Size]

/-- Shifted chord coordinates. -/
def slide (i : Issue) (t z) (h : Hue i.menu) (a) :=
  i.roll.surf h (i.drift t z).1 (i.drift t z).2 a

namespace Valid
variable [Pen.Press] [CameraLaw] [Return] [Heads] [Streams]
variable {g : Wharf i} (v : g.Valid)
include v
variable {h : Hue i.menu} {x : K4} {a : Coord K}

theorem slide_lit (l : i.roll.Lit h a) (t z) :
    let d := slide i t z h a
    i.roll.Lit h d ∧ (i.roll.chart h).pos d =
      (Iso.az t z).pos ((i.roll.chart h).pos a) := by
  have s := (v.coast h).surf l (i.drift t z).1 (i.drift t z).2
  exact ⟨s.lit l, s.pos.trans (by rw [Roll.cartSlide, (v.tally t z).1, (v.tally t z).2])⟩

theorem slide (A) (w : g.yard.Witness h x a) :
    let d := Wharf.slide i (A 0) (A 1) h a
    i.roll.Lit h d ∧ (i.roll.chart h).pos d = spun A x ∧
    i.roll.packet h d = g.yard.packet h A a := by
  have l := (v.coast h).lit w.1
  obtain ⟨p, e⟩ := v.slide_lit l (A 0) (A 1)
  refine ⟨p, e.trans ?_, ?_⟩
  · rw [show (i.roll.chart h).pos a = x from w.2, Iso.pos_az_eq]; rfl
  have s := (v.coast h).surf l (i.drift (A 0) (A 1)).1 (i.drift (A 0) (A 1)).2
  exact Prod.ext s.center (Prod.ext rfl s.w)

theorem shining (A x s) (p : ∀ h, s h ≠ 0 → x ∈ g.yard.patch h) :
    i.roll.Shining s (spun A x) := by
  intro h n
  obtain ⟨a, w⟩ := (p h n).2.2
  obtain ⟨l, e, _⟩ := v.slide A w
  rw [← e, Roll.On, (v.coast _).chart.pad_at l.light_pos]
  exact l

theorem unit_star (A x s) (k : s.Keys) (p : ∀ h, s h ≠ 0 → x ∈ g.yard.patch h) :
    g.dyeG A x s * star (g.dyeG A x s) = 1 := by
  have j := dye_eq g A x s
  refine (congrArg₂ (·*·) j (congrArg star j)).trans ?_
  rw [KC.star_def, starRingEnd_self_apply, mul_comm]
  exact v.streams.unit k (v.shining A x s p)

theorem unit (A x s) (k : s.Keys) (p : ∀ h, s h ≠ 0 → x ∈ g.yard.patch h) :
    g.dyeG A x s ≠ 0 := by
  intro z
  have t := v.unit_star A x s k p
  rw [z, zero_mul] at t
  exact zero_ne_one t

/-- Deck property of stream phases. -/
theorem stream_period (x s t z) (k : s.Keys) (p : i.roll.Shining s x)
    (tt : Turn t) (tz : Turn (z * i.h.mz)) :
    i.roll.stream s ((Iso.az t z).pos x) = i.roll.stream s x := by
  obtain ⟨b, p⟩ := v.streams.shinesAt p
  refine v.streams.seam k (a := fun h => Wharf.slide i t z h (b h)) ?_ p ?_
  · intro h n
    obtain ⟨l, e⟩ := p h n
    rw [←e]
    exact v.slide_lit l t z
  intro h n
  have l := (p h n).1
  have j := (v.coast h).surf l (i.drift t z).1 (i.drift t z).2
  rw [Wharf.slide, Roll.packet, j.center, j.w]
  apply v.credible.period
  · exact v.credible.receipt.well.deck.key _ _ l
  · rwa [(v.tally t z).1]
  · rwa [(v.tally t z).2]

theorem deck (A A' x s t z) (k : s.Keys) (p : ∀ h, s h ≠ 0 → x ∈ g.yard.patch h)
    (tt : Turn (t + A' 0 - A 0)) (tz : Turn ((z + A' 1 - A 1) * i.h.mz)) :
    g.dyeG A x s = g.dyeG A' ((Iso.az t z).pos x) s := by
  have e := v.stream_period _ _ _ _ k (v.shining A x s p) tt tz
  refine (dye_eq g A x s).trans (Eq.trans (congrArg _ ?_) (dye_eq g _ _ _).symm)
  rw [← e]
  simp only [spun, ← Iso.pos_az_eq, ← Iso.pos_trans, ← Iso.az_add, add_sub_cancel]

theorem patch_price (p : x ∈ g.yard.patch h) : Price 0 (x 1) ∧ Price 0 (x 2) := by
  obtain ⟨q, m, rfl, _⟩ := p.2.1.1.1
  have r := v.credible.regular
  have t : i.ann.chart q ∈ i.ann.tube := by
    rw [Spine.tube]
    change i.ann.Wide _
    rwa [r.pitch_chart m]
  have e := (r.locus t).1
  have a : Price 0 (AxK.cylrad (i.ann.chart q)) := by
    have z : |AxK.cylrad (i.ann.chart q)| ≤ |(4:K)| := by
      rw [abs_lt] at e
      rw [abs_of_nonneg (show 0 ≤ (4:K) by norm_num), abs_le]
      constructor <;> linarith only [e.1, e.2]
    exact (show Price 0 (4:K) by zprice []).of_abs_le z
  rw [(r.longitude m).1, (r.longitude m).2]
  constructor <;> zprice [a]

theorem tiny [ElemTheory] (A x s)
    (hb : ∀ h, i.roll.Tight h (s.hard h))
    (m : ∀ h, Roll.Harmonic i.y.f h (s.mask h))
    (p : ∀ h, s h ≠ 0 → x ∈ g.yard.patch h) :
    Hol (fun z => g.dyeG z.1 z.2 s) (disc (i.y.f * Spice.ceiling i.menu) (A, x)) := by
  rintro d a b
  have u : Arc (fun t => i.roll.stream s (spun (d t).1 (d t).2)) := by
    by_cases n : s = 0
    · simp only [n, Roll.stream_zero]; exact .const _
    obtain ⟨h, e⟩ : ∃ h, s h ≠ 0 := by by_contra! o; exact n (funext o)
    obtain ⟨x1, x2⟩ := v.patch_price (p h e)
    exact (v.streams.width ⟨hb, m⟩ (v.shining A x s p)).arc
      ((hol (by eprice [i.y.pos]) A x).arc a b)
      (fun _ t => spin_disc x1 x2 (b t))
  exact (u.linear (starLinearEquiv K (A:=KC)).toLinearMap).congr fun _ _ =>
    (dye_eq g _ _ _).symm

end Valid

/-! ## Mask change -/

end Wharf

namespace Head.Roll.Streams

variable [E.Size] {f : ℝ} {b : Roll m K}

theorem keys {k : Mode m K} (i : CartInt k) : (score k).Keys :=
  fun q => by
    rcases q with ⟨h, p⟩
    rw [Score.write, ←row_entry]
    exact cartInt_k.mp (cartInt_pi.mp i _)

variable (w : b.Streams f) {h : Hue m} {a : Coord K}
include w

theorem mask_change {s t : Score m K} {j} (l : b.Lit h a) (p : s.Keys) (q : t.Keys)
    (e : t.hard = s.hard) (m : t.mask h = s.mask h + j)
    (u : ∀ h', h' ≠ h → t.mask h' = s.mask h') :
    b.stream t ((b.chart h).pos a) =
      KC.wave (j * b.mask h a.1) * b.stream s ((b.chart h).pos a) := by
  let x := (b.chart h).pos a
  let v (s : Score _ K) (h) :=
    if s.mask h ≠ 0 then b.voice s false h x else 1
  have tone (r) : b.tone r false x = v r h * ∏ g ∈ Finset.univ.erase h, v r g := by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    simp [Roll.tone, Score.active, Score.masks, Finset.prod_filter, v]
  have spot (s : Score _ K) (p : s.Keys) :
      v s h = KC.wave (s.mask h * b.mask h a.1) := by
    dsimp only [v, x]
    rw [w.voice p false _ a l]
    split
    · rfl
    · rename_i n
      rw [not_ne_iff.mp n, zero_mul, KC.wave_zero]
  rw [stream, stream, mul_left_comm, tone, tone]
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold Score.allHard Roll.loop
    rw [e]
  rw [spot t q, spot s p, m, add_comm _ j, add_mul, KC.wave_add, ←mul_assoc]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun g hg => ?_)
  unfold v Roll.voice Roll.sing
  rw [u g (Finset.mem_erase.mp hg).1, e]

theorem spot {k} (p : CartInt k) {j} (q : IntK j) (l : b.Lit h a) :
    b.stream (score (k + spot h j)) ((b.chart h).pos a) =
      KC.wave (j * b.mask h a.1) * b.stream (score k) ((b.chart h).pos a) := by
  apply w.mask_change l (keys p) (keys (p.add (cartInt_spot _ (cartInt_k.mpr q))))
  · funext g
    apply Prod.ext
    · funext p i
      change (k + Yard.spot h j) (clock g (.knot p i)) = k (clock g (.knot p i))
      simp [Yard.spot, maskClock, clock]
    · funext p i
      change (k + Yard.spot h j) (clock g (.tick p i)) = k (clock g (.tick p i))
      simp [Yard.spot, maskClock, clock]
  · change k (maskClock h) + Yard.spot h j (maskClock h) = _
    rw [spot_mask]; rfl
  · intro g e
    change k (maskClock g) + Yard.spot h j (maskClock g) = k (maskClock g)
    simp [Yard.spot, maskClock, clock, e]

end Head.Roll.Streams

namespace Wharf.Valid

variable [Camera] [Flute] [E.Size] [Pen.Press] [CameraLaw] [Return] [Heads] [Streams]
variable {i : Issue} {g : Wharf i} (v : g.Valid)
include v

theorem mask_dye (A x k h a j) (ik : CartInt k) (ij : IntK j)
    (_ : x ∈ g.yard.patch h) (w : g.yard.Witness h x a) :
    g.dyeG A x (score (k + spot h j)) =
      KC.wave (-(j * g.yard.psi h A a.1)) * g.dyeG A x (score k) := by
  refine (dye_eq g _ _ _).trans (Eq.trans ?_ (congrArg (_ * ·) (dye_eq g _ _ _).symm))
  obtain ⟨l, e, p⟩ := v.slide A w
  have z : i.roll.mask h (Wharf.slide i (A 0) (A 1) h a).1 = g.yard.psi h A a.1 :=
    congrArg (fun u : Roll.Packet K => i.roll.penMask h u.1 u.2.1) p
  rw [←e, v.streams.spot ik ij l, map_mul, KC.conj_wave, z]

theorem dye (A x k q) (ik : CartInt k) (p : g.Allowed x k)
    (w : ∀ h, score k h ≠ 0 → ∃ a, g.yard.Witness h x a ∧
      ∀ j, q (clock h j) = g.yard.shift h A a j) :
    g.dyeG A x (score k) = waveZ k (-q) := by
  refine (dye_eq g _ _ _).trans ?_
  choose! a u r using w
  have l : i.roll.ShinesAt (score k) (spun A x)
      (fun h => Wharf.slide i (A 0) (A 1) h (a h)) := by
    intro h n
    obtain ⟨m, e, _⟩ := v.slide A (u h n)
    exact ⟨m, e⟩
  rw [v.streams.riff (Roll.Streams.keys ik) l, KC.conj_phase, waveZ, pairZ_mode,
    dotProduct_neg, KC.wave, mul_neg, dotProduct, sum_clock]
  simp only [p.1, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]
  refine congrArg (fun z => KC.phase (-z)) (Finset.sum_congr rfl fun h _ => ?_)
  by_cases n : score k h = 0
  · have z (j) : k (clock h j) = 0 := by rw [row_entry k, n]; cases j <;> rfl
    simp [Roll.riff_mute n, z]
  rw [(v.slide A (u h n)).2.2]
  simp only [r h n]
  rw [←dot_embed]
  change _ = 2 * K.pi * (k ⬝ᵥ g.yard.gear h A (a h))
  rw [dot_gear, mul_add, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne'), add_comm]
  rfl

variable (hy : g.yard.Proper)
include hy

theorem weather [FourierTheory] : g.Weather := by
  intro z hz f l p a
  simp only [weather_mode l p]
  have e (q) (o : g.yard.Outfit z q) (k) (ik : CartInt k) (t) (ht : t ∈ delta) :
      waveZ k (-q t) * Clock.mode f k (z t) =
      g.dyeG (z t).1 (z t).2 (score k) * Clock.mode f k (z t) := by
    by_cases b : Clock.mode f k (z t) = 0
    · simp [b]
    have d := a k ik t ht b
    rw [v.dye _ _ _ _ ik d (fun h n => o.match_shift t ht h (d.2 h n))]
  obtain ⟨q, o⟩ := hy.outfit hz
  exact ⟨fun h k ik => (h q o k ik).congr (e q o k ik),
    fun h q w k ik => (h k ik).congr (fun t ht => (e q w k ik t ht).symm)⟩

end Wharf.Valid

/-! ## The ratio for nearby poses -/

namespace Yard
variable [E.Size] {ρ : Type} [Finite ρ] {y : Yard m ρ} {z z' : K → (ρ → K) × K4}
  {a a' : ThreadBase m}

private theorem dress_extra (t i) :
    y.dress z a t (dial _ (.inr i)) = 0 := by
  rw [dress, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro h _
  split
  · exact embed_extra ..
  · rfl

private theorem dress_none {h} (p : (z 0).2 ∉ y.patch h) (t i) :
    y.dress z a t (clock h i) = 0 := by
  rw [dress, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro c _
  split
  · rename_i m
    exact embed_ne _ (fun e : h = c => p (e ▸ m)) _
  · rfl

namespace Proper
variable [Camera] [Flute] [Pen.Press] [CameraLaw] [Return] [Heads] [ArcTheory]
variable (hy : y.Proper)
include hy

theorem patches {x x'} (p : x' ∈ disc y.skin.cost x) (h) :
    x ∈ y.patch h ↔ x' ∈ y.patch h :=
  ⟨fun m => hy.tiny_patch m p, fun m => hy.tiny_patch m (by rw [disc_eq p]; exact mem_disc_self)⟩

variable (w : y.Thread z a) (w' : y.Thread z' a')
  (near : ∀ t ∈ delta, z' t ∈ disc y.skin.cost (z t))
include w w' near

theorem dress_jump {t} (ht : t ∈ delta) (i) :
    Roll.NearTurn y.pin (y.dress z' a' t i - y.dress z a t i) := by
  have zero : Roll.NearTurn y.pin 0 := ⟨0, by simp, by simp⟩
  obtain ⟨⟨h, i⟩|j, rfl⟩ := (dial _).surjective i
  swap
  · rwa [dress_extra, dress_extra, sub_self]
  change Roll.NearTurn _ (y.dress z' a' t (clock h i) - y.dress z a t (clock h i))
  have e := hy.patches (near 0 zero_mem_delta).snd h
  by_cases p : (z 0).2 ∈ y.patch h
  swap
  · rwa [dress_none p, dress_none (e.not.mp p), sub_self]
  have f := w.flight h p
  have f' := w'.flight h (e.mp p)
  rw [dress_clock p, dress_clock (e.mp p),
    ← sub_add_sub_cancel _ (y.shift h (z t).1 (a' h t) i) _]
  refine Roll.NearTurn.add ?_ (hy.tiny_jump (f.patch t ht) (near _ ht).snd
    (f.witness t ht) (f'.witness t ht) _ _)
  refine ⟨0, by simp, ?_⟩
  simpa [gear, embed_clock] using
    (hy.tiny_sky (hy.witness_lit (f'.witness t ht)) (near _ ht).fst).apply (clock h i)

theorem dress_ratio [IntegrationTheory] :
    ∃ Q, Arc Q ∧ ∀ t ∈ delta, Price y.pin (Q t) ∧
      ∀ k, CartInt k → waveZ k (-y.dress z a t) * star (waveZ k (-y.dress z' a' t)) =
        waveZ k (Q t) := by
  have d := (hy.dress_outfit w').arc.sub (hy.dress_outfit w).arc
  have j {t} := hy.dress_jump w w' near (t:=t)
  choose p ip dp using j zero_mem_delta
  refine ⟨_, d.sub (.const p), fun t ht => ⟨price_pi_iff.mpr (fun i => ?_), fun k ik => ?_⟩⟩
  · have pos : 0 < y.pin := by eprice [hy.register.pos]
    have t := no_jump pos (d.apply i) (fun _ h => j h i) ht
    dsimp only [Pi.sub_apply] at t ⊢
    simpa only [sub_add_sub_cancel] using t.add (dp i)
  have pi : CartInt p := cartInt_pi.mpr fun i => cartInt_k.mpr (ip i)
  rw [waveZ_sub_right, ik.waveZ_eq_one pi, div_one, KC.star_def, conj_waveZ,
    waveZ_neg_left, waveZ_neg_right k (y.dress z' a' t), inv_inv, ←waveZ_add_right,
    add_comm, ←sub_eq_add_neg]

end Proper
end Yard

namespace Wharf.Valid

variable [Camera] [Flute] [E.Size] [Pen.Press] [CameraLaw] [Return] [Heads] [Streams]
variable {i : Issue} {g : Wharf i} (v : g.Valid)

theorem raw_score (s : Head.Score m K) : score s.rawClock = s := by
  funext h
  have j (i) := row_entry s.rawClock h i
  simp only [Score.rawClock, clock, Equiv.symm_apply_apply] at j
  exact Prod.ext (Prod.ext (funext fun _ => funext fun _ => (j (.knot _ _)).symm)
    (funext fun _ => funext fun _ => (j (.tick _ _)).symm)) (j .mask).symm

theorem raw_int {s : Head.Score m K} (k : s.Keys) : CartInt s.rawClock := by
  refine cartInt_pi.mpr fun j => cartInt_k.mpr ?_
  unfold Score.rawClock
  cases (dial m).symm j
  · exact k _
  exact IntK.zero

include v
theorem dressed {z q} (o : g.yard.Outfit z q)
    {t} (ht : t ∈ delta) (s) (k : s.Keys)
    (p : ∀ h, s h ≠ 0 → (z t).2 ∈ g.yard.patch h) :
    g.dyeG (z t).1 (z t).2 s = waveZ s.rawClock (-q t) := by
  refine (congrArg _ (raw_score s).symm).trans (v.dye _ _ _ _ (raw_int k) ?_ ?_)
  · exact ⟨fun j => by simp [Score.rawClock], by rw [raw_score]; exact p⟩
  · rw [raw_score]
    exact fun h n => o.match_shift t ht h (p h n)

variable [ArcTheory] [IntegrationTheory] (hy : g.yard.Proper)
include hy
theorem ratio {z z'} : z ∈ g.yard.poses → z' ∈ g.yard.poses →
    (∀ t ∈ delta, z' t ∈ disc g.yard.skin.cost (z t)) →
    ∃ Q : K → Mode i.menu K, Arc Q ∧ ∀ t ∈ delta,
      Price (i.y.f * (db i.menu * c 10)) (Q t) ∧
      (∀ h, ((z t).2 ∈ g.yard.patch h ↔ (z' t).2 ∈ g.yard.patch h)) ∧
      ∀ s : Head.Score i.menu K, (∀ q, IntK (s.write q)) →
        (∀ h, s h ≠ 0 → (z t).2 ∈ g.yard.patch h) →
        g.dyeG (z t).1 (z t).2 s * star (g.dyeG (z' t).1 (z' t).2 s) =
          waveZ s.rawClock (Q t) := by
  intro h h' near
  obtain ⟨a, w⟩ := hy.day.thread h
  obtain ⟨a', w'⟩ := hy.day.thread h'
  obtain ⟨Q, b, r⟩ := hy.dress_ratio w w' near
  refine ⟨Q, b, fun t ht => ?_⟩
  have e := hy.patches (near t ht).snd
  refine ⟨(r t ht).1, e, fun s k p => ?_⟩
  refine Eq.trans (congrArg₂ (· * ·)
    (v.dressed (hy.dress_outfit w) ht s k p)
    (congrArg star (v.dressed (hy.dress_outfit w') ht s k (fun h n => (e h).mp (p h n))))) ?_
  exact (r t ht).2 _ (raw_int k)

end Wharf.Valid

end

/-!
# II. Estates of transition weather

We connect the raw credential (yard) with both choices of regime
in ADS dann. This includes preparing raw profiles carried through
the long-wave transition and the larger space.

* Common geography from the skin and the weather calendar.
* The extra yard wind is simply an axial shift.
* For the large wharf, verify the sandwiching of weather choices,
  and load the warranted inks.
* Combine with the Cartesian phase criterion.
-/

section
section
variable [Zoom] {i : Issue}

namespace Issue.Credible

variable [Camera] [Flute] [Calendar]
variable (h : i.Credible)
include h

theorem exhibit : ∃ a : i.Exhibit, Wx.Festival i.y i.concert a :=
  Calendar.launch _ _ h.ready rfl

omit [Camera] [Flute] [Calendar] in
theorem wx : Wx.Climate i.y i.ann :=
  ⟨i.cost, by eprice [i.y.pos], h.regular⟩

omit [Camera] [Flute] [Calendar] h in
private theorem july (i : Issue) : Wx.Day i.y (i.y.x * i.menu.v 237) (i.y.f / i.menu.v 241.1) :=
  ⟨⟨by eprice [i.y.pos], by eprice [i.y.pos]⟩, ⟨by eprice [i.y.pos], by eprice [i.y.pos]⟩⟩

variable [Wx.SkyTheory]

/-- Backyard poses are through the base area and the auxiliary
parameter does not move (so we can afford shifts by this parameter). -/
theorem pose {ρ : Type} {z} (hz : z ∈ i.julyVenue ρ) :
    Arc z ∧ (z 0).2 ∈ i.area ∧ ∀ t ∈ delta, (z t).1 = (z 0).1 ∧
      (z t).2 ∈ disc (i.y.x * i.menu.v 220) (z 0).2 := by
  obtain ⟨a, _⟩ := h.exhibit
  obtain ⟨⟨σ, sky⟩, ⟨p, u, e⟩, area⟩ := hz
  have w := h.wx.air
  obtain ⟨_, s, v⟩ := (w.active_day (july i) (Wx.down _ a 1)).probe (Set.mem_singleton _) u
  obtain ⟨arc, move⟩ := w.active_move s v
  refine ⟨((Arc.const σ).congr (fun t ht => (sky t ht).symm)).pair (arc.congr e.symm), area, fun t ht => ?_⟩
  refine ⟨(sky t ht).trans (sky _ zero_mem_delta).symm, ?_⟩
  change (Prod.snd ∘ z) t ∈ disc _ ((Prod.snd ∘ z) 0)
  rw [e ht, e zero_mem_delta]
  exact (move ht).snd.mono (by eprice [i.y.pos])

end Issue.Credible

namespace Issue

def windMap (i : Issue) : (K × K) →ₗ[K] (K × K) where
  toFun p := i.drift p.1 p.2
  map_add' _ _ := by simp [drift, add_div, add_mul]
  map_smul' _ _ := by simp [drift, mul_assoc, mul_div_assoc]

local notation "v₀" => i.y.f * (db i.menu * c 11.9)

theorem Credible.variation (h : i.Credible) {u u' : K × K}
    (hu : Price (0.1 * (v₀)) (u' - u)) :
    Price (i.y.f * (db i.menu * c 11.8)) (i.windMap u' - i.windMap u) := by
  rw [←map_sub]

  change Price _ ((u' - u).1 / i.ann.red / i.ann.pocketUnit, (u' - u).2 * 3 / i.ann.pocketUnit)
  rw [h.regular.red, T.Glide.Spine.pocketUnit]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  have k : ExactPrice 0 (3:K) := by zprice []
  have r : ExactPrice 0 (K.sqrt 3) := by simpa using k.sqrt (by norm_num)
  have m := h.regular.len.inv.mul h.regular.a.val
  exact ⟨((hu.fst.mul r.inv.price).mul m).mono (by eprice [i.y.pos]),
    ((hu.snd.mul k.price).mul m).mono (by eprice [i.y.pos])⟩

end Issue

namespace Wharf.Valid

open Wx
variable [Camera] [Flute] [Calendar] [Fares] [SkyTheory]
variable {g : Wharf i} (v : g.Valid)

omit [Request] [Design] [Forecast] [Camera] [Flute] [Calendar] [Fares] [SkyTheory] in
private theorem reflexive (s) : Covers s s :=
  fun _ u _ z => ⟨_, u, z, ⟨le_rfl, le_rfl, le_rfl, id⟩, rfl⟩

omit [Request] [Design] [Forecast] [Camera] [Flute] [Calendar] [Fares] [SkyTheory] in
private theorem transitive {s t u} (a : Covers s t) (b : Covers t u) : Covers s u := by
  intro _ x _ z
  obtain ⟨_, y, z, r, e⟩ := b _ x _ z
  obtain ⟨_, p, z, q, f⟩ := a _ y _ z
  exact ⟨_, p, z, ⟨q.time.trans r.time, q.pass.trans r.pass, q.ang.trans r.ang, q.axial ∘ r.axial⟩, f.trans e⟩

include v
theorem sandwich :
    Covers (warm i.y) g.cold ∧ Covers g.cold (Wx.day i.y g.T g.B) ∧
      ∀ s ∈ g.cold, Plan i.y i.ann s := by
  have h := v.credible.wx
  have d := h.air.active_day v.day
  have w := transitive (v.festival.stage.outfit.fly.ladder (r := 1) ⟨le_rfl, by norm_num⟩).from_warm (d _)
  cases e : g.idle
  · rw [v.payout e]
    refine ⟨w, reflexive _, ?_⟩
    rintro _ rfl
    exact h.day_plan v.day
  · rcases v.idle e with b|⟨a, r, b⟩
    · rw [b.cold]
      exact ⟨reflexive _, w, fun _ => h.plan_warm⟩
    · rw [b.cold]
      have s := b.festival.stage.outfit.fly.ladder b.range
      exact ⟨s.from_warm, d _, fun _ => s.plan⟩

end Wharf.Valid

variable [Camera] [Flute] [Calendar] [Fares] [E.Size] [Shell]

namespace Issue.Credible

theorem cert [Pen.Press] [Heads] [Wx.SkyTheory] (h : i.Credible) : i.Backyard where
  pose _ _ := h.pose
  proper ρ _ o v use uv mv := by
    obtain ⟨_, a⟩ := h.exhibit
    refine {
      setting := ⟨_, h.ready, rfl, rfl, h.suite.setting o use⟩
      limit_pos := h.receipt.well.register.limit_pos
      limit := le_rfl
      growing := h.receipt.well.register.growing
      mask := ⟨le_rfl, by change (257:ℝ) ≤ _; norm_num⟩
      gleam := by simp [harbor]
      day := a.stage.base (july i) (h.suite.shelter o) ?_ ?_ rfl
      wind := ⟨uv.lifts.linear i.windMap,
        fun b => ((uv.hol b).linear i.windMap).mono (disc_anti ?_)⟩
      variation := fun A B t => h.variation (mv A B t).price
      arc_wind := ?_
      arc_cut := fun hz _ _ => (h.suite.cut_probe o).trip (h.wx.day_plan (july i)) hz.2.1
    }
    · exact fun _ ⟨σ, e⟩ => (Arc.const σ).congr fun t ht => (e t ht).symm
    · exact fun σ => ⟨σ, fun _ _ => rfl⟩
    · change _ ≤ i.y.f * (db i.menu * c 11.9)
      eprice [i.y.pos]
    · intro z hz
      exact (Arc.const ((i.harbor ρ o v).wind (z 0).1)).congr fun t ht =>
        congrArg _ ((h.pose hz).2.2 t ht).1.symm

end Issue.Credible

namespace Wharf.Valid
open scoped ZoomCalc.KGrow
variable {g : Wharf i} (v : g.Valid)
include v

theorem proper : g.yard.Proper where
  setting := ⟨_, v.credible.ready, rfl, rfl, v.credible.suite.setting _ v.usage⟩
  limit_pos := v.limit_pos
  limit := v.limit
  growing := v.growing
  mask := v.mask
  gleam := v.gleam
  day := v.festival.stage.day v.day (v.credible.suite.shelter _) rfl
  wind := by
    change UniformZ _ (fun A : KV 3 => i.windMap (A 0, A 1))
    refine ⟨.linear (.pair (LiftsOn.id.apply _) (LiftsOn.id.apply _)) _, ?_⟩
    exact fun _ _ a _ => ((a.apply 0).pair (a.apply 1)).linear i.windMap
  variation σ τ t := by
    have p := t.price
    refine v.credible.variation (u := (σ 0, σ 1)) (u' := (τ 0, τ 1)) ?_
    refine Price.mono (p := g.yard.skin.cost) ?_ ?_
    · exact And.intro (p.apply 0) (p.apply 1)
    · change _ ≤ i.y.f * (db i.menu * c 11.9)
      eprice [i.y.pos]
  arc_wind hz := by
    have a := ((v.credible.wx.day_plan v.day).visits hz).fair.arc
    exact ((a.apply 0).pair (a.apply 1)).linear i.windMap
  arc_cut hz _ _ := (v.credible.suite.cut_probe _).trip (v.credible.wx.day_plan v.day) hz

omit [Fares] in
theorem sent {e I} (idle : g.idle = true) (s : g.Send e I) :
    g.yard.Launches i.post e I := by
  suffices e.Valid ∧ g.yard.Dye e.hue I from
    ⟨v.credible.suite.length, .inl rfl, this.1, this.2, v.fixed idle⟩
  cases s with
  | initial t =>
    exact ⟨t.1, .const 1, by intros; rfl, by intros; exact .const 1,
      by intros; exact .const 1⟩
  | stamp act t hf dup =>
    exact ⟨t.1, (act.festival.stage.dyes v.day (v.credible.suite.shelter _) rfl).stamp hf dup⟩
  | wrap act t _ hf dup =>
    exact ⟨t, (act.festival.stage.dyes v.day (v.credible.suite.shelter _) rfl).wrap hf
      (by kgrow [act.range.2]) dup⟩

end Wharf.Valid

end

public theorem makeQuay [Camera] [Flute] [Calendar] [Fares] [E.Size] [Shell]
    [Wx.SkyTheory] [Pen.Press] [CameraLaw] [Return] [Heads] [Streams]
    [ElemTheory] [FourierTheory] [ArcTheory] [IntegrationTheory] : Quay where
  backyard := Issue.Credible.cert
  festival := Issue.Credible.exhibit
  scene v := {
    proper := v.proper
    shelter := v.credible.suite.shelter _
    climate := v.credible.wx
    plan := v.sandwich.2.2
    covers := v.sandwich.2.1
    inherits := v.sandwich.1
    send := v.sent
    dye := v.dye
    mask := v.mask_dye
    weather := v.weather v.proper
    dyeGLiftsOn := v.liftsOn
    unit := v.unit
    unit_star := v.unit_star
    deck := v.deck
    tiny := v.tiny
    ratio := v.ratio v.proper
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.makeQuay

end

/-!
# III. Activating all transition colors

`Bill` for ADS dann.
We want an algebra on `Sheet`, with insertion of markers.
It must satisfy the Blue criteria and have the right inert
subalgebra. The latter comes from the wharf's cold probes.
Here there's only a single clock block, all to be activated;
no ground fields involving any clocks.

* Air: algebra of cold ground fields.
* At the day-only probes (non-idle case) we can use the raw algebra
  itself; clock mean closure follows even just from the Pale
  criterion of the tensor argument and that the whistle is zero.
* Otherwise we also use pairing engines at each color separately,
  then activate simultaneously using the tensor theorem. To get
  monotonicity we use the monotone one-color result and leastness.
-/

open Octave

section
variable [Zoom]

namespace Octave.Console

variable [Tensor] [E.Size] [HullTheory] [IntegrationTheory] [FourierTheory]
  {α β ρ : Type} {ι : α → Type} [LinearOrder α]
  [Finite α] [∀ a, Finite (ι a)] [Finite ρ]

/-- Closure under full focus mean. -/
theorem Pale.keeps_mean {c : Console m β ρ} {u : Stop m ι}
    {V : FieldSpace β ι ρ} (p : c.Pale u 0 V) (fr : c.Framed)
    {f} (hf : V f) : V (u.mean f) := by
  apply ((Tensor.ready u fr).pale p).decode ((u.normal_mean β ρ).good (p.crew.good hf))
    (u.still_mean f).loop
  intro k ik n
  have hk : k = 0 := by_contra fun ne => n (by rw [u.coeff_mean f ik, ite_eq_right ne])
  subst k
  refine ⟨f, hf, fun r ir a => ?_⟩
  rw [u.coeff_mean f ir]
  split
  · rfl
  rename_i nr
  by_contra h
  rcases ((p.coat hf).modes r ir h).2 with rfl|hr
  · exact nr rest_zero
  · exact play_rest 0 (by rw [rest_zero]; exact Like.played a hr.play)

end Octave.Console

namespace Wharf
variable {i : Issue} {g : Wharf i}

section Air

open Hull

variable [Camera] [Flute] [E.Size] [Quay]

namespace Valid
variable (v : g.Valid)
include v

theorem air_coeffs [HullTheory] : Coeffs g.air where
  toStable := by
    have probes : Stable fun p : Desk => Good p ∧
        Wx.Test i.ann g.cold (Function.curry (p ())) := by
      simp only [Wx.test_iff_trip, Function.curry]
      refine stable_good.forall_of_and fun s => stable_good.forall_of_and fun hs =>
        stable_good.forall_of_and fun A => stable_good.forall_of_and fun x =>
          stable_good.forall_of_and fun w => ?_
      have e := (v.scene.plan s hs).visits w
      exact stable_arc () (e.fair.arc.pair e.arc)
    exact ((stable_uniform g.w).and probes).congr fun _ =>
      ⟨fun ⟨u, _, t⟩ => ⟨u (), t⟩, fun h => ⟨fun _ => h.uniform, fun _ => h.uniform.lifts, h.test⟩⟩
  one := ⟨⟨.const _, fun _ => .const _⟩, fun _ _ _ _ _ => .const _⟩
  mul hp hq :=
    ⟨⟨hp.uniform.lifts.mul hq.uniform.lifts, fun z => (hp.uniform.hol z).mul (hq.uniform.hol z)⟩,
      fun _ hs _ _ w => (hp.test hs w).mul (hq.test hs w)⟩

theorem air_basis [HullTheory] [ArcTheory] : BasisSet g.air where
  toCoeffs := v.air_coeffs
  hol hp _ z := ⟨_, hp.uniform.hol z⟩
  dx {p} hp j := by
    let r := max (Wx.tiny i.y) g.w
    let F (d : K4) : Desk := fun _ z => p () (z.1, z.2 + d)
    have mem (d) (hd : d ∈ disc r 0) : g.air (F d) := by
      refine ⟨⟨hp.uniform.lifts.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const d)))
        (Set.mapsTo_univ _ _), fun z _ a h => hp.uniform.hol (z.1, z.2 + d)
          (a.fst.pair (a.snd.add (.const d))) ?_⟩, Wx.test_iff_trip.mpr ?_⟩
      · intro t ht
        rw [disc, Set.mem_ofPred_eq, Prod.mk_sub_mk, add_sub_add_right_eq_sub]
        exact h ht
      intro s hs A x w
      have e := (v.scene.plan s hs).visits w
      refine hp.test.trip hs (e.nudge e.fair.arc (e.arc.add (.const d)) ?_)
      exact fun _ _ => High.pair mem_disc_self (by simpa [disc] using disc_anti (le_max_left ..) hd)
    have hol (b z) : Hol (fun d => F d b z) (disc r 0) := by
      intro a ha h
      exact hp.uniform.hol z ((Arc.const _).pair ((Arc.const _).add ha))
        fun _ ht => High.pair mem_disc_self (by simpa [disc] using disc_anti (le_max_right ..) (h ht))
    convert v.air_coeffs.hol_difZ mem hol (Pi.single j 1) using 1
    funext b z
    rw [Ground.dx, ← difZ_line (x := 0), ← difZ_line (x := z.2)]
    simp [F]

theorem buys : i.Buys true g.air := by
  intro f hf
  change i.Pattern f at hf
  refine ⟨⟨hf.uniform.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ _ _), fun z _ a h =>
    hf.uniform.hol z.2 a.snd ?_⟩, Wx.test_iff_trip.mpr fun s hs _ _ t =>
      hf.arc.trip (v.scene.plan s hs) t⟩
  have e : 3 * i.y.nextDialPrices.δ ≤ g.w := by
    change 3 * (i.y.f * db i.y.page) ≤ i.y.f * db i.y.page * c 13.55; eprice [i.y.pos]
  exact fun _ ht => (disc_anti e (h ht)).snd

theorem vault [Agate] : i.Vault (some g.e) g.air :=
  v.credible.vault _ v.buys

theorem framed [Agate] [HullTheory] [ArcTheory] : g.console.Framed :=
  v.vault.framed _ v.usage v.air_basis

end Valid

end Air

abbrev Run (m : Menu) [E.Size] := Grammar Unit Unit (Keys m) (Fin 3)

def box : Set (MI Unit) := Set.univ

omit [Request] [Design] [Forecast] [Zoom] in
theorem down : MI.Down box := ⟨trivial, fun _ _ => trivial⟩

variable [E.Size]

def start (g : Wharf i) : Run i.menu :=
  GroundGrammar.raise (fun _ => g.air)

theorem enter (d) (p : Desk) : g.start d p.inert ↔ g.air p :=
  GroundGrammar.raise_inert

theorem still (p : Desk) : (stop m).Still p.inert :=
  by intro; rfl

variable [Camera] [Flute] [Quay]

def raw (g : Wharf i) : Space i.menu :=
  g.console.Mild g.sleeve

namespace Valid
variable (v : g.Valid)
include v

theorem fits : g.console.Fits (stop _) g.sleeve (fun _ => g.yard) :=
  ⟨fun _ => v.scene.proper, fun _ => rfl, id, by
    change i.y.f * (db i.y.page * c 11.9) ≤ i.y.f * db i.y.page * c 13.55
    eprice [i.y.pos], le_rfl, rfl⟩

theorem wax [Wash] : g.console.Wax (stop _) g.sleeve (fun _ => g.yard) :=
  v.fits.wax

variable [Lawn]

theorem raw_air {p} (hp : g.air p) : g.raw p.inert := by
  have wide (b) : UniformZ g.w (p.inert (ι := Keys i.menu) b) :=
    ⟨hp.uniform.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ _ _), fun z _ a h =>
      hp.uniform.hol _ a.snd fun _ ht => (h ht).snd⟩
  refine ⟨⟨fun b => (wide b).lifts, fun _ _ =>
    (v.scene.proper.law.stationary _ hp.uniform.lifts).mpr ?_⟩, fun b z _ => (wide b).hol z, wide⟩
  intro z hz
  obtain ⟨_, hs, t⟩ := v.scene.covers.trip (by rfl) hz
  exact hp.test.trip hs t

/-- In the non-idle case, raw tests already give cold. -/
theorem air_raw (idle : g.idle = false) {p} (hp : g.raw (Ground.inert p)) :
    g.air p := by
  have l : Lifts (p ()) := (hp.uniform ()).lifts.comp
    ((LiftsOn.const 0).pair LiftsOn.id) (Set.mapsTo_univ _ _)
  refine ⟨⟨l, fun z _ a h => (hp.uniform ()).hol (0, z) ((Arc.const 0).pair a)
    (fun _ ht => High.pair mem_disc_self (h ht))⟩, Wx.test_iff_trip.mpr ?_⟩
  rw [v.payout idle]
  rintro _ rfl A x t
  exact (v.scene.proper.law.stationary _ l).mp (hp.breeze.grows () 0)
    (fun u => (A u, x u)) t

variable [HullTheory] [ArcTheory]

theorem cold : g.console.Cold (stop _) g.sleeve box g.start where
  sound :=
    { down := down
      cut := by intro _ _ _ h; cases h
      stable _ := GroundGrammar.stable_raise v.air_coeffs.toStable
      one := ⟨_, v.air_coeffs.one, rfl⟩
      mul := by rintro _ _ _ _ _ ⟨_, p, rfl⟩ ⟨_, q, rfl⟩; exact ⟨_, v.air_coeffs.mul p q, rfl⟩
      free := by rintro _ _ _ ⟨_, _, rfl⟩ _ _ h; cases h
      dx := by rintro _ _ _ ⟨_, p, rfl⟩ j; exact ⟨_, v.air_basis.dx p j, rfl⟩ }
  base p := (enter 0 p).mpr
  mild := by rintro _ _ _ ⟨_, p, rfl⟩; exact v.raw_air p
  still := by rintro _ _ _ ⟨_, _, rfl⟩; exact still _

variable [Agate]

omit [Lawn] in
theorem soil [Pen.Press] [Heads] [Streams] (h) :
    Unary.Soil g.console (stop _) g.sleeve (fun _ => g.yard) h (Wx.extra i.y) where
  fits := v.fits
  basis := v.air_basis
  co := v.vault.coffers h (.inl rfl)
  register := v.credible.receipt.well.register
  lanes := v.credible.ready.streams.lanes
  balanced := v.credible.receipt.well.ink.balanced
  nonneg := by eprice [i.y.pos]
  le := by rw [Wx.extra, div_eq_mul_inv]; exact le_rfl

variable [Wash] [Tensor] [IntegrationTheory] [FourierTheory]

theorem raw_paid (idle : g.idle = false) (V : Wharf i → Space i.menu)
    (eq : V g = g.raw) : g.Paid V := by
  have blue := v.wax.blue rfl (fun _ => v.raw_air)
  constructor
  · exact v.framed
  all_goals rw [eq]
  · exact v.wax.coeffs
  · exact fun _ => ⟨v.air_raw idle, v.raw_air⟩
  · exact id
  · exact blue.keeps_mean v.framed
  · exact fun _ => id
  · exact blue
  · simp [idle]
  · simp [idle]

end Valid

/-! ## Activating colors -/

open Unary

abbrev Stock (i : Issue) := Wharf i → Hue i.menu → Fuel Unit Unit (Keys i.menu) (Fin 3)

abbrev Garden (m : Menu) := Pot m Unit Unit (Keys m) (Fin 3)

abbrev Open (g : Wharf i) := g.Valid ∧ g.idle = true

structure Freight (g : Wharf i) (Q : Stock i) : Prop where
  box (h) : (Q g h).box = Wharf.box
  base (h) : (Q g h).T = g.start
  packed (h) : Packed g.console (stop _) g.sleeve h (Wx.extra i.y) (Q g h)
  mono {g'} : g'.Open → g.Allows g' → ∀ h, (Q g h).Feed (Q g' h)
  ink {e I} : g.Send e I →
    (pump g.skin e.hue (Wx.extra i.y)).Allowed (Q g e.hue) 0 e (fun _ => I)

/-- One-color grammar selected by the monotonicity theorem. -/
def plant (g : Wharf i) (Q : Stock i) (P : Garden i.menu) (h : Hue i.menu) : Run i.menu :=
  P g.console (stop _) g.sleeve (fun _ => g.yard) h (Wx.extra i.y) (Q g h)

/-- Mixed grammar. -/
abbrev Mix (g : Wharf i) (Q : Stock i) (P : Garden i.menu) (J : Run i.menu) :=
  g.console.Mixture (stop _) g.sleeve box Set.univ g.start (g.plant Q P) J

section
variable {Q : Stock i} {P : Garden i.menu}
  (F : ∀ {g : Wharf i}, g.Open → g.Freight Q)
  (S : Scion P)
include F S

omit [Quay] in
theorem mono {g' : Wharf i} (o : g.Open) (o' : g'.Open) (le : g.Allows g')
    {J J'} (m : g.Mix Q P J) (m' : g'.Mix Q P J') :
    Console.Includes box J' J := by
  apply m.least J' m'.warm.sound.toAlg
  · let h := Score.defaultHue i.menu
    intro d hd f hf
    apply m'.warm.inc hd
    rw [← (F o').base h]
    apply ((F o).mono o' le h).cold ((F o).box h ▸ hd)
    rwa [(F o).base h]
  · intro h mem d hd f hf
    apply m'.includes h mem hd
    have y : g'.yard = g.yard := le.yard
    have e : g'.sleeve = g.sleeve := by rw [sleeve, sleeve, y]
    unfold plant
    rw [y, e]
    exact S.mono (congrArg Yard.skin y.symm) ((F o).mono o' le h)
      (by rw [(F o).box]; exact hd) hf

variable [Pen.Press] [Heads] [Streams] [Agate] [HullTheory] [ArcTheory]

theorem lights (o : g.Open) (h) :
    Lights g.console (stop _) g.sleeve (fun _ => g.yard) h (Wx.extra i.y) (Q g h)
      (g.plant Q P h) :=
  S.lights (o.1.soil h) ((F o).packed h)

variable [Tensor] [Lawn] [Wash]

theorem mix (o : g.Open) : ∃ J, g.Mix Q P J := by
  refine Tensor.mixer box o.1.framed o.1.wax.calm _ _ _ o.1.cold ?_
  intro h _
  simpa only [(F o).box h, (F o).base h] using (lights F S o h).bulb

variable [IntegrationTheory] [FourierTheory]

theorem spaces : ∃ V : Wharf i → Space i.menu, ∀ g : Wharf i, g.Valid → g.Paid V := by
  have ex (g : Wharf i) : ∃ V, (g.Valid → g.idle = false → V = g.raw) ∧
      (g.Open → ∃ J, g.Mix Q P J ∧ V = J 0) := by
    by_cases o : g.Open
    · obtain ⟨J, m⟩ := mix F S o
      exact ⟨J 0, by simp [o.2], fun _ => ⟨_, m, rfl⟩⟩
    · exact ⟨_, fun _ _ => rfl, fun h => (o h).elim⟩
  choose V hraw hm using ex
  refine ⟨V, fun g v => ?_⟩
  cases e : g.idle
  · exact v.raw_paid e _ (hraw g v e)
  have o : g.Open := ⟨v, e⟩
  obtain ⟨J, m, eq⟩ := hm _ o
  constructor
  · exact v.framed
  all_goals rw [eq]
  · exact m.warm.sound.toAlg.coeffs
  · intro p
    rw [← enter 0]
    exact ⟨fun h => (still p).mean ▸ m.warm.mean down.zero h, m.warm.inc down.zero⟩
  · exact m.warm.mild down.zero
  · exact m.warm.keeps_mean down.zero
  · simp [e]
  · exact m.warm.blue v.cold v.wax.calm down.zero
  · intro a I _ s j k
    have inc := m.includes a.hue trivial
    obtain ⟨hp, hn, _⟩ := (lights F S o a.hue).marker
      (by rw [(F o).box]; exact down.zero) rfl (fun _ => v.scene.send e s) ((F o).ink s) j k
    exact ⟨inc down.zero hp, inc down.zero hn⟩
  · intro g' v' _ e' a
    obtain ⟨_, m', eq'⟩ := hm g' ⟨v', e'⟩
    rw [eq']
    exact fun h => mono F S o ⟨v', e'⟩ a m m' down.zero h

end

/-! ## Fuel for all active stages -/

omit [Quay] [E.Size] in
theorem Open.stage (o : g.Open) :
    Wx.Stage g.step ∧ Wx.period i.y g.exhibit g.step = g.cold := by
  rcases o.1.idle o.2 with w | ⟨_, r, a⟩
  · rw [w.step, Wx.period, ite_eq_left rfl, w.cold]; exact ⟨.inl rfl, rfl⟩
  · have hr : r ≠ 0 := (lt_of_lt_of_le (by norm_num) a.range.1).ne'
    rw [a.step, a.exhibit, Wx.period, ite_eq_right hr, a.cold]; exact ⟨.inr a.range, rfl⟩

omit [Quay] [Camera] [Flute] in
theorem coupon (d) : Wx.Coupon i.ann g.cold g.w = g.start d := by
  funext f
  apply propext
  constructor
  · intro h
    obtain ⟨p, u, t, e⟩ := h ()
    exact ⟨fun _ => p, ⟨u, t⟩, funext fun _ => e.symm⟩
  · rintro ⟨p, h, rfl⟩ _
    exact ⟨p (), h.uniform, h.test, rfl⟩

variable [Rates] [Lawn] [HullTheory] [ArcTheory]

/-- Staging. Choose per exhibit so moving between stages is monotone. -/
theorem freight :
    ∃ Q : Stock i, ∀ {g : Wharf i}, g.Open → g.Freight Q := by
  let w := i.y.f * db i.menu * c 13.55
  have ex (a : i.Exhibit) (h) : ∃ Q : ℝ → Fuel Unit Unit (Keys i.menu) (Fin 3),
      Wx.Festival i.y i.concert a → Wx.Agenda i.y i.concert a h box w Q := by
    by_cases v : Wx.Festival i.y i.concert a
    · obtain ⟨Q, hQ⟩ := v.agenda Unit (Keys _) h _ down w
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨fun _ => ⟨box, fun _ _ => False, fun _ _ => False, fun _ _ => False⟩, fun hv => (v hv).elim⟩
  choose Q hQ using ex
  refine ⟨fun g h => Q g.exhibit h g.step, ?_⟩
  intro g o
  have agenda (h) := hQ _ h o.1.festival
  have run (h) := (agenda h).runs o.stage.1 _ o.1.scene.shelter (Wx.extra i.y)
    (by eprice [i.y.pos]) le_rfl
  have base (h) : (Q g.exhibit h g.step).T = g.start :=
    funext fun d => by rw [(agenda h).cold _ _, o.stage.2]; exact coupon d
  refine ⟨fun h => (agenda h).box _, base, fun h => ⟨?_, (run h).1, ?_⟩, ?_, ?_⟩
  · rw [(agenda h).box, base]; exact o.1.cold
  · rw [show insert (stop i.menu).note g.sleeve.pre = Set.univ from
      Set.eq_univ_of_forall (fun _ => Set.mem_insert_iff.mpr (.inl (Subsingleton.elim _ _)))]
    exact (run h).2
  · intro g' o' le h
    rw [le.exhibit]
    exact (agenda h).mono o.stage.1 o'.stage.1 le.step
  · intro e I send
    have ne (init : e.initial) : e.val ≠ 23 := by
      intro eq
      cases s : solo e.pool <;>
        simp [Leaf.initial, Leaf.gold, Leaf.Valid, vertexSet, s, eq] at init
    cases send with
    | initial init =>
      have p := (run e.hue).1.one
      rw [Pump.Allowed, ite_eq_right (ne init)]
      exact ⟨1, p, by rwa [star_one], fun _ _ _ _ => rfl⟩
    | @stamp a r f act init t _ =>
      rw [act.exhibit, act.step, Pump.Allowed, ite_eq_right (ne init)]
      obtain ⟨p, n⟩ := (hQ a e.hue act.festival).stamp act.range 0 (fun _ => f) (fun _ => t)
      exact ⟨_, p, n, fun _ _ _ _ => rfl⟩
    | @wrap a r f act _ eq t _ =>
      rw [act.exhibit, act.step, Pump.Allowed, ite_eq_left eq]
      obtain ⟨p, n⟩ := (hQ a e.hue act.festival).native act.range 0 (fun _ => f) (fun _ => t)
      exact ⟨_, p, n, fun _ _ _ _ => rfl⟩

end Wharf

end

public theorem makeBill [E.Size] [Camera] [Flute] [Pen.Press] [Heads] [Streams] [Lawn] [Wash]
    [Agate] [Quay] [Rates] [Unary] [Tensor]
    [ArcTheory] [FourierTheory] [IntegrationTheory] [HullTheory] :
    Bill where
  spaces i := by
    obtain ⟨_, F⟩ := Wharf.freight (i := i)
    obtain ⟨P, S⟩ := Unary.graft (σ := Unit) (β := Unit) (ι := Wharf.Keys i.menu)
      (ρ := Fin 3) (m := i.menu)
    exact Wharf.spaces F S

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.makeBill

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
