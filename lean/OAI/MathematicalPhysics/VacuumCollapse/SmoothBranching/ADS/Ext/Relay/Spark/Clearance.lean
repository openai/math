module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSparkCriteria
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Snap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Clearance and pose admission

Start the implication from geometry criteria: unary pose
`Pose.seen`; tile twist `Couple.twist`. Here we take the
criteria through all probes of interest. See the guide in
`Criteria`; for the automatic probe tests and the final
pair analysis see further files.

First some scalar estimates and the markers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Spark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith RealArith
open ZoomCalc DSL Stave Wing Silo
open scoped Matrix
variable [Zoom]

/-! ## Price tests -/

section
variable {p q w : ℝ} {f g : K → K}

theorem Certain.congr (h : Certain w f) (e : Set.EqOn f g delta) :
    Certain w g :=
  h.imp fun _ h => ⟨fun t ht => e ht ▸ h.1 t ht, fun hw t ht => by
    rw [← e ht, ← e zero_mem_delta]
    exact h.2 hw t ht⟩

theorem Certain.mul (h : Certain w f) (k : Certain w g) :
    Certain w (fun t => f t * g t) := by
  obtain ⟨p, x, dx⟩ := h
  obtain ⟨q, y, dy⟩ := k
  refine ⟨p+q, fun t ht => (x t ht).mul (y t ht), fun hw t ht => ?_⟩
  rw [show f t * g t - f 0 * g 0 = f t * (g t - g 0) + (f t - f 0) * g 0 by karith]
  exact High.add (((x t ht).price.mul_high (dy hw t ht)).mono (by rarith))
    (((dx hw t ht).mul_price (y 0 zero_mem_delta).price).mono (by rarith))

theorem Certain.inv (h : Certain w f) : Certain w (fun t => (f t)⁻¹) := by
  obtain ⟨p, x, dx⟩ := h
  refine ⟨-p, fun t ht => (x t ht).inv, fun hw t ht => ?_⟩
  have h0 := x 0 zero_mem_delta
  rw [inv_sub_inv' (x t ht).ne_zero h0.ne_zero, ← neg_sub (f t)]
  exact (((x t ht).inv.price.mul_high (dx hw t ht).neg).mul_price h0.inv.price).mono (by rarith)

theorem Certain.const (w) {c : K} (hc : c ≠ 0) : Certain w (fun _ => c) :=
  (exists_exact hc).imp fun _ h => ⟨fun _ _ => h, fun _ _ _ => by rw [sub_self]; exact .zero⟩

theorem Certain.of_low (hw : 0 ≤ w) (h : Low p (f 0)) (m : Moves (p+w) f) :
    Certain w f := by
  obtain ⟨v, k⟩ := exists_exact h.ne_zero
  have vl := k.low_iff.mp h
  exact ⟨v, fun t ht => (add_sub_cancel (f 0) (f t)) ▸
      k.add ((m t ht).mono (by rarith [vl, hw])),
    fun _ t ht => (m t ht).mono (by rarith [vl])⟩

/-- Perturbation by high error. Here we use a valuation ceiling
on the *output*. -/
theorem Certain.change (h : Certain w f) (hw : 0 ≤ w)
    (l : Low p (g 0)) (k : ∀ t ∈ delta, High (p+w) (g t - f t)) :
    Certain w g := by
  obtain ⟨v, x, dx⟩ := h
  have y : Low p (f 0) := by
    rw [← sub_sub_cancel (g 0) (f 0)]
    exact l.sub ((k 0 zero_mem_delta).mono (by rarith [hw]))
  have vl := (x 0 zero_mem_delta).low_iff.mp y
  refine ⟨v, fun t ht => ?_, fun b t ht => ?_⟩
  · exact add_sub_cancel (f t) (g t) ▸
      (x t ht).add ((k t ht).mono (by rarith [vl, hw]))
  rw [show g t - g 0 = (g t - f t - (g 0 - f 0)) + (f t - f 0) by karith]
  exact (((k t ht).sub (k 0 zero_mem_delta)).mono (by rarith [vl])).add (dx b t ht)

/-- An arc already confined to one valuation is firm at width zero.
So `Certain` suffices also in this case. -/
theorem Certain.firm [ArcTheory] (h : Certain w f) (a : Arc f) :
    Tabs.arc.Firm w f := by
  rw [Tabs.arc_firm]
  obtain ⟨p, x, dx⟩ := h
  refine ⟨p, x 0 zero_mem_delta, ?_⟩
  rcases lt_or_ge 0 w with hw | hw
  · exact dx hw
  · exact fun t ht =>
      (a.high_sub (fun t ht => (x t ht).price) ht zero_mem_delta).mono (by rarith [hw])

/-! ## Phase slip -/

section
variable [ArcTheory] [IntegrationTheory]

/-- An arc high modulo integers can't change integer branch. -/
theorem moves_of_mod_int (a : Arc f) (hp : 0 ≤ p)
    (h : ∀ t ∈ delta, ∃ n, IntK n ∧ High p (f t - n)) : Moves p f := by
  have bound {z : K} (k : High p z) : -(1/2) < z ∧ z < 1/2 := by
    have d := ((k.add k).mono hp).abs_lt ExactPrice.one.low
    rw [abs_one, abs_lt] at d
    exact ⟨by karith [d.1], by karith [d.2]⟩
  have cmp {s t u v : K} (hs : s ∈ delta) (ht : t ∈ delta)
      (hu : IntK u) (hv : IntK v) (eu : High p (f s - u)) (ev : High p (f t - v)) : v ≤ u := by
    by_contra! e
    have m : u+1/2 ∈ Set.uIcc (f s) (f t) :=
      Set.mem_uIcc.mpr (.inl ⟨by karith [(bound eu).2],
        by karith [(bound ev).1, hu.add_one_le hv e]⟩)
    have sub : Set.uIcc s t ⊆ delta := by
      intro z hz
      have d : |z| ≤ max |s| |t| :=
        (Set.mem_uIcc.mp hz).elim (fun l => abs_le_max_abs_abs l.1 l.2)
          fun l => max_comm |t| |s| ▸ abs_le_max_abs_abs l.1 l.2
      rw [mem_delta] at hs ht ⊢
      exact (le_max_iff.mp d).elim hs.of_abs_le ht.of_abs_le
    obtain ⟨z, hz, r⟩ := intermediate_valueZ (a.lifts_delta.mono sub) m
    obtain ⟨n, hn, en⟩ := h z (sub hz)
    have k := hu.add_one_le hn (by karith [r, (bound en).2])
    karith [r, (bound en).1, k]
  obtain ⟨n, hn, en⟩ := h _ zero_mem_delta
  intro t ht
  obtain ⟨k, hk, ek⟩ := h t ht
  obtain rfl := (cmp zero_mem_delta ht hn hk en ek).antisymm
    (cmp ht zero_mem_delta hk hn ek en)
  simpa only [sub_sub_sub_cancel_right] using ek.sub en

theorem arc_wave [ElemTheory] (a : Arc f) (hp : 0 ≤ p)
    (h : ∀ t ∈ delta, ∃ n, IntK n ∧ High p (f t - n)) {k : K} (hk : Price (-p) k) :
    Arc (fun t => KC.wave (k * f t)) :=
  ((Arc.const k).mul a).wave fun t ht => by
    rw [← mul_sub]
    exact (hk.mul_high (moves_of_mod_int a hp h t ht)).price.mono (by rarith)

end

/-! ## Signals -/

variable {x y : K}

theorem NearOne.mono (h : NearOne x) (k : x ≤ y) : NearOne y :=
  fun t ht => (h t ht).trans k

theorem NearOne.bright (h : NearOne x) : Bright x :=
  ⟨1/2, by rarith, h _ (by rarith)⟩

theorem NearOne.split (h : NearOne (1 - (1-x)*(1-y))) : NearOne x ∨ NearOne y := by
  unfold NearOne
  by_contra! e
  obtain ⟨⟨a, ha, xa⟩, ⟨b, hb, yb⟩⟩ := e
  have d := h (1 - (1-a)*(1-b)) (by rarith [ha * hb])
  simp only [map_sub, map_mul, map_one] at d
  have a' := (K.real_strictMono ha).trans_eq (map_one _)
  have b' := (K.real_strictMono hb).trans_eq (map_one _)
  karith [xa * b', yb * xa, yb * a', d]

private theorem real_pos {a : ℝ} (ha : 0 < a) : 0 < K.real a := by
  simpa only [map_zero] using K.real_strictMono ha

theorem bright_split (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Bright (1 - (1-x)*(1-y))) : Bright x ∨ Bright y := by
  obtain ⟨a, ha, d⟩ := h
  have e : K.real (a/2) ≤ x ∨ K.real (a/2) ≤ y := by
    rw [map_div₀, map_ofNat]
    by_contra! e
    karith [e.1, e.2, d, hx*hy]
  exact e.imp (fun l => ⟨_, half_pos ha, l⟩) (fun l => ⟨_, half_pos ha, l⟩)

theorem bright_mono (h : Bright x) (k : x ≤ y) : Bright y :=
  let ⟨_, ha, d⟩ := h
  ⟨_, ha, d.trans k⟩

theorem bright_pos (h : Bright x) : 0 < x :=
  let ⟨_, ha, d⟩ := h
  (real_pos ha).trans_le d

theorem bright_one : Bright 1 :=
  ⟨1, by rarith, (map_one _).le⟩

theorem bright_change (h : Bright x) (k : High 0 (y - x)) : Bright y := by
  obtain ⟨a, ha, d⟩ := h
  have b := half_pos ha
  have e := k.abs_lt (ExactPrice.real b.ne').low
  rw [abs_of_pos (real_pos b), abs_lt] at e
  refine ⟨_, b, ?_⟩
  rw [map_div₀, map_ofNat] at *
  karith [e.1, d]

theorem arc_bound [ArcTheory] (a : Arc f)
    (h : ∀ t ∈ delta, f t ∈ Set.Icc 0 1) :
    Tabs.arc.Quiet 0 f :=
  Tabs.arc_quiet.mpr ⟨a, fun _ ht => a.high_sub (fun t ht =>
    Price.one.of_abs_le (by rw [abs_of_nonneg (h t ht).1, abs_one]; exact (h t ht).2)) ht zero_mem_delta⟩

theorem quiet_bright {t} (ht : t ∈ delta) (q : Tabs.arc.Quiet 0 f) :
    Bright (f t) ↔ Bright (f 0) :=
  let d := q.2.1 t ht
  ⟨fun h => bright_change h (neg_sub (f t) (f 0) ▸ d.neg), fun h => bright_change h d⟩

/-- Smooth taper at bright level. -/
def taper (x : K) : KC := K.smoothTransition (x+x+x+x - 1)

theorem taper_dark (h : ¬ Bright x) : taper x = 0 := by
  have e : ¬ (1:K)/4 ≤ x :=
    fun e => h ⟨1/4, by rarith, by simpa only [map_div₀, map_one, map_ofNat]⟩
  rw [taper, K.smoothTransition.zero_of_nonpos (by karith [e]), KC.ofK_zero]

theorem NearOne.taper_eq (h : NearOne x) : taper x = 1 := by
  have e : (1:K)/2 ≤ x := by simpa only [map_div₀, map_one, map_ofNat] using h (1/2) (by rarith)
  rw [taper, K.smoothTransition.one_of_one_le (by karith [e]), KC.ofK_one]

theorem taper_one : taper 1 = 1 := by
  rw [taper, K.smoothTransition.one_of_one_le (by karith), KC.ofK_one]

theorem taper_lifts {A R : Type} [Reps A R] {p : A → K} (h : Lifts p) :
    Lifts (fun t => taper (p t)) :=
  ((((h.add h).add h).add h).sub (.const 1)).smoothTransition.ofK

theorem taper_quiet [ElemTheory] (h : Tabs.arc.Quiet 0 f) :
    Arc (fun t => taper (f t)) := by
  obtain ⟨a, k⟩ := Tabs.arc_quiet.mp h
  refine (((((a.add a).add a).add a).sub (.const 1)).smoothTransition ?_).ofK
  intro t ht
  rw [sub_sub_sub_cancel_right, add_sub_add_comm, add_sub_add_comm (f t + f t),
    add_sub_add_comm (f t)]
  have d := (k t ht).price
  exact ((d.add d).add d).add d

end

/-! ## Marker semantics -/

variable {ρ : Type}
local notation "V" => (ρ → K)
variable {c d : Cell ρ} {e i echo : Bool}
section

def pad (c : Cell ρ) (e : Bool) (v : V) : K4 → K :=
  (ray c e v).chart.pad

def tag (c : Cell ρ) (e : Bool) (v : V) : K4 → K :=
  Hammock.hammock.push (c.half e v).win ((c.half e v).mark c.short)

def mist (c : Cell ρ) (e : Bool) (v : V) : K4 → K :=
  Hammock.hammock.push (c.half e v).win ((c.half e v).haze c.short)

namespace Entry
open Hammock hiding Theory

variable (hc : Entry c) {v : (ρ → K)} {x : K4} {a : Coord K}
include hc

theorem trim (e) (v) : Trim c.short (c.half e v) :=
  (hc.escort e).trim v

/-- Handle tiled and untiled uniformly. -/
theorem mast_mark (v x) :
    (c.mast v).mark x = 1 - (1 - tag c false v x) * (1 - tag c true v x) := by
  unfold Costume.mast Half.mast
  split
  · rfl
  next h =>
    have sz (e) : tag c e v x = 0 := by
      unfold tag
      rw [hc.untiled (Bool.eq_false_iff.mpr h)]
      simp only [Mechanism.push, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [sz, sz, sub_zero, one_mul, sub_self]
    rfl

variable [Finite ρ] [Hammock.Theory]

theorem windows (e) : WindowWorks hammock.toMechanism renderer c.h
    (fun v => (c.half e v).win) :=
  valid.window (hc.escort e).window

theorem lightLaw (e v) :
    PushLaw hammock.toMechanism (c.half e v).win (c.half e v).light :=
  ((hc.windows e).snap v).push (hc.trim e v).light

theorem pad_bound (e v x) : pad c e v x ∈ Set.Icc 0 1 :=
  (hc.lightLaw e v).bound x

theorem markLaw (e v) :
    PushLaw hammock.toMechanism (c.half e v).win ((c.half e v).mark c.short) :=
  ((hc.windows e).snap v).push (hc.trim e v).mark

theorem tag_bound (e v x) : tag c e v x ∈ Set.Icc 0 1 :=
  (hc.markLaw e v).bound x

theorem hazeLaw (e v) :
    PushLaw hammock.toMechanism (c.half e v).win ((c.half e v).haze c.short) :=
  ((hc.windows e).snap v).push (hc.trim e v).haze

theorem mist_bound (e v x) : mist c e v x ∈ Set.Icc 0 1 :=
  (hc.hazeLaw e v).bound x

theorem pad_witness (h : Bright (pad c e v x)) :
    ∃ a, (c.half e v).win.pos a = x ∧ Bright ((c.half e v).light a) := by
  obtain ⟨a, p, _, l⟩ := (hc.lightLaw e v).witness (bright_pos h)
  exact ⟨a, p, l ▸ h⟩

theorem mist_of_haze (pos : (c.half e v).win.pos a = x)
    (h : Bright ((c.half e v).haze c.short a)) :
    mist c e v x = (c.half e v).haze c.short a := by
  rw [← pos]
  exact (hc.hazeLaw e v).lit (bright_pos h)

theorem mist_of_light (pos : (c.half e v).win.pos a = x)
    (h : Bright ((c.half e v).light a)) : mist c e v x = 1 := by
  have k := (hc.trim e v).of_light (bright_pos h)
  exact (hc.mist_of_haze pos (k.symm ▸ bright_one)).trans k

/-- All paint pulls through the haze, not just through positive paint. -/
theorem pull (pos : (c.half e v).win.pos a = x)
    (h : Bright ((c.half e v).haze c.short a)) :
    pad c e v x = (c.half e v).light a ∧ tag c e v x = (c.half e v).mark c.short a := by
  obtain ⟨b, rfl, t, q⟩ := (hc.hazeLaw e v).witness (show 0 < mist c e v x by
    rw [hc.mist_of_haze pos h]
    exact bright_pos h)
  have hb : Bright ((c.half e v).haze c.short b) := by
    rw [← q]
    change Bright (mist c e v _)
    exact (hc.mist_of_haze pos h).symm ▸ h
  obtain ⟨u, v'⟩ := (hc.trim e v).glue pos.symm hb h
  exact ⟨((hc.lightLaw e v).tagged t).trans u, ((hc.markLaw e v).tagged t).trans v'⟩

theorem mist_of_pad (h : 0 < pad c e v x) : Bright (mist c e v x) := by
  obtain ⟨a, p, _, q⟩ := (hc.lightLaw e v).witness h
  have z := (hc.trim e v).of_light (lt_of_lt_of_eq h q)
  have b : Bright ((c.half e v).haze c.short a) := z.symm ▸ bright_one
  exact (hc.mist_of_haze p b).symm ▸ b

theorem mist_of_tag (h : 0 < tag c e v x) : Bright (mist c e v x) := by
  obtain ⟨a, p, _, q⟩ := (hc.markLaw e v).witness h
  have z := (hc.trim e v).of_mark (lt_of_lt_of_eq h q)
  have b : Bright ((c.half e v).haze c.short a) := z.symm ▸ bright_one
  exact (hc.mist_of_haze p b).symm ▸ b

theorem tag_le (e v x) : tag c e v x ≤ (c.mast v).mark x := by
  rw [hc.mast_mark]
  cases e
  · karith [(hc.tag_bound false v x).2 * (hc.tag_bound true v x).1]
  · karith [(hc.tag_bound false v x).1 * (hc.tag_bound true v x).2]

theorem tag_bright (h : Bright ((c.mast v).mark x)) : ∃ e, Bright (tag c e v x) := by
  rw [hc.mast_mark] at h
  exact (bright_split (hc.tag_bound _ _ _).1 (hc.tag_bound _ _ _).1 h).elim
    (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩

theorem mast_witness (h : Bright ((c.mast v).mark x)) :
    ∃ e a, (c.half e v).win.pos a = x ∧ Bright ((c.half e v).mark c.short a) := by
  obtain ⟨e, k⟩ := hc.tag_bright h
  obtain ⟨a, p, _, q⟩ := (hc.markLaw e v).witness (bright_pos k)
  exact ⟨e, a, p, q ▸ k⟩

theorem afloat :
    (c.mast v).Afloat x ↔ HighMark c.short (fun e => c.half e v) x := by
  constructor
  · intro (h : NearOne _)
    rw [hc.mast_mark] at h
    obtain ⟨e, k⟩ : ∃ e, NearOne (tag c e v x) :=
      h.split.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨a, p, _, q⟩ := (hc.markLaw e v).witness (bright_pos k.bright)
    exact ⟨e, a, p, q ▸ k⟩
  · rintro ⟨e, a, rfl, k⟩
    exact k.mono
      (((hc.markLaw e v).lit (bright_pos k.bright)).ge.trans (hc.tag_le _ _ _))

end Entry

/-! ## Marker poses -/

abbrev On (c : Cell ρ) (e : Bool) (v : K → V) (x : K → K4)
    (σ : Stamps) :=
  Place c.gear c.short (fun t => c.half e (v t)) x (σ e)

def Stays (c : Cell ρ) (e : Bool) (echo : Bool) (v : K → V) (a : Label) : Prop :=
  echo = true → ∀ z, Fixed (fun t => (c.half e (v t)).wing.hit z (a t))

/-- Lifting through bright mist on one pose path. -/
structure Vent (c : Cell ρ) (e : Bool) (echo : Bool) (v : K → V) (x : K → K4) (σ : Stamps) : Prop where
  entry : Entry c
  lift : ∀ t ∈ delta, Bright (mist c e (v t) (x t)) →
    ∃ a, On c e v x σ a ∧ Stays c e echo v a

/-- A pose test with criteria on inputs. -/
structure Pose (c : Cell ρ) (w : ℝ) (echo : Bool) (v : K → V) (x : K → K4)
    (σ : Stamps) : Prop where
  entry : Entry c
  charged : Charged w echo (c.pull v) x σ

variable [Finite ρ] [Hammock.Theory]
variable {v : K → (ρ → K)} {x : K → K4} {σ : Stamps} {a : Label} {w : ℝ}

namespace Pose
variable (P : Pose c w echo v x σ)
include P

theorem vent_of_near (e) {y} (hy : Arc y)
    (ny : ∀ t ∈ delta, High (1000*c.gear.b) (y t - x t))
    (fy : echo = true → Fixed y) : Vent c e echo v y σ := by
  refine ⟨P.entry, fun t ht h => ?_⟩
  obtain ⟨a, p, _, q⟩ := (P.entry.hazeLaw e (v t)).witness (bright_pos h)
  exact (P.charged.lease e hy ny fy t ht a (q ▸ h) p).imp fun _ => And.right

theorem vent (e) : Vent c e echo v x σ :=
  P.vent_of_near e P.charged.arc
    (fun _ _ => by rw [sub_self]; exact .zero) P.charged.fixed

end Pose

variable [ArcTheory]

namespace Vent
variable (L : Vent c e echo v x σ)
include L

theorem mist_gate : Tabs.arc.Gate (fun t => mist c e (v t) (x t)) := by
  apply or_iff_not_imp_left.mpr
  intro h
  push Not at h
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨a, p, _⟩ := L.lift t ht h
  refine arc_bound (p.hazy.haze.congr ?_) (fun _ _ => L.entry.mist_bound ..)
  exact fun u hu => (L.entry.mist_of_haze (p.pos u hu) (p.hazy.fires u hu)).symm

theorem pad_quiet : Tabs.arc.Quiet 0 (fun t => pad c e (v t) (x t)) := by
  apply arc_bound _ (fun _ _ => L.entry.pad_bound ..)
  by_cases h : ∃ t ∈ delta, 0 < pad c e (v t) (x t)
  · obtain ⟨t, ht, h⟩ := h
    obtain ⟨a, p, _⟩ := L.lift t ht (L.entry.mist_of_pad h)
    exact p.hazy.light.congr fun u hu =>
      (L.entry.pull (p.pos u hu) (p.hazy.fires u hu)).1.symm
  · push Not at h
    exact (Arc.const 0).congr fun u hu => (L.entry.pad_bound ..).1.antisymm (h u hu)

theorem pad_place (h : Bright (pad c e (v 0) (x 0))) :
    ∃ a, On c e v x σ a ∧ Lit (fun t => c.half e (v t)) a ∧ Stays c e echo v a := by
  obtain ⟨a, p, k⟩ := L.lift 0 zero_mem_delta (L.entry.mist_of_pad (bright_pos h))
  exact ⟨a, p, fun t ht => (L.entry.pull (p.pos t ht) (p.hazy.fires t ht)).1 ▸
    (quiet_bright ht L.pad_quiet).mpr h, k⟩

theorem tag_quiet : Tabs.arc.Quiet 0 (fun t => tag c e (v t) (x t)) := by
  apply arc_bound _ (fun _ _ => L.entry.tag_bound ..)
  by_cases h : ∃ t ∈ delta, 0 < tag c e (v t) (x t)
  · obtain ⟨t, ht, h⟩ := h
    obtain ⟨a, p, _⟩ := L.lift t ht (L.entry.mist_of_tag h)
    exact p.hazy.mark.congr fun u hu =>
      (L.entry.pull (p.pos u hu) (p.hazy.fires u hu)).2.symm
  · push Not at h
    exact (Arc.const 0).congr fun u hu => (L.entry.tag_bound ..).1.antisymm (h u hu)

theorem tag_place (h : Bright (tag c e (v 0) (x 0))) :
    ∃ a, On c e v x σ a ∧ Marked c.short (fun t => c.half e (v t)) a ∧ Stays c e echo v a := by
  obtain ⟨a, p, k⟩ := L.lift 0 zero_mem_delta (L.entry.mist_of_tag (bright_pos h))
  exact ⟨a, p, fun t ht => (L.entry.pull (p.pos t ht) (p.hazy.fires t ht)).2 ▸
    (quiet_bright ht L.tag_quiet).mpr h, k⟩

end Vent

namespace Pose
variable (P : Pose c w echo v x σ)
include P

theorem mark_quiet : Tabs.arc.Quiet 0 (fun t => (c.mast (v t)).mark (x t)) := by
  apply arc_bound _ (fun _ _ => (P.entry.mast.legal _).mark _)
  have z e := (Arc.const 1).sub (P.vent e).tag_quiet.1
  exact ((Arc.const 1).sub ((z false).mul (z true))).congr fun _ _ =>
    (P.entry.mast_mark ..).symm

theorem mark_place (h : Bright ((c.mast (v 0)).mark (x 0))) :
    ∃ e a, On c e v x σ a ∧ Marked c.short (fun t => c.half e (v t)) a := by
  obtain ⟨e, k⟩ := P.entry.tag_bright h
  obtain ⟨a, p, l, _⟩ := (P.vent e).tag_place k
  exact ⟨e, a, p, l⟩

end Pose

end

/-!
# Passing solo pose criteria

The broad wing portion comes from the lens probe rules, using
the lifted marker path. For the mast mark we have also lifted a
bright marker through some wing: read the sail frequency there
and price its symbol through shot geometry.
-/

section
open Lens hiding Theory

/-! ## Shots -/

namespace Entry
variable (hc : Entry c)
include hc

theorem shots (e) : Shot.Quality c.h c.gear (c.shot e) :=
  (hc.escort e).shot

theorem meets (e v) : Shot.Meets c.h c.gear (c.shot e v) :=
  (hc.shots e).meets v

theorem valid : c.gear.Valid := (hc.shots false).valid

theorem nonneg : 0 ≤ c.h := (hc.shots false).nonneg

theorem room : 10^50*c.h ≤ c.gear.b := (hc.shots false).room

theorem wave_price (e v) :
    ExactPrice (-c.gear.pitch) (sign e / (c.shot e v).tau) := by
  have h : ExactPrice 0 (sign e : K) := by
    cases e
    · exact .one
    · exact ExactPrice.one.neg
  simpa only [zero_sub] using h.div (hc.meets e v).tau

theorem wave_certain (e w) (v : K → V) :
    Certain w (fun t => sign e / (c.shot e (v t)).tau) :=
  (Certain.const w (hc.wave_price e (v 0)).ne_zero).congr fun _ _ =>
    congrArg (_ / ·) ((hc.shots e).tau _ _)

end Entry

theorem full {x : K} (h : 9/10 ≤ x) : Bright x :=
  ⟨9/10, by positivity, by simpa only [map_div₀, map_ofNat]⟩

/-! ## Matrix arc helper -/

theorem solid_inv [ArcTheory] {g} (h : Tabs.Solid Tabs.arc g) :
    Arc (fun t => (g t)⁻¹) := by
  obtain ⟨p, hp, dh⟩ := Tabs.arc_firm.mp h.det
  rw [add_zero] at dh
  exact Arc.matrix_invZ (show Arc g from h.shape)
    (fun t ht => add_sub_cancel (g 0).det (g t).det ▸ hp.price.add (dh t ht).price) hp.low

theorem solo_tile [ArcTheory] {h : ℝ} {r : Gear} {f : Shot K} (hf : Shot.Solo h r f)
    (l : Launch K) : HolAt f.tile l := by
  have ha : HolAt (fun p : (Empty → K) × Launch K => f.tile p.2) (0, l) :=
    ⟨_, hf.tile.hol _⟩
  exact ha.comp ((HolAt.const (0 : Empty → K)).pair .id)

private theorem tile_theta [ArcTheory] {h : ℝ} {r : Gear} {f : Shot K}
    (hf : Shot.Solo h r f) (l d) :
    difZ f.tile l d = f.tau * difZ (lens.wing f).theta l d := by
  have eq : (lens.wing f).theta = fun l => f.tau⁻¹ • f.tile l := by
    funext l
    exact (div_eq_mul_inv ..).trans (mul_comm ..)
  rw [eq, (solo_tile hf _).difZ_const_smul, smul_eq_mul,
    mul_inv_cancel_left₀ (hf.meets 0).tau.ne_zero]

theorem gradient_arc [ArcTheory] [Lens.Theory] {h : ℝ} {r : Gear} {f : K → Shot K}
    {a : Label} (hf : ∀ t ∈ delta, Shot.Solo h r (f t)) (g : Shot.Along r f a) :
    Arc (fun t => (f t).gradient (a t)) := by
  have pr := (Lens.valid ..).probes hf g
  have solid : Tabs.Solid Tabs.arc (fun t => (f t).core (a t)) :=
    ⟨pr.core, g.core.firm⟩
  exact (solid_inv solid).transposeZ.mulVecZ fun j =>
    ((Arc.const (f 0).tau).mul (pr.theta (unit j).1)).congr fun t ht => by
      rw [tile_theta (hf t ht), g.tau ht]

/-! ## Through a place -/

variable [Finite ρ] [Lens.Theory]
variable {w : ℝ} {v : K → (ρ → K)} {x : K → K4} {σ : Stamps} {a : Label}

namespace Entry
variable (hc : Entry c)
include hc

theorem solo_path (e) (v : K → V) : ∀ t ∈ delta, Shot.Solo c.h c.gear (c.shot e (v t)) :=
  fun _ _ => (hc.shots e).solo _

theorem formulas (p : On c e v x σ a) {t} (ht : t ∈ delta) :
    Formulas c.gear (c.shot e (v t)) ((c.stave (v t)).wing e)
      (lens.mu (c.shot e (v t))) (a t) :=
  (Lens.valid ..).formulas ((hc.shots e).solo _) (p.hazy.ink ht)

theorem probes (p : On c e v x σ a) :
    Probes c.gear (fun t => c.shot e (v t)) (fun t => (c.stave (v t)).wing e) a :=
  (Lens.valid ..).probes (hc.solo_path _ _) p.hazy.toAlong

variable [ArcTheory]

theorem freq_arc (p : On c e v x σ a)
    (m : Marked c.short (fun t => c.half e (v t)) a) :
    Arc (fun t => (c.stave (v t)).sail.freq (x t)) := by
  have grad := gradient_arc (hc.solo_path _ _) p.hazy.toAlong
  exact ((Arc.const (sign e / (c.shot e (v 0)).tau)).smul grad).congr fun t ht => by
    rw [← p.pos t ht, hc.freq (m t ht), (hc.shots e).tau (v 0) (v t)]

omit hc [Lens.Theory] in
private theorem little {f : K → K} (hf : Arc f)
    (h : 0 < w → Moves w f) (cheap : ∀ t ∈ delta, Price 0 (f t)) :
    Tabs.arc.Little w f :=
  Tabs.arc_little.mpr ((lt_or_ge 0 w).elim h fun k _ ht =>
    (hf.high_sub cheap ht zero_mem_delta).mono k)

theorem snap (p : On c e v x σ a) (l : Lit (fun t => c.half e (v t)) a)
    (cut : Cut w c.short (fun t => c.half e (v t)) a) :
    Tabs.Snap Tabs.arc c.gear w (fun t => (c.stave (v t)).wing e) a := by
  have center (t) (ht : t ∈ delta) : Shot.Center c.h c.gear (c.shot e (v t)) (a t) :=
    (hc.meets e _).center (full (p.hazy.ink ht))
  have l0 := l 0 zero_mem_delta
  have pr := hc.probes p
  exact Shot.Along.snap (hc.solo_path _ _) p.hazy.toAlong {
    light := fun ht => l _ ht
    tilt := little (pr.slope.congr (fun _ ht => (hc.formulas p ht).slope))
      (fun k => cut.tilt k l)
      (fun t ht => Price.one.of_abs_le (by rw [abs_one, abs_le]; exact (center t ht).tilt (l t ht)))
    gain := little (pr.gain.congr (fun _ ht => (hc.formulas p ht).gain))
      (fun k => cut.gain k l) (fun t ht => (center t ht).gain)
    plus := Or.inr (arc_bound p.hazy.plus fun t _ => (hc.meets e (v t)).aperture.plus _)
    minus := Or.inr (arc_bound p.hazy.minus fun t _ => (hc.meets e (v t)).aperture.minus _)
    shine := p.hazy.shine
    canvas := p.hazy.canvas
    hinge := p.hazy.hinge
    mesh := p.hazy.mesh l0
    mesh_det := p.hazy.meshDet l0
    fine := p.hazy.fine l0 }

end Entry

/-! ## Pose -/

namespace Pose
variable [ArcTheory] (P : Pose c w echo v x σ)
include P

theorem symbol (p : On c e v x σ a)
    (m : Marked c.short (fun t => c.half e (v t)) a) :
    Tabs.arc.Firm 0 (fun t => (c.stave (v t)).sail.symbol (c.nom (v t)) (x t)) := by
  have f := P.entry.freq_arc p m
  have u := P.entry.wave_certain e 0 v
  have n := (P.charged.cut e p).norm m
  refine Certain.firm ((u.mul (u.mul n)).congr ?_)
    (f.dotZ ((solid_inv P.charged.nom).mulVecZ f))
  intro t ht
  dsimp only [Sail.symbol]
  rw [← p.pos t ht, P.entry.freq (m t ht), Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, ← P.entry.metric e (v t)]
  rfl

theorem seen [Hammock.Theory] :
    Tabs.Seen Tabs.arc c.gear w x (fun t => c.nom (v t)) (fun t => c.stave (v t))
      (fun t => c.mast (v t)) where
  nominal := P.charged.nom
  mark := P.mark_quiet
  freq h j := by
    obtain ⟨e, a, p, m⟩ := P.mark_place h
    exact P.entry.freq_arc p m j
  symbol h := by
    obtain ⟨e, a, p, m⟩ := P.mark_place h
    exact P.symbol p m
  pad e := Or.inr (P.vent e).pad_quiet
  see e h := by
    obtain ⟨a, p, l, _⟩ := (P.vent e).pad_place h
    exact ⟨a, fun t ht => ⟨l t ht, p.pos t ht⟩, P.entry.snap p l (P.charged.cut e p)⟩

end Pose

end

/-!
# Transfer factors for a carried phase

We implement the twist argument of `Criteria`. Slight variation in
the taper: in addition to the two smooth tapers, include also the
second marker itself (`mist`, the pushed haze signal); it's 1 in
actual hauls.
-/

section

structure Couple (c d : Cell ρ) (i : Bool) (B : Bond V) : Prop where
  fst : Entry c
  snd : Entry d
  paired : Paired c d i B

/-- Condition at all pose tests, isotropic ones included. -/
def Full (P : Tabs.Weather ρ) (c d : Cell ρ) (i : Bool) (B : Bond V) (w : ℝ) : Prop :=
  ∀ q ∈ P, ∃ v x, Double w (c.pull v) (d.pull v) i (B.pull v) x ∧
    q = Tabs.ray (fun t => (v t, x t))

def riding (B : Bond V) : V → K4 → K :=
  fun _ _ => if B.weak then 1 else 0

namespace Couple
open Hammock hiding Theory

def back (d : Cell ρ) (i : Bool) (j : Branch) (v : V) (x : K4) :=
  hammock.back (d.half i v).win j x

def weight (d : Cell ρ) (i : Bool) (j : Branch) (v : V) (x : K4) :=
  hammock.share (d.half i v).win j x *
    (d.half i v).haze d.short (back d i j v x)

def peel (d : Cell ρ) (i : Bool) (B : Bond V) (k : K) (v : V) (x : K4) : KC :=
  ∑ j, (weight d i j v x : KC) * KC.wave (-k * B.roll v (back d i j v x).1)

def factor (c d : Cell ρ) (i : Bool) (B : Bond V) (k : K) (z : Tabs.State ρ) : KC :=
  taper ((c.mast z.1).mark z.2) * taper (mist d i z.1 z.2) *
    ((c.mast z.1).tile k z.2 * peel d i B k z.1 z.2)

variable {B : Bond (ρ → K)} (C : Couple c d i B) (hw : B.weak = true) {k : K}
variable [Finite ρ] [Hammock.Theory]
include C hw

theorem factor_lifts (hk : c.gear.Freq k) : Lifts (factor c d i B k) := by
  have b (j) : Lifts (Function.uncurry (back d i j)) :=
    ((C.snd.windows i).back j).lifts
  have fst : Lifts (fun z : Tabs.State ρ => z.1) := LiftsOn.id.fst
  have w (j) : Lifts (Function.uncurry (weight d i j)) :=
    ((C.snd.windows i).share j).lifts.mul
      ((fst.pair (b j)).post (C.snd.escort i).haze.lifts)
  have m : Lifts (Function.uncurry (mist d i)) :=
    LiftsOn.sum (s := Finset.univ) (fun j _ => w j)
  have p : Lifts (Function.uncurry (peel d i B k)) :=
    LiftsOn.sum (s := Finset.univ) fun j _ =>
      (w j).ofK.mul (((LiftsOn.const (-k)).mul
        ((fst.pair (b j).fst).post (C.paired.roll hw).lifts)).wave)
  exact ((taper_lifts C.fst.mast.mark.lifts).mul (taper_lifts m)).mul
    ((C.fst.mast.tile hk).lifts.mul p)

theorem peel_formula (hk : IntK k) {v x a b}
    (ha : Bright ((c.half e v).mark c.short a))
    (hb : Bright ((d.half i v).haze d.short b))
    (pa : (c.half e v).win.pos a = x) (pb : (d.half i v).win.pos b = x) :
    peel d i B k v x = mist d i v x * KC.wave (-k * B.roll v b.1) := by
  have q : Bright (mist d i v x) := (C.snd.mist_of_haze pb hb).symm ▸ hb
  unfold peel
  rw [show mist d i v x = ∑ j, weight d i j v x from rfl, KC.ofK_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have n := (C.snd.windows i).snap v
  rcases (n.share j x).1.eq_or_lt with z | h
  · rw [weight, ← z, zero_mul, KC.ofK_zero, zero_mul, zero_mul]
  have pos : (d.half i v).win.pos (back d i j v x) = x := n.pos_back h
  have m := (C.snd.hazeLaw i v).tagged (n.tagged h)
  have bright : Bright ((d.half i v).haze d.short (back d i j v x)) := by
    change mist d i v ((d.half i v).win.pos (back d i j v x)) = _ at m
    rw [pos] at m
    exact m ▸ q
  congr 1
  rw [KC.wave_eq_wave_iff, ← mul_sub]
  exact hk.neg.mul ((C.paired.rolled hw e v).agree ha bright (pa.trans pos.symm)
    hb (pb.trans pos.symm))

theorem at_mist (hk : c.gear.Freq k) {v x a b}
    (ha : Bright ((c.half e v).mark c.short a))
    (hb : Bright ((d.half i v).haze d.short b))
    (pa : (c.half e v).win.pos a = x) (pb : (d.half i v).win.pos b = x) :
    factor c d i B k (v, x) = taper ((c.mast v).mark x) * taper (mist d i v x) *
      ((mist d i v x : KC) * KC.wave (k * slip e (c.half e v) (B.roll v) a b)) := by
  have t := C.fst.tile ha hk
  rw [pa] at t
  unfold factor
  rw [t, C.peel_formula hw hk.1 ha hb pa pb, mul_left_comm (KC.wave _) (KC.ofK _),
    ← KC.wave_add, slip, mul_sub, neg_mul, ← sub_eq_add_neg]
  rfl

theorem factor_cue [ArcTheory] [ElemTheory] [IntegrationTheory]
    {w : ℝ} {P} (F : Full P c d i B w) (hk : c.gear.Freq k) :
    Tabs.Cue P (factor c d i B k) := by
  refine ⟨C.factor_lifts hw hk, fun q h => ?_⟩
  obtain ⟨v, x, ⟨echo, σ, τ, ha, hb, sync⟩, rfl⟩ := F q h
  change Arc (fun t => factor c d i B k (v t, x t))
  have U : Pose _ _ _ _ _ _ := ⟨C.fst, ha⟩
  have L := (Pose.mk C.snd hb).vent i
  by_cases nz : Bright ((c.mast (v 0)).mark (x 0)) ∧ Bright (mist d i (v 0) (x 0))
  · obtain ⟨e, a, p, am⟩ := U.mark_place nz.1
    obtain ⟨b, r, _⟩ := L.lift 0 zero_mem_delta nz.2
    have phase := (sync e p r).phase hw am
    have wave := arc_wave phase (C.fst.stave.legal 0).valid.cap_nonneg (fun t ht =>
      (C.paired.rolled hw e (v t)).phase (am t ht) (r.hazy.fires t ht)
        ((p.pos t ht).trans (r.pos t ht).symm)) hk.2
    have m := L.mist_gate.resolve_left (fun z => z 0 zero_mem_delta nz.2)
    exact (((taper_quiet U.mark_quiet).mul (taper_quiet m)).mul
      ((Tabs.arc_quiet.mp m).1.ofK.mul wave)).congr fun t ht =>
        (C.at_mist hw hk (am t ht) (r.hazy.fires t ht) (p.pos t ht) (r.pos t ht)).symm
  · refine (Arc.const 0).congr fun t ht => ?_
    unfold factor
    rcases not_and_or.mp nz with n|n
    · rw [taper_dark (mt (quiet_bright ht U.mark_quiet).mp n), zero_mul, zero_mul]
    · have z : ¬ Bright (mist d i (v t) (x t)) := L.mist_gate.elim
        (fun f => f t ht) fun m => mt (quiet_bright ht m).mp n
      rw [taper_dark z, mul_zero, zero_mul]

theorem at_rider (hk : IntK k) {v x b}
    (af : (c.mast v).Afloat x) (hb : Bright ((d.half i v).light b))
    (pb : (d.half i v).win.pos b = x) :
    factor c d i B k (v, x) = (c.mast v).tile k x * KC.wave (-k * B.roll v b.1) := by
  obtain ⟨e, a, pa, ha⟩ := C.fst.mast_witness (NearOne.bright af)
  have h : Bright ((d.half i v).haze d.short b) :=
    ((C.snd.trim i v).of_light (bright_pos hb)).symm ▸ bright_one
  unfold factor
  rw [NearOne.taper_eq af, C.peel_formula hw hk ha h pa pb, C.snd.mist_of_light pb hb,
    taper_one, KC.ofK_one, one_mul, one_mul, one_mul]

omit hw in
theorem holds {v x y}
    (h : (c.mast v).Haul (ray d i v).chart (riding B v) x y) :
    (c.mast v).Afloat x ∧ riding B v x = 1 := by
  obtain ⟨af, r, b, b', e, m, n, rfl, rfl⟩ := h
  have w : B.weak = true := by
    by_contra nw
    rw [riding, ite_eq_right nw] at r
    exact zero_ne_one r
  exact ⟨C.fst.afloat.mpr (C.paired.holds w v e.symm n m (C.fst.afloat.mp af)), r⟩

omit hw in
theorem twist [ArcTheory] [ElemTheory] [IntegrationTheory]
    {w : ℝ} {P} (hP : Tabs.Weather.Valid P) (j : Full P c d i B w)
    (hk : c.gear.Freq k) :
    ∃ F G, Tabs.Cue P F ∧ Tabs.Cue P G ∧
      ∀ ⦃v x y⦄, (c.mast v).Haul (ray d i v).chart (riding B v) x y →
        (c.mast v).tile k y = F (v, y) * G (v, x) * (c.mast v).tile k x := by
  by_cases hw : B.weak = true
  · have nk : c.gear.Freq (-k) := ⟨hk.1.neg, hk.2.neg⟩
    refine ⟨_, _, C.factor_cue hw j hk, C.factor_cue hw j nk, fun v x y h => ?_⟩
    have ax := (C.holds h).1
    obtain ⟨ay, _, b, b', eq, m, n, p, q⟩ := h
    have inv : (c.mast v).tile (-k) x * (c.mast v).tile k x = 1 := by
      obtain ⟨e, a, rfl, k⟩ := C.fst.mast_witness (NearOne.bright ax)
      rw [C.fst.tile k nk, C.fst.tile k hk, ← KC.wave_add, neg_mul, neg_add_cancel, KC.wave_zero]
    rw [C.at_rider hw hk.1 ay n q, C.at_rider hw nk.1 ax m p, eq, neg_neg,
      mul_assoc, mul_assoc, mul_right_comm ((c.mast v).tile (-k) x),
      inv, one_mul, ← KC.wave_add, neg_mul, neg_add_cancel, KC.wave_zero, mul_one]
  · refine ⟨_, _, hP.const 0, hP.const 0, fun v x y h => ?_⟩
    have z := h.2.1
    rw [riding, ite_eq_right hw] at z
    exact (zero_ne_one z).elim

end Couple

end

/-! ## Speed quantities for the clearance test -/

section
open Lens hiding Theory

abbrev vel (d : Cell ρ) (i : Bool) (v : V) :=
  (ray d i v).velocity

abbrev wing (c : Cell ρ) (e : Bool) (v : V) :=
  (c.stave v).wing e

abbrev speed (c d : Cell ρ) (e i : Bool) :=
  Tabs.measured (ray d i) c.nom (wing c e)

abbrev Encounter (c d : Cell ρ) (e i : Bool) :=
  Tabs.Encounter (ray d i) (wing c e)

/-- Speed multiplier in affine coordinates relative to normalized direction. -/
def tempo (d : Cell ρ) (i : Bool) (v : V) (b : Coord K) : K :=
  ((d.shot i v).rate b)⁻¹ * (d.shot i v).time b

variable {v : (ρ → K)} {a : Coord K}

namespace Entry
variable (hc : Entry c)
include hc

theorem width : 0 ≤ c.gear.b := hc.valid.cap_nonneg.trans hc.valid.cap_le

theorem fee : c.h ≤ c.gear.b / 10 := by
  rarith [hc.nonneg, hc.room]

theorem portal : (0:K) ∈ c.gear.portal := by
  unfold Gear.portal
  split
  · exact ⟨neg_nonpos.mpr hc.valid.port_pos.le, hc.valid.port_pos.le⟩
  · trivial

theorem time (l : Bright ((c.half e v).light a)) : Low c.h ((c.shot e v).time a) :=
  ((hc.escort e).weights v).time l

theorem head (l : Bright ((c.half e v).light a)) :
    (c.shot e v).head 0 a = (c.shot e v).time a • (c.shot e v).dir a :=
  (smul_inv_smul₀ (hc.time l).ne_zero _).symm

theorem ink (l : Bright ((c.half e v).light a)) :
    9/10 ≤ (c.shot e v).ink a := by
  rw [(hc.meets e v).aperture.extend (bright_pos l)]
  karith

variable [Finite ρ] [Lens.Theory]

theorem lens_zero (e v) : lens.mu (c.shot e v) 0 = 0 := by
  have k : |(0:K)| ≤ (c.shot e v).port := by rw [abs_zero]; exact (hc.meets e v).port_pos.le
  rw [Mechanism.mu, ((Lens.valid ..).fold ((hc.shots e).solo _)).port k, mul_zero]

theorem jac_zero (l : Bright ((c.half e v).light a)) :
    (fun j => (wing c e v).jac 0 a j 3) = (c.shot e v).head 0 a := by
  have f := (Lens.valid ..).formulas ((hc.shots e).solo _) (hc.ink l)
  change (fun j => (lens.wing (c.shot e v)).jac 0 a j 3) = _
  funext j
  rw [f.jac hc.portal, hc.lens_zero, Shot.jac_last]

theorem hit_zero (l : Bright ((c.half e v).light a)) :
    (wing c e v).hit 0 a = (c.half e v).win.pos a := by
  have f := (Lens.valid ..).formulas ((hc.shots e).solo _) (hc.ink l)
  change (lens.wing (c.shot e v)).hit 0 a = _
  rw [f.hit, hc.lens_zero]
  exact ((hc.meets e v).center (full (hc.ink l))).zero

end Entry

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Spark
