module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Site
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Carrier installation

Angular helpers, E aperture beacons, and deploying internal
carriers near a reserve hole.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
attribute [local irreducible] SmoothBranching.ADS.ZoomCalc.HasDifZ -- defeq cost

noncomputable section
open scoped KArith

/-!
# Around the angular circle

Convenience calculus for neighborhoods and pinning to a center.
-/

section
namespace Layout

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

variable {c : Chance} {x y z : K} {p q : ℝ}

/-- Clock proximity test on the circle. -/
def By (c : Chance) (p : ℝ) (x y : K) :=
  ∃ z, c.DeckY z ∧ Price p (x-y-z)

namespace By

theorem sub (h : Price p (x-y)) : By c p x y :=
  ⟨_,deck_zero,by rwa [sub_zero]⟩

theorem refl : By c p x x := sub (by rw [sub_self]; exact .zero)

theorem symm (h : By c p x y) : By c p y x :=
  let ⟨k,d,a⟩ := h
  ⟨_,deck_neg d,by convert a.neg using 1; abel⟩

theorem trans (h : By c p x y) (g : By c p y z) : By c p x z :=
  let ⟨k,d,a⟩ := h
  let ⟨l,e,b⟩ := g
  ⟨_,deck_add d e,by convert a.add b using 1; abel⟩

theorem mono (h : By c p x y) (e : q ≤ p) : By c q x y :=
  let ⟨k,d,a⟩ := h
  ⟨k,d,a.mono e⟩

theorem ap (h : By c p x y) (e : c.η ≤ p) {t} (a : c.d.Ap c.b t y) :
    c.d.Ap c.b t x := by
  obtain ⟨k,d,r⟩ := h
  rw [sub_sub] at r
  exact ap_step (ap_deck a d) (r.mono e)

end By

def dot (c : Chance) (r y x) := bump r (gap c (x-y))

theorem dot_bound (c p y x) : dot c p y x ∈ Icc 0 1 := ⟨bump_nonneg ..,bump_le ..⟩

theorem dot_price_zero (c p y x) : Price 0 (dot c p y x) := bump_price ..

theorem lifts_dot (c p) : Lifts (Function.uncurry (dot c p)) :=
  ((LiftsOn.id.snd.sub LiftsOn.id.fst).post lifts_gap).post (lifts_bump _)

omit [Request] [Design] [Forecast] in
theorem bump_abs (p x) : bump p |x| = bump p x := by
  rcases le_total 0 x with s | s
  · rw [abs_of_nonneg s]
  · rw [abs_of_nonpos s,bump,bump,neg_mul,sub_neg_eq_add,mul_comm, ← sub_eq_add_neg]

end Layout
end
section
namespace Chance.Valid

open Layout ZoomCalc Set
variable [Zoom] [Request] [Design] [Forecast]
variable {c : Chance} (v : c.Valid)
include v
variable {p q : ℝ} {x y z : K}

theorem saw_eq (d : c.DeckY y) (p : High c.annFee (x-y)) : saw c x = x-y := by
  rw [← v.saw_short p, ← v.saw_deck (x-y) d,sub_add_cancel]

theorem gap_eq (d : c.DeckY y) (p : High c.annFee (x-y)) : gap c x = |x-y| := by
  rw [← v.gap_short p, ← v.gap_deck (x-y) d,sub_add_cancel]

theorem by_short (e : c.annFee < p) (h : By c p x y) (m : High c.annFee (x-y)) :
    Price p (x-y) := by
  obtain ⟨k,d,r⟩ := h
  have a := v.saw_eq d (r.high e)
  rw [v.saw_short m] at a
  rwa [← a] at r

theorem dot_deck (p y x) (d : c.DeckY z) : dot c p y (x+z) = dot c p y x := by
  rw [dot,add_sub_right_comm,v.gap_deck _ d]
  rfl

theorem dot_limit {r} (a : 0 < r) (h : dot c r y x ≠ 0) :
    ∃ k, c.DeckY k ∧ |x-y-k| < 2*r := by
  obtain ⟨k,d,e⟩ := v.nearest_deck (x-y)
  have s := bump_support a h
  rw [e,abs_abs] at s
  exact ⟨k,d,s⟩

theorem dot_short {r} (a : 0 < r) (b : Price p r) (h : dot c r y x ≠ 0) : By c p x y := by
  obtain ⟨k,d,s⟩ := v.dot_limit a h
  exact ⟨k,d,(show Price p (2*r) by zprice [b]).of_abs_le (s.le.trans (le_abs_self _))⟩

theorem dot_support (h : dot c (mon p) y x ≠ 0) : By c p x y :=
  v.dot_short (mon_pos _) (.mon _) h

theorem dot_plateau (lo : c.annFee < q) (hi : p < q) (h : By c q x y) : dot c (mon p) y x = 1 := by
  obtain ⟨k,d,r⟩ := h
  rw [dot,v.gap_eq d (r.high lo),bump_abs]
  exact pin_plateau (r.high hi)

theorem dot_regular [ElemTheory] {R} (pos : 0 < R) (b : ExactPrice p R)
    (lo : c.annFee < p) (hi : p ≤ q) (y x) :
    Hol (dot c R y) (disc q x) := by
  by_cases h : By c p x y
  · obtain ⟨k,d,r⟩ := h
    refine ((bump_hol (b.low.mono hi) (x-y-k)).comp
      ((Hol.id.sub (.const y)).sub (.const k)) ?_).congr ?_
    · intro a e
      rw [mem_disc,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]; exact e
    · intro a e
      have s : Price p (a-y-k) := by
        rw [sub_sub] at *
        exact ((mem_disc.mp e).price.mono hi).sub_trans r
      rw [dot,v.gap_eq d (s.high lo),bump_abs]
  · refine (Hol.const 0).congr ?_
    intro a e
    symm
    exact not_ne_iff.mp (fun n => h ((By.sub ((mem_disc.mp e).price.mono hi)).symm.trans
      (v.dot_short pos b.price n)))

theorem dot_hol [ElemTheory] (lo : c.annFee < p) (hi : p ≤ q) (y x) :
    Hol (dot c (mon p) y) (disc q x) :=
  v.dot_regular (mon_pos _) (.mon _) lo hi _ _

theorem deck_mul {a} (i : IntK a) : c.DeckY (a*loop c) :=
  v.loop_deck.mpr (by rwa [mul_inv_cancel_right₀ v.loop_pos.ne'])

theorem loop_repr (x) : ∃ y ∈ Ico 0 (loop c), c.DeckY (x-y) := by
  obtain ⟨z,i,a,b⟩ := IntK.exists_floor (x / loop c)
  rw [le_div_iff₀ v.loop_pos] at a
  rw [div_lt_iff₀ v.loop_pos,add_mul,one_mul] at b
  refine ⟨_,⟨sub_nonneg.mpr a,sub_lt_iff_lt_add'.mpr b⟩, ?_⟩
  rw [sub_sub_cancel]; exact v.deck_mul i

theorem deck_small (d : c.DeckY x) (a : |x| < loop c) : x = 0 := by
  have i := v.loop_deck.mp d
  have p : |x*(loop c)⁻¹| < 1 := by
    rw [← div_eq_mul_inv,abs_div,abs_of_pos v.loop_pos,div_lt_one v.loop_pos]
    exact a
  rw [abs_lt] at p
  rcases lt_trichotomy (x*(loop c)⁻¹) 0 with s | s | s
  · karith [p,i.add_one_le .zero s]
  · exact (mul_eq_zero.mp s).resolve_right (inv_pos.mpr v.loop_pos).ne'
  · karith [p,IntK.zero.add_one_le i s]

end Chance.Valid
end

/-!
# Internal carrier beacon

E, i.e., the opposite meridian and a different range of
frequencies. Here only a germ supported at an internal aperture
is needed. The same generating function suffices.
-/

section
namespace Layout

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

abbrev halo (c : Chance) := c.ω * 1e-15
abbrev port (c : Chance) := c.ω * 2e-15
abbrev hill (c : Chance) := c.ω * 3e-15
abbrev pad (c : Chance) := c.ω * 1e-16

/-- Beacon setting. -/
structure Beacon where
  peak : K
  sign : K
  freq : K
  tone : K

namespace Beacon
variable (c : Chance) (b : Beacon)

open Bench

def tempo := b.tone * c.b.pocketUnit * c.b.red
def pitch := (b.freq * c.b.pocketUnit / 3) / b.tempo c
def point := ![0,0,0,b.peak]
def root := (c.b.gPocket b.point 1 1).sqrt
def angle := b.pitch c / b.root c
abbrev d := focus c b.point false (b.angle c)
def q := b.sign * mon c.db / ((b.d c).h * (b.d c).A)
def fold (z : Plane) := saw c (z.2-b.peak)
def arg (z : Plane) := ((b.q c,clamp (pad c) z.1),clamp (pad c) (b.fold c z))

def front : Front where
  freq := b.freq
  tone := b.tone
  space z := b.tempo c * (b.d c).G (b.arg c z)
  gate z := dot c (mon (port c)) b.peak z.2
  flag := dot c (mon (halo c)) b.peak

def pip := dot c (mon (hill c)) b.peak

structure Ok : Prop where
  valid : c.Valid
  ap : c.d.Ap c.b 520 b.peak
  sign : b.sign = 1 ∨ b.sign = -1
  freq_pos : 0 < b.freq
  freq_int : IntK (b.freq / c.mz)
  tone_pos : 0 < b.tone
  tone_int : IntK (b.tone / c.y.time.inherited)
  pitch : ExactPrice (0.4*c.db) (b.pitch c)

theorem pip_bound (y) : b.pip c y ∈ Icc 0 1 := dot_bound ..

theorem sc : Scoped c b.point := High.zero

namespace Ok
variable {b c} (h : b.Ok c)
include h

local macro "lo" : tactic => `(tactic| eprice [c.y.pos])

theorem ann : c.annFee < halo c :=
  h.valid.annFee_hi.trans_lt (by lo)

theorem flag {y} (a : (b.front c).flag y ≠ 0) : By c (halo c) y b.peak :=
  h.valid.dot_support a

theorem outer {z} (a : (b.front c).Outer c z) : By c (port c) z.2 b.peak := by
  obtain ⟨w,_,e⟩ := a
  rename_i g
  exact (By.sub (g.2.mono (by lo))).symm.trans (h.valid.dot_support e)

theorem inner {y} (p : b.pip c y ≠ 0) (t) : (b.front c).Inner c (t,y) :=
  fun _ e => h.valid.dot_plateau (h.ann.trans (by lo)) (by lo)
    ((By.sub (e.2.mono (by lo))).trans (h.valid.dot_support p))

theorem plateau {y} (p : Price (1e-12*c.ω) (y-b.peak)) : b.pip c y = 1 :=
  h.valid.dot_plateau (h.ann.trans (by lo)) (by lo) (By.sub p)

theorem pip_hol [ElemTheory] (y) : Hol (b.pip c) (disc (1e-12*c.ω) y) :=
  h.valid.dot_hol (h.ann.trans (by lo)) (by lo) ..

theorem pip_deck {z} (d : c.DeckY z) (y) : b.pip c (y+z) = b.pip c y :=
  h.valid.dot_deck _ _ _ d

theorem space_deck {z} (d : c.DeckY z) (a) :
    (b.front c).space (a+(0,z)) = (b.front c).space a := by
  simp only [front,arg,fold,Prod.fst_add,Prod.snd_add,add_zero,
    add_sub_right_comm a.2,h.valid.saw_deck _ d]

theorem by_foot {z} (p : (b.front c).Footprint c z) : By c (halo c) z.2 b.peak :=
  let ⟨_,_,f,e⟩ := p
  (By.sub (e.mono (by lo))).trans (h.flag f)

theorem tempo : 0 < b.tempo c :=
  mul_pos (mul_pos h.tone_pos h.valid.regular.pocketUnit_pos) h.valid.regular.red_pos

theorem root : ExactPrice 0 (b.root c) := by
  have d := scoped_close h.valid (b.sc c)
  have e : |c.b.gPocket b.point 1 1 - 1| ≤ 2e-4 := d.bound 1 1
  have p : Price 0 (c.b.gPocket b.point 1 1) := Radar.metric_price d 1 1
  have a : |(1/2 : K)| ≤ c.b.gPocket b.point 1 1 := by
    rw [abs_of_pos (by norm_num)]; karith [abs_le.mp e]
  have l := (show Low 0 (1/2 : K) by zprice []).of_abs_le (a.trans (le_abs_self _))
  unfold Beacon.root
  simpa only [zero_div] using ExactPrice.sqrt ⟨p,l⟩ ((abs_nonneg _).trans a)

theorem exact_sign : ExactPrice 0 b.sign := by
  rcases h.sign with p|p <;> rw [p] <;> zprice []

theorem angle : |b.angle c| ≤ 1e-4 := by
  have p : High 0 (b.angle c) :=
    (h.pitch.price.div h.root.low).high (by lo)
  have e := p.abs_lt (show Low _ 1e-4 by ezprice [])
  rw [abs_of_pos (by norm_num : (0:K)<1e-4)] at e
  exact e.le

variable [MeridianTheory]

theorem d : (b.d c).Good := focus_good h.valid (b.sc c) false h.angle

theorem axial : (b.d c).aim 1 = b.pitch c := by
  refine (direction h.valid (b.sc c) false h.angle).axial.trans ?_
  exact div_mul_cancel₀ _ h.root.low.ne_zero

theorem speed : (b.d c).h ≤ -0.99 := by
  have m := direction h.valid (b.sc c) false h.angle
  have l := abs_le.mp (m.forward_bound 3)
  change _ ≤ _ - 1 ∧ _ at l
  change ((c.b.gPocket b.point)⁻¹ *ᵥ Geo.heading _ _ _) 3 ≤ _
  rw [m.dual,Pi.neg_apply]
  karith [l.1]

theorem q : Price c.db (b.q c) := by
  unfold Beacon.q
  zprice [h.exact_sign,h.d.h_exact,h.d.A_exact]

theorem args (z) : Price c.db (b.arg c z) :=
  (h.q.pair ((clamp_price (pad c) _).mono (by lo))).pair
    ((clamp_price (pad c) _).mono (by lo))

theorem ok (z) : High (cost c) (b.arg c z) := (h.args z).high (by lo)

variable [ArcTheory] [Short]

theorem run (z) : (b.d c).n (b.arg c z) 3 < -0.9 := by
  have p := (h.d.n_gap (h.ok z) (h.args z) 3)
  have r := (p.high (by lo)).abs_lt (show Low 0 0.01 by ezprice [])
  rw [abs_of_pos (by norm_num : (0:K)<0.01)] at r
  change |_ - (b.d c).h| < _ at r
  karith [abs_lt.mp r,h.speed]

theorem radial (z) : High c.db ((b.d c).n (b.arg c z) 2-b.sign*mon c.db) := by
  have d := (h.d.n_radial (by lo) h.q
    ((clamp_price (pad c) z.1).mono (by lo))
    ((clamp_price (pad c) (b.fold c z)).mono (by lo))).high
    (show c.db < _ by karith [show 2*cost c < c.db by lo])
  rw [mul_sub, ← mul_assoc,Beacon.q,mul_div_cancel₀ _
    (mul_ne_zero h.d.h_exact.low.ne_zero h.d.A_exact.low.ne_zero)] at d
  refine d.sub_trans ?_
  rw [sub_sub_cancel_left]
  exact ((h.d.h_exact.price.mul
    (h.d.k_price.mul (clamp_price (pad c) _))).high (by lo)).neg

theorem radial_price (z) : ExactPrice c.db ((b.d c).n (b.arg c z) 2) := by
  zprice [h.radial z,h.exact_sign]

theorem radial_sign (z) : 0 < b.sign * ((b.d c).n (b.arg c z) 2) := by
  have p := abs_lt.mp ((h.radial z).abs_lt (ExactPrice.mon _).low)
  rw [abs_of_pos (mon_pos _)] at p
  rcases h.sign with e|e <;> rw [e] at p ⊢ <;> karith [p]

end Ok

structure Lit (k : K) (z : Plane) : Prop extends b.Ok c where
  deck : c.DeckY k
  x : Price (halo c) z.1
  y : Price (halo c) (z.2-b.peak-k)

def chart (k) (z : Plane) := ((b.q c,z.1),z.2-b.peak-k)

variable {b c} {z : Plane}

theorem Ok.lit (h : b.Ok c) (p : (b.front c).Footprint c z) :
    ∃ k, b.Lit c k z :=
  let ⟨_,d,e⟩ := h.by_foot p
  ⟨_,h,d,p.1.mono (by eprice [c.y.pos]),e⟩

namespace Lit
variable {k} (h : b.Lit c k z)
include h

theorem arg : b.arg c z = b.chart c k z := by
  have s : pad c < halo c := by eprice [c.y.pos]
  rw [Beacon.arg,fold,h.valid.saw_eq h.deck (h.y.high h.ann),
    clamp_high (h.x.high s),clamp_high (h.y.high s),chart]

theorem step {w} (e : w ∈ disc c.flagFee z) : b.Lit c k w := by
  have p := (mem_disc.mp e).price.mono (show halo c ≤ _ by eprice [c.y.pos])
  have x : Price (halo c) w.1 := by simpa using p.1.add h.x
  have y : Price (halo c) (w.2-b.peak-k) := by
    rw [sub_sub]
    exact p.2.sub_trans (by rw [← sub_sub]; exact h.y)
  exact ⟨h.toOk,h.deck,x,y⟩

theorem jet (v) : HasDifZ (b.arg c) z v ((0,v.1),v.2) :=
  (show HasDifZ (b.chart c k) z v _ from
    ((HasDifZ.const _).pair HasDifZ.id.fst).pair
      (((HasDifZ.id.snd.sub (.const _)).sub (.const _)).congr_value (by simp))).congr
    ((Filter.eventually_mem_set.mpr (disc_mem_nhdsZ c.flagFee)).mono fun _ e => (h.step e).arg.symm)

variable [ArcTheory] [MeridianTheory] [Short]

theorem hol : Hol (b.front c).space (disc c.flagFee z) :=
  have a : Hol (b.arg c) (disc c.flagFee z) :=
    (show Hol (b.chart c k) _ from ((Hol.const _).pair Hol.id.fst).pair
      ((Hol.id.snd.sub (.const _)).sub (.const _))).congr
        (fun _ e => (h.step e).arg.symm)
  (Hol.const _).mul (h.d.G_hol.comp a (fun _ _ => h.ok _))

theorem cost (v) : difZ (b.front c).space z v =
    b.tempo c * ((b.d c).P (b.arg c z) 2 * v.1 + (b.d c).P (b.arg c z) 3 * v.2) := by
  have p := ((h.jet v).comp (pool_at h.d.G_hol (h.ok z))).const_smul (b.tempo c)
  rw [h.d.dG (h.ok z)] at p
  dsimp only at p
  rw [zero_mul,zero_add] at p
  exact p.difZ

omit h
variable {u : KV 4} (p : b.Lit c k (tailXY u))
include p

theorem wave (v) : difZ ((b.front c).phase c 0) u v =
    b.tempo c * ((b.d c).P (b.arg c (tailXY u)) ⬝ᵥ v) := by
  have a : HolAt (b.front c).chirp.space (u 2,u 3) := ⟨_,p.hol⟩
  rw [← Front.chirp_phase,Chirp.difZ_phase a]
  have d := p.d.P_axis (p.ok (tailXY u))
  rw [p.axial] at d
  rw [dotProduct,Fin.sum_univ_four,p.d.P_time (p.ok _),d]
  change b.tempo c * _ + (b.freq*c.b.pocketUnit/3)*_ +
    difZ (b.front c).space (tailXY u) _ = _
  rw [p.cost,pitch]
  dsimp only
  field_simp [p.tempo.ne']; karith

theorem cone : (b.front c).cone c u = (b.d c).P (b.arg c (tailXY u)) := by
  ext i
  rw [Front.cone,p.wave,dotProduct_single,mul_one]
  exact mul_div_cancel_left₀ _ p.tempo.ne'

theorem same : Same c ((b.d c).hit (b.arg c (tailXY u))).1 u := by
  have x := p.d.hit_x (p.ok (tailXY u))
  have y := p.d.hit_y (p.ok (tailXY u))
  conv_rhs at x => rw [p.arg]
  conv_rhs at y => rw [p.arg]
  change _ - 0 = u 2 at x
  change _ - b.peak = u 3 - b.peak - k at y
  rw [sub_zero] at x
  refine ⟨x.symm, ?_⟩
  convert p.deck using 1
  linear_combination -y

variable [T.Glide.PocketTheory]

theorem vector : (b.front c).vector c u = (b.d c).n (b.arg c (tailXY u)) := by
  rw [Front.vector,p.cone]
  exact p.d.hit_inverse (p.ok _) p.same

theorem ray : (b.front c).RayAt c u where
  transverse := by rw [p.vector]; exact p.radial_price _
  direction := by rw [p.vector]; exact p.run _
  defect := by
    rw [p.vector,p.cone,p.d.eikonal (p.ok _),mul_zero]
    exact .zero

end Lit

namespace Ok
variable (h : b.Ok c) [ArcTheory] [MeridianTheory] [Short] [T.Glide.PocketTheory]
include h

theorem orientation (u) (p : (b.front c).Footprint c (tailXY u)) :
    0 < b.sign * (b.front c).vector c u 2 := by
  obtain ⟨_,w⟩ := h.lit p
  rw [w.vector]
  exact h.radial_sign _

theorem sound [ElemTheory] : (b.front c).Sound c where
  freq_pos := h.freq_pos
  freq_int := h.freq_int
  tone_pos := h.tone_pos
  tone_int := h.tone_int
  pitch := h.pitch
  gate_price _ := dot_price_zero ..
  gate_hol _ y := (h.valid.dot_hol (p := port c) (q := c.flagFee)
    (h.ann.trans (by eprice [c.y.pos])) (by eprice [c.y.pos]) _ y).comp
      Hol.id.snd (fun _ e => e.2)
  gate_deck _ d _ := h.valid.dot_deck _ _ _ ⟨_,d,rfl⟩
  flag_price _ := dot_price_zero ..
  flag_hol := h.valid.dot_hol h.ann (by eprice [c.y.pos]) _
  flag_deck d _ := h.valid.dot_deck _ _ _ ⟨_,d,rfl⟩
  marked e := h.valid.dot_plateau (h.ann.trans (by eprice [c.y.pos]))
    (by eprice [c.y.pos]) (h.outer e)
  aperture p := (h.by_foot p).ap (by eprice [c.y.pos]) h.ap
  space_hol p := (h.lit p).choose_spec.hol
  space_deck d := h.space_deck ⟨_,d,rfl⟩
  ray p := (h.lit p).choose_spec.ray

end Ok

open ZoomCalc.LiftsOn renaming id → lid

structure Family (c : Chance) {I : Tablet} (B : I → Beacon) : Prop where
  valid : c.Valid
  ok (i) : (B i).Ok c
  peak : Lifts fun i => (B i).peak
  sign : Lifts fun i => (B i).sign
  freq : Lifts fun i => (B i).freq
  tone : Lifts fun i => (B i).tone

namespace Family
variable {I : Tablet} {B : I → Beacon} (F : Family c B)
include F

theorem pip : Lifts (fun p : I × K => (B p.1).pip c p.2) :=
  ((lid.fst.post F.peak).pair lid.snd).post (lifts_dot ..)

theorem tempo : Lifts fun i => (B i).tempo c :=
  (F.tone.mul (.const _)).mul (.const _)

theorem point : Lifts fun i => (B i).point :=
  .pi fun k => by
    fin_cases k <;> first | exact .const 0 | exact F.peak

theorem angle : Lifts fun i => (B i).angle c := by
  have p : Lifts fun i => (B i).pitch c :=
    ((F.freq.mul (.const _)).div (.const _) (fun _ _ => by norm_num)).div F.tempo
      (fun i _ => (F.ok i).tempo.ne')
  have m := F.valid.regular.pocket_reg.lifts.comp F.point
    (fun i _ => scoped_band F.valid ((B i).sc c))
  exact p.div (m.entry 1 1).sqrt (fun i _ => (F.ok i).root.low.ne_zero)

variable [MeridianTheory]

theorem d : Bench.Family univ (fun i => (B i).d c) :=
  family_focus F.valid F.point (fun _ _ => sc ..) false F.angle (fun i _ => (F.ok i).angle)

theorem q : Lifts fun i => (B i).q c :=
  (F.sign.mul (.const _)).div (F.d.h.mul F.d.A)
    (fun i _ => mul_ne_zero (F.ok i).d.h_exact.low.ne_zero (F.ok i).d.A_exact.low.ne_zero)

theorem arg : Lifts (fun p : I × Plane => (B p.1).arg c p.2) :=
  ((lid.fst.post F.q).pair (lid.snd.fst.post (lifts_clamp _))).pair
    (((lid.snd.snd.sub (lid.fst.post F.peak)).post lifts_saw).post (lifts_clamp _))

variable [ArcTheory] [Short] [GenericTheory]

theorem liftable : Choir.Liftable ⟨I,fun i => (B i).front c⟩ where
  freq := F.freq
  tone := F.tone
  gate := ((lid.fst.post F.peak).pair lid.snd.snd).post (lifts_dot ..)
  flag := ((lid.fst.post F.peak).pair lid.snd).post (lifts_dot ..)
  space := (lid.fst.post F.tempo).mul ((F.d.reindex lid.fst (mapsTo_univ ..)).G
    F.arg (fun i _ => (F.ok i.1).ok _))

end Family
end Beacon

end Layout
end

/-!
# Installing the connector carriers

Reserve a buffered hole, distribute peaks for internal beacons
nearby, and set costs on the inherited temporal grid.
-/

namespace Layout

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

open scoped ZoomCalc.Tablet
open ZoomCalc.LiftsOn renaming id → lid

variable {c : Chance}

abbrev edge (c : Chance) := c.ω * 1e-22
abbrev row (c : Chance) := c.ω * 1e-18
abbrev gapPeak (c : Chance) := c.ω * 1e-17

def Interior (c : Chance) (x : K) :=
  mon (edge c) ≤ x ∧ x ≤ loop c - mon (edge c)

structure Refuge (c : Chance) (s : Choir) (y : K) : Prop where
  interior : Interior c y
  ap : c.d.Ap c.b 520 y
  closed {z} : By c (edge c) z y → ∀ i, (s.front i).flag z = 0

local macro "rate" : tactic => `(tactic|eprice [c.y.pos])

theorem Interior.room {x y} (p : Interior c x) (d : High (edge c) (y-x)) :
    y ∈ Ioo 0 (loop c) := by
  have b := d.abs_lt (ExactPrice.mon _).low
  rw [abs_of_pos (mon_pos _),abs_lt] at b
  constructor <;> karith [p.1,p.2,b]

theorem interior_clip (v : c.Valid) {x} (h : x ∈ Ico 0 (loop c)) :
    ∃ y, Interior c y ∧ Price (edge c) (y-x) := by
  let m := mon (edge c)
  have e : c.annFee < edge c := v.annFee_hi.trans_lt (by rate)
  have a : m ≤ loop c-m := by
    have b := ((ExactPrice.mon _).price.add (ExactPrice.mon _).price).high e
    have d := b.abs_lt v.loop_exact.low
    rw [abs_of_pos v.loop_pos] at d
    exact le_sub_iff_add_le.mpr ((abs_lt.mp d).2.le)
  rcases le_total x m with u|u
  · exact ⟨m,⟨le_rfl,a⟩,(Price.mon _).of_le (sub_nonneg.mpr u) (sub_le_self _ h.1)⟩
  rcases le_total (loop c-m) x with d|d
  · have p : Price (edge c) (x-(loop c-m)) :=
      (show Price (edge c) m from Price.mon _).of_le (sub_nonneg.mpr d)
        (by karith [h.2])
    exact ⟨_,⟨a,le_rfl⟩,p.sub_symm⟩
  exact ⟨_,⟨u,d⟩,by rw [sub_self]; exact .zero⟩

theorem reserve (v : c.Valid) {s : Choir} (h : s.External c) :
    ∃ y, Refuge c s y := by
  obtain ⟨x,p,e⟩ := h.hole
  obtain ⟨a,g,k⟩ := v.loop_repr x
  obtain ⟨y,m,d⟩ := interior_clip v g
  have r : By c (edge c) y x :=
    (By.sub d).trans (By.symm ⟨_,k,by rw [sub_self]; exact .zero⟩)
  refine ⟨y,m,r.ap (by rate) (p.mono (mon_pos _).le (by norm_num)),?_⟩
  intro z w i
  obtain ⟨k,d,a⟩ := w.trans r
  rw [sub_right_comm] at a
  have q := e _ (a.mono (by rate)) i
  obtain ⟨t,d,rfl⟩ := d
  exact ((congrArg (s.front i).flag (sub_add_cancel ..)).symm.trans
    ((h.valid i).flag_deck d _)).trans q

abbrev keyRate (c : Chance) := 0.4*c.db

structure Tuning (c : Chance) (t : K) : Prop where
  mesh : IntK (t/c.y.time.inherited)
  pos : 0 < t
  pitch : ExactPrice (keyRate c) ((c.G*c.mz)/t)

theorem tune (v : c.Valid) : ∃ t, Tuning c t := by
  obtain ⟨_,time⟩ := v.time
  let M := c.y.time.inherited
  have mp : 0 < M := time.inherited_pos
  let goal := (c.G*c.mz)/mon (keyRate c)
  have gp : 0 < goal := div_pos (mul_pos v.G_pos v.mz_pos) (mon_pos _)
  have gl : Low (-(keyRate c)) goal :=
    (v.ref_low.div (Price.mon _) (mon_pos _).ne').mono (by
      karith [show geo c.y ≤ c.ω by rate])
  obtain ⟨z,i,a,b⟩ := IntK.exists_floor (goal/M)
  rw [le_div_iff₀ mp] at a
  rw [div_lt_iff₀ mp] at b
  let t := (z+1)*M
  have tp : 0 < t := gp.trans b
  have tl := gl.of_abs_le (show |goal| ≤ |t| by
    rw [abs_of_pos gp,abs_of_pos tp]; exact b.le)
  refine ⟨t,?_,tp,?_⟩
  · simpa only [t,M,mul_div_cancel_right₀ _ mp.ne'] using i.add .one
  · have d : Price 0 (t-goal) := time.inherited_price.of_le
      (sub_nonneg.mpr b.le) (by unfold t; rw [add_mul,one_mul]; karith [a])
    have e : ExactPrice 0 (goal/t) := by
      have a := d.div tl
      rw [sub_div,div_self tp.ne'] at a
      have hi := a.high (show 0 < _ by rate)
      zprice [hi]
    rw [show c.G*c.mz/t = goal/t*mon (keyRate c) by unfold goal; field_simp [(mon_pos _).ne']]
    simpa using e.mul (ExactPrice.mon (keyRate c))

omit [Request] [Design] [Forecast] in
theorem rows {I : Tablet} {p q r} (h : Price r (tabCard I)) (e : p ≤ q+r) (x : K) :
    ∃ y : I → K, Lifts y ∧
      (∀ i, Price p (y i-x)) ∧ (∀ i, Low q (y i-x)) ∧
      ∀ i j, i ≠ j → Low q (y i-y j) := by
  obtain ⟨z,l,b,a,_,s⟩ := spine (T := I) (.const false)
  refine ⟨_,(LiftsOn.const x).add ((LiftsOn.const (mon q)).mul l),fun i => ?_,
    fun i => ?_,fun i j n => ?_⟩
  · rw [add_sub_cancel_left]
    exact ((Price.mon _).mul (h.of_abs_le ((a i).trans (le_abs_self _)))).mono e
  · rw [add_sub_cancel_left]
    simpa only [add_zero] using (ExactPrice.mon q).low.mul (b i)
  · rw [add_sub_add_left_eq_sub, ← mul_sub]
    simpa only [add_zero] using (ExactPrice.mon q).low.mul (s i j n)

structure Hub extends Kiosk where
  hole : K
  peak : toKiosk.Inside → K
  tone : K

namespace Hub
variable (u : Hub)

def beacon (i : u.Inside) : Beacon where
  peak := u.peak i
  sign := if i.2 then -1 else 1
  freq := u.c.mz * u.circuit.qty (u.circuit.wire (.inr i.1),1)
  tone := u.tone

abbrev inside (i) := (u.beacon i).front u.c
abbrev pip (i) := (u.beacon i).pip u.c
abbrev front := Sum.elim u.outside.front u.inside
abbrev choir : Choir := ⟨.of u.Carrier,u.front⟩

structure Ok : Prop where
  valid : u.c.Valid
  good : u.Good 0
  outside : u.outside.External u.c
  refuge : Refuge u.c u.outside u.hole
  tuning : Tuning u.c u.tone
  lift_peak : Lifts u.peak
  near (i) : Price (row u.c) (u.peak i-u.hole)
  away (i) : Low (gapPeak u.c) (u.peak i-u.hole)
  split {i j} : i ≠ j → Low (gapPeak u.c) (u.peak i-u.peak j)

theorem install (k : Kiosk) (v : k.c.Valid) (g : k.Good 0)
    (e : k.outside.External k.c) : ∃ u : Hub, u.toKiosk = k ∧ u.Ok := by
  obtain ⟨x,a⟩ := reserve v e
  obtain ⟨y,m⟩ := tune v
  have p : Price (-k.c.circuitFee) (tabCard k.Inside) := by
    rw [tabCard_prod,tabCard_fintype (A := Bool)]
    simpa only [add_zero] using g.ok.connections.mul (Price.natCast (Fintype.card Bool))
  obtain ⟨z,l,n,b,s⟩ := rows (I := .of k.Inside) p
    (show row k.c ≤ gapPeak k.c + _ by eprice [k.c.y.pos]) x
  exact ⟨⟨k,x,z,y⟩,rfl,v,g,e,a,m,l,n,b,s _ _⟩

namespace Ok
variable {u} (h : u.Ok)
include h

local macro "wide" : tactic => `(tactic|eprice [u.c.y.pos])

theorem peak (i) : u.peak i ∈ Icc 0 (loop u.c) :=
  Ioo_subset_Icc_self (h.refuge.interior.room ((h.near i).high (by wide)))

theorem beacon (i) : (u.beacon i).Ok u.c where
  valid := h.valid
  ap := ap_step h.refuge.ap ((h.near i).mono (by wide))
  sign := by cases i with | mk _ b => cases b <;> [left;right] <;> rfl
  freq_pos := mul_pos h.valid.mz_pos (h.good.qty_pos h.valid _)
  freq_int := by
    simp only [Hub.beacon,mul_div_cancel_left₀ _ h.valid.mz_pos.ne']
    exact h.good.ok.charges _
  tone_pos := h.tuning.pos
  tone_int := h.tuning.mesh
  pitch := by
    let j := (u.circuit.wire (.inr i.1),(1 : Fin 2))
    have p : (u.beacon i).pitch u.c = u.c.G*u.c.mz/u.tone *
        (u.circuit.qty j/u.c.G)/(3*u.c.b.red) := by
      change (u.c.mz*u.circuit.qty j*u.c.b.pocketUnit/3) /
        (u.tone*u.c.b.pocketUnit*u.c.b.red) = _
      field_simp [h.valid.G_pos.ne',h.valid.regular.pocketUnit_pos.ne']
    rw [p]
    zprice [h.tuning.pitch,h.valid.red_exact,h.good.qty_ratio h.valid j]

theorem family : Beacon.Family u.c (I := .of u.Inside) u.beacon where
  valid := h.valid
  ok := h.beacon
  peak := h.lift_peak
  sign := lid.snd.standard (fun b : Bool => if b then -1 else 1)
  tone := .const _
  freq := (LiftsOn.const _).mul
    (((lid.fst.inr.post h.good.ok.lift_wire).pair (.const 1)).post h.good.ok.lift_qty)

theorem freq (i) :
    (u.front (u.carrier i)).freq = u.c.mz * tap u.circuit.qty (u.port i) := by
  rcases i with i|⟨i,w⟩
  · change _ = u.c.mz * u.circuit.qty (u.circuit.wire (.inl i),1)
    rw [h.good.ok.axial,mul_div_cancel₀ _ h.valid.mz_pos.ne']
    rfl
  · cases w
    · rfl
    · exact congrArg _ (sub_eq_zero.mp (h.good.ok.locked i.1))

theorem separates {x y} (a : Price (row u.c) (x-y)) (b : Low (gapPeak u.c) (x-y)) :
    ¬By u.c (halo u.c) x y := by
  intro d
  have e := h.valid.annFee_hi
  have p := h.valid.by_short (e.trans_lt (by wide)) d (a.high (e.trans_lt (by wide)))
  exact not_lt_of_ge (p.le b) (by wide)

theorem separates_pair {i j} (a : By u.c (halo u.c) (u.peak i) (u.peak j)) : i = j :=
  of_not_not (fun e => h.separates ((h.near i).sub_trans (h.near j).sub_symm) (h.split e) a)

theorem closed {y} (a : By u.c (halo u.c) y u.hole) (i) : (u.front i).flag y = 0 := by
  rcases i with i|i
  · exact h.refuge.closed (a.mono (by wide)) i
  · by_contra d
    exact h.separates (h.near i) (h.away i) (((h.beacon i).flag d).symm.trans a)

theorem exterior {z i j} (a : (u.outside.front i).Outer u.c z)
    (b : (u.inside j).Outer u.c z) : False :=
  one_ne_zero (((h.outside.valid i).marked a).symm.trans (h.refuge.closed
    ((((h.beacon j).outer b).mono (by wide)).trans
      (By.sub ((h.near j).mono (by wide)))) _))

theorem solo {z i j} (a : (u.front i).Outer u.c z) (b : (u.front j).Outer u.c z) : i = j := by
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg _ (h.outside.solo a b)
  · exact (h.exterior a b).elim
  · exact (h.exterior b a).elim
  · exact congrArg _ (h.separates_pair ((((h.beacon i).outer a).symm.trans
      ((h.beacon j).outer b)).mono (by wide)))

variable [ArcTheory] [MeridianTheory] [Short] [T.Glide.PocketTheory] [ElemTheory]

theorem sound (i) : (u.front i).Sound u.c :=
  match i with
  | .inl i => h.outside.valid i
  | .inr i => (h.beacon i).sound

variable [GenericTheory]

theorem orchestra : u.choir.Sound u.c where
  freq := .sum_cases h.outside.freq h.family.freq
  tone := .sum_cases h.outside.tone h.family.tone
  flag := lift_split h.outside.flag h.family.liftable.flag
  gate := lift_split h.outside.gate h.family.liftable.gate
  space := lift_split h.outside.space h.family.liftable.space
  solo := h.solo
  valid := h.sound

end Ok
end Hub

end Layout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
