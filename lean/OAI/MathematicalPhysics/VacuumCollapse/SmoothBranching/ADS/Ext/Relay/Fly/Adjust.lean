module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Adjustment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Lining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierPass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Re-clocking a ruling

To improve conditioning for the glider pencils (A layer), we use
a new clock on each launch. Old affine time s goes to t; the new time
will agree on the illuminated arc with that of an unmodulated pencil.
Fee b is fairly generous. We need chart Jacobians over lit events to be
much cheaper, but outside (and even for the slope map) we can use the
full b. Hence the speed changing rapidly across launches isn't a problem,
provided that we don't let an *unbounded* time factor multiply that
variation.

Here we show:

* A re-clocking depending only on pitch (third launch coordinate)
  respects the deck conditions if duplicates have equal pitch.
* It yields a replacement, carrying over width and rate bounds with
  controlled losses; we are aiming for a sharper rate on lit events.
* Cheap conditioning there on the position side automatically yields
  cheap conditioning for the backs (even in the spectator directions).
* A criterion for cheap conditioning, from unit guide Jacobian and
  velocity bounds, and Lipschitz dependence in spectator directions.
* Existence of a bounded-displacement clock.
* How this applies to the glider wings. This gives `Adjustment`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Adjust

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped KArith RealArith
open ZoomCalc DSL

-- Cache some Cartesian instances and align additive forgetful paths.

attribute [local instance 1100] AddCommGroup.toAddCommMonoid

local macro "cache " A:term:max : command =>
  `(@[reducible] local instance [Zoom] : Module K $A := inferInstance
    @[reducible] local instance [Zoom] : Cart $A := inferInstance)

cache K
cache (K × K)
cache K4
cache (Launch K)
cache (Coord K)
cache (Launch K × K4)
cache (Launch K × Coord K)

/-! ## The re-clocking device

### Crude conditioning
-/

section
variable [Zoom]

section
variable {A B C R S T : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Reps A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Reps B S]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Reps C T]
  {p q : ℝ} {f : A → B} {g : B → C}

/-- Wide with rate control (no price on values). -/
structure Joint (p : ℝ) (f : A → B) : Prop extends UniformZ p f where
  nonneg : 0 ≤ p
  rate (x) {v} : Price 0 v → Price (-p) (difZ f x v)

omit [Module K A] [Module K B] [Prices B] [AddCommGroup B] in
theorem widen (h : UniformZ p f) (l : p ≤ q) : UniformZ q f :=
  ⟨h.lifts, fun x => (h.hol x).mono (disc_anti l)⟩

namespace Joint

theorem holAt (h : Joint p f) (x) : HolAt f x := ⟨_,h.hol x⟩

theorem mono (h : Joint p f) (l : p ≤ q) : Joint q f where
  toUniformZ := widen h.toUniformZ l
  nonneg := h.nonneg.trans l
  rate x _ hv := (h.rate x hv).mono (neg_le_neg l)

variable [Cart A] [Cart B]

theorem id (hp : 0 ≤ p) : Joint p (fun x : A => x) where
  lifts := .id
  hol _ := .id
  nonneg := hp
  rate x v hv := by
    rw [difZ_id]
    exact hv.mono (neg_nonpos.mpr hp)

variable [ArcTheory]

theorem price (h : Joint p f) (x : A) {v : A} (hv : Price q v) :
    Price (q-p) (difZ f x v) := by
  rw [← smul_inv_smul₀ (mon_pos q).ne' v, ← mon_neg, (h.holAt x).difZ_dir_smul]
  exact (Price.mon q).smul (h.rate x (neg_add_cancel q ▸ (Price.mon (-q)).smul hv))

theorem mapsTo (h : Joint p f) (x) (hq : 0 ≤ q) :
    Set.MapsTo f (disc (p+q) x) (disc q (f x)) := by
  intro y hy
  have a := disc_anti (le_add_of_nonneg_right hq) hy
  have c := (h.hol x).high_sub_of_difZ (fun z _ _ => h.rate z) a mem_disc_self (mem_disc.mp hy)
  exact mem_disc.mpr (c.mono (by rarith))

omit [AddCommGroup C] [Module K C] [Prices C] in
theorem post (h : Joint p f) (j : UniformZ q g) (hq : 0 ≤ q) :
    UniformZ (p+q) (fun x => g (f x)) where
  lifts := h.lifts.post j.lifts
  hol x := (j.hol _).comp ((h.hol x).mono (disc_anti (le_add_of_nonneg_right hq))) (h.mapsTo x hq)

theorem comp [Cart C] (j : Joint q g) (h : Joint p f) :
    Joint (p+q) (fun x => g (f x)) where
  toUniformZ := h.post j.toUniformZ j.nonneg
  nonneg := add_nonneg h.nonneg j.nonneg
  rate x v hv := by
    rw [(j.holAt _).difZ_comp (h.holAt x)]
    exact (j.price (f x) (h.rate x hv)).mono (by rarith)

theorem pair [Cart C] {u : A → C} (h : Joint p f) (j : Joint p u) :
    Joint p (fun x => (f x, u x)) where
  nonneg := h.nonneg
  lifts := h.lifts.pair j.lifts
  hol x := (h.hol x).pair (j.hol x)
  rate x v hv := by
    rw [(h.holAt x).difZ_pair (j.holAt x)]
    exact (h.rate x hv).pair (j.rate x hv)

theorem fst [Cart C] {u : A → B × C} (h : Joint p u) : Joint p (fun x => (u x).1) where
  nonneg := h.nonneg
  lifts := h.lifts.fst
  hol x := (h.hol x).fst
  rate x v hv := by
    rw [(h.holAt x).difZ_fst]
    exact (h.rate x hv).fst

theorem snd [Cart C] {u : A → B × C} (h : Joint p u) : Joint p (fun x => (u x).2) where
  nonneg := h.nonneg
  lifts := h.lifts.snd
  hol x := (h.hol x).snd
  rate x v hv := by
    rw [(h.holAt x).difZ_snd]
    exact (h.rate x hv).snd

/-- Wide maps with price give joint conditioning. -/
theorem of_price (hp : 0 ≤ p) (h : UniformZ p f) (hq : q ≤ 0)
    (j : ∀ x, Price q (f x)) : Joint (p - q) f where
  nonneg := by rarith [hp,hq]
  toUniformZ := widen h (by rarith [hq])
  rate x _ hv := ((h.hol x).price_difZ_disc (fun y _ => j y) mem_disc_self hv).mono (by rarith)

end Joint
end

/-! ### Clock change -/

abbrev pitch (a : Coord K) := a.1 2

structure Clock where
  fwd : K × K → K
  rev : K × K → K

namespace Clock

variable (c : Clock)

/-- From old to new time; pitch is unchanged. -/
def next (a : Coord K) : Coord K :=
  (a.1, c.fwd (pitch a, a.2))

def prev (a : Coord K) : Coord K :=
  (a.1, c.rev (pitch a, a.2))

def chart (r : Chart K) : Chart K :=
  { r with
    pos := fun a => r.pos (c.prev a)
    light := fun a => r.light (c.prev a)
    back := fun j x => c.next (r.back j x) }

def warp (w : Warp K) : Warp K :=
  { w with
    slope := fun a => w.slope (c.prev a)
    aff := fun a => c.fwd (pitch a, w.aff a) }

def rule (r : Ruling) : Ruling :=
  { r with chart := c.chart r.chart, warp := c.warp r.warp }

structure Law (p : ℝ) : Prop where
  fwd : Joint p c.fwd
  rev : Joint p c.rev
  undo (x t) : c.rev (x, c.fwd (x, t)) = t
  redo (x t) : c.fwd (x, c.rev (x, t)) = t
  mono (x) : StrictMono (fun t => c.rev (x,t))

-- By definition: new bend = old bend ∘ prev, new unbend = next ∘ old unbend.

namespace Law
variable {c} {p : ℝ} (L : Law c p)
include L

theorem prev_next (a) : c.prev (c.next a) = a :=
  Prod.ext rfl (L.undo _ _)

theorem next_prev (a) : c.next (c.prev a) = a :=
  Prod.ext rfl (L.redo _ _)

theorem replace (r : Ruling) : r.Replace (c.rule r) where
  pad := rfl
  share := rfl
  back j x := (congrArg _ (L.prev_next (r.chart.back j x))).symm
  pos a := (congrArg _ (L.prev_next (r.warp.unbend a))).symm
  light a := (congrArg _ (L.prev_next (r.warp.unbend a))).symm
  g := rfl
  plus := rfl
  minus := rfl

omit L in
theorem same {r : Chart K} {a b} (h : (c.chart r).Same a b) :
    r.Same (c.prev a) (c.prev b) :=
  ⟨h.left,h.right,h.pos⟩

theorem warpLegal {w : Warp K} {r} (h : w.Legal r) :
    (c.warp w).Legal (c.chart r) where
  slope_aff l y := by
    change w.slope (c.prev (c.next (l,w.aff (l,y)))) = _
    rw [L.prev_next]
    exact h.slope_aff l y
  aff_slope l s := by
    change c.fwd (_, w.aff (l, w.slope (l, c.rev (l 2,s)))) = _
    rw [h.aff_slope, L.redo]
  strictMono_slope l := (h.strictMono_slope l).comp (L.mono _)
  strictMono_g := h.strictMono_g
  plus := h.plus
  minus := h.minus
  antitone_plus := h.antitone_plus
  monotone_minus := h.monotone_minus
  deck_slope i := h.deck_slope (same i)
  deck_g i := h.deck_g (same i)
  deck_plus i := h.deck_plus (same i)
  deck_minus i := h.deck_minus (same i)

variable [ArcTheory]

omit L [ArcTheory] in
theorem pitch_joint {p : ℝ} (hp : 0 ≤ p) : Joint p pitch where
  lifts := .apply (LiftsOn.id.fst) 2
  hol x := Hol.id.fst.apply 2
  nonneg := hp
  rate x v hv := by
    have e := HasDifZ.id (x := x) (v := v)
    rw [show difZ pitch x v = v.1 2 from (e.fst.apply 2).difZ]
    exact (hv.fst.apply 2).mono (neg_nonpos.mpr hp)

omit L in
theorem pair_joint : Joint 0 (fun x : Coord K => (pitch x, x.2)) :=
  (pitch_joint le_rfl).pair (Joint.id le_rfl).snd

theorem prev : Joint p c.prev :=
  (Joint.id L.rev.nonneg).fst.pair ((L.rev.comp pair_joint).mono (zero_add _).le)

theorem dprev (a v) :
    difZ c.prev a v = (v.1, difZ c.rev (pitch a,a.2) (pitch v,v.2)) :=
  by
    have e := HasDifZ.id (x := a) (v := v)
    have h := (e.fst.apply 2).pair e.snd
    have i := (L.rev.holAt _).hasDifZ_comp h
    exact (e.fst.pair i).difZ

theorem chartLegal {r : Chart K} (h : r.Legal)
    (pit : ∀ {a b}, r.Same a b → pitch a = pitch b)
    (hol : ∀ a, HolAt r.pos a) : (c.chart r).Legal := by
  have key {a b} (i : (c.chart r).Same a b) : pitch a = pitch b :=
    @pit (c.prev a) (c.prev b) (same i)
  have time {a b} (i : (c.chart r).Same a b) : a.2 = b.2 := by
    have j : c.rev (pitch a, a.2) = c.rev (pitch b, b.2) := h.deck_snd (same i)
    rw [key i] at j
    exact (L.mono _).injective j
  exact {
    light := fun _ => h.light _
    pad := h.pad
    share := h.share
    sum_share := h.sum_share
    pad_at := h.pad_at
    pos_back := fun i j => (congrArg _ (L.prev_next _)).trans (h.pos_back i j)
    light_back := fun i j => (congrArg _ (L.prev_next _)).trans (h.light_back i j)
    deck_snd := time
    deck_light := fun {a b} i s => by
      change r.light (_, c.rev (pitch a,s)) = r.light (_, c.rev (pitch b,s))
      rw [key i]
      exact h.deck_light (same i) _
    deck_pos := fun {a b} i {s} j => by
      change r.pos (_, c.rev (pitch a,s)) = r.pos (_, c.rev (pitch b,s))
      rw [← key i]
      exact h.deck_pos (same i) j
    deck_dif := fun {a b} i => by
      funext v
      change difZ (fun a => r.pos (c.prev a)) a v = difZ (fun a => r.pos (c.prev a)) b v
      rw [(hol _).difZ_comp (L.prev.holAt a), (hol _).difZ_comp (L.prev.holAt b)]
      rw [h.deck_dif (same i), L.dprev, L.dprev, key i, time i]
  }

end Law
end Clock

/-! ### Chart and warp transport -/

abbrev Sky := Fin 3 → K

abbrev Site := Sky × Coord K

def pos (r : Sky → Chart K) (x : Site) := (r x.1).pos x.2

def lamp (r : Sky → Chart K) (x : Site) := (r x.1).light x.2

def back (r : Sky → Chart K) (j) (x : Sky × K4) := (r x.1).back j x.2

/-- Sharp conditioning over illuminated coordinates. Both bounds are
tested on the **position** map. -/
structure Sharp (η : ℝ) (r : Sky → Chart K) : Prop where
  fwd {x} : 0 < lamp r x → ∀ {d}, Price 0 d → Price (-η) (difZ (pos r) x d)
  inv {x} : 0 < lamp r x → ∀ {d : Site}, Price 0 d.1 → Price 0 (difZ (pos r) x d) →
    Price (-η) d.2

/-- Wide and duplicate-compatible before re-clocking. On the backs,
pitch/time need some price bound but e.g. Killing time need not. -/
structure Bare (p b : ℝ) (r : Sky → Chart K) : Prop where
  legal (v) : (r v).Legal
  width_pos : UniformZ p (pos r)
  width_lamp : UniformZ p (lamp r)
  width_back (j) : UniformZ p (back r j)
  width_pad : UniformZ b (fun x : Sky × K4 => (r x.1).pad x.2)
  width_share (j) : UniformZ b (fun x : Sky × K4 => (r x.1).share j x.2)
  price (j x) : Price (-p) (pitch (back r j x), (back r j x).2)
  pitch_eq (v) {a m} : (r v).Same a m → pitch a = pitch m

variable [ArcTheory]

theorem near_pos {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : A → K} {x} (h : HolAt f x) (hx : 0 < f x) : ∀ᶠ y in nhdsZ x, 0 < f y := by
  obtain ⟨p,hp⟩ := exists_exact hx.ne'
  filter_upwards [h.contAtZ.tendsto.eventually (disc_mem_nhdsZ p)] with y hy
  have t := (mem_disc.mp hy).abs_lt hp.low
  rw [abs_of_pos hx, abs_lt, lt_sub_iff_add_lt, neg_add_cancel] at t
  exact t.1

/-- Paying for backs via sharp positions. -/
theorem Sharp.quality {η b} {r : Sky → Chart K} (S : Sharp η r)
    (legal : ∀ v, (r v).Legal)
    (wide : UniformZ b (pos r)) (light : UniformZ b (lamp r))
    (bk : ∀ j, UniformZ b (back r j))
    (pad : UniformZ b (fun x : Sky × K4 => (r x.1).pad x.2))
    (share : ∀ j, UniformZ b (fun x : Sky × K4 => (r x.1).share j x.2)) :
    Chart.Quality b η r where
  legal := legal
  pos := wide
  light := light
  back := bk
  pad := pad
  share := share
  dif_pos {v a} hv _ := S.fwd (x := (v,a)) hv
  dif_back {v j x} hp hq d hd := by
    let a := (r v).back j x
    have hl : 0 < lamp r (v,a) := hp.trans_eq ((legal v).light_back hp hq).symm
    let f (z : Sky × K4) : Site := (z.1, back r j z)
    have he : (fun z => pos r (f z)) =ᶠ[nhdsZ (v,x)] (fun z => z.2) := by
      filter_upwards [near_pos (x := (v,x)) ⟨_,pad.hol (v,x)⟩ hp,
        near_pos (x := (v,x)) ⟨_,(share j).hol (v,x)⟩ hq] with z hp hq
      exact (legal z.1).pos_back hp hq
    have hb : HolAt (back r j) (v,x) := ⟨_,(bk j).hol _⟩
    have h₁ := (HasDifZ.id (v := d)).fst.pair (hb.hasDifZ d)
    have h₂ := (show HolAt (pos r) (f (v,x)) from ⟨_,wide.hol _⟩).hasDifZ_comp h₁
    apply S.inv hl (d := (_,difZ (back r j) (v,x) d)) hd.fst
    have e := (h₂.congr he).uniq HasDifZ.id.snd
    exact e.symm ▸ hd.snd

namespace Clock

def pull (c : Clock) (x : Site) : Site := (x.1, c.prev x.2)

namespace Law
variable {c : Clock} {p b η : ℝ} (L : c.Law p)
  {r : Sky → Chart K} (B : Bare p b r)

include L

theorem pull : Joint p c.pull :=
  (Joint.id L.rev.nonneg).fst.pair
    ((L.prev.comp (Joint.id le_rfl).snd).mono (zero_add _).le)

include B

theorem wide_pos : UniformZ (p+p) (pos (c.chart ∘ r)) :=
  L.pull.post B.width_pos L.rev.nonneg

theorem wide_lamp : UniformZ (p+p) (lamp (c.chart ∘ r)) :=
  L.pull.post B.width_lamp L.rev.nonneg

theorem wide_back (hb : 3*p ≤ b) (j) : UniformZ b (back (c.chart ∘ r) j) := by
  have hp := L.rev.nonneg
  have pair : Joint (p - -p) (fun x => (pitch (back r j x), (back r j x).2)) := by
    have k := B.width_back j
    apply Joint.of_price hp _ (neg_nonpos.mpr hp) (B.price j)
    exact {
      lifts := (k.lifts.fst.apply 2).pair k.lifts.snd
      hol := fun _ => ((k.hol _).fst.apply 2).pair (k.hol _).snd }
  have v := widen (L.fwd.comp pair).toUniformZ (q := b) (by rarith [hb])
  have u := widen (B.width_back j) (q := b) (by rarith [hp,hb])
  exact {
    lifts := u.lifts.fst.pair v.lifts
    hol := fun _ => (u.hol _).fst.pair (v.hol _) }

theorem chart (hb : 3*p ≤ b) (S : Sharp η (c.chart ∘ r)) :
    Chart.Quality b η (c.chart ∘ r) := by
  have l : p+p ≤ b := by rarith [hb,L.rev.nonneg]
  refine S.quality ?_ (widen (L.wide_pos B) l) (widen (L.wide_lamp B) l)
    (L.wide_back B hb) B.width_pad B.width_share
  intro v
  refine L.chartLegal (B.legal v) (B.pitch_eq v) ?_
  intro a
  have g : HolAt (pos r) (v,a) := ⟨_,B.width_pos.hol _⟩
  exact HolAt.comp (f := fun a => (v,a)) g ((HolAt.const v).pair .id)

omit B

/-- The warp consumes reserve, but doesn't need sharp conditioning. -/
theorem warp {fee} {w : Sky → Warp K} (hb : 3*p ≤ b) (hf : fee ≤ b)
    (h : Warp.Quality (b/2) fee r w) :
    Warp.Quality b b (c.chart ∘ r) (c.warp ∘ w) := by
  have hp := L.rev.nonneg
  have bb : 0 ≤ b/2 := by rarith [hb,hp]
  have lb : b/2 ≤ b := by rarith [bb]
  have s : Joint b (fun x : Site => (c.warp (w x.1)).slope x.2) := by
    have s : Joint (b/2) (fun x : Site => (w x.1).slope x.2) :=
      ⟨h.slope,bb,h.dif_slope⟩
    exact (s.comp L.pull).mono (by rarith [hb,hp])
  have t : Joint b (fun x : Site => (c.warp (w x.1)).aff x.2) := by
    have a : Joint (b/2) (fun x : Site => (w x.1).aff x.2) :=
      ⟨h.aff,bb,h.dif_aff⟩
    have k : Joint (b/2) (fun x : Site => pitch x.2) :=
      ((pitch_joint bb).comp (Joint.id le_rfl).snd).mono (zero_add _).le
    exact (L.fwd.comp (k.pair a)).mono (by rarith [hb,hp])
  exact {
    legal := fun v => L.warpLegal (h.legal v)
    slope := s.toUniformZ
    aff := t.toUniformZ
    g := widen h.g lb
    plus := widen h.plus lb
    minus := widen h.minus lb
    dif_slope := s.rate
    dif_aff := t.rate
    sec_g := h.sec_g
    sec_g_inv := fun _ _ _ _ => (h.sec_g_inv ..).mono (neg_le_neg hf) }

end Law
end Clock

end

/-!
## A cheap Jacobian criterion

Suppose a position map is, locally at each illuminated coordinate,
obtained from a unit guide, followed by an observer isometry
depending on spectators. To check cheap conditioning of the new
chart we need only:

* the Jacobian criterion and speed bound for the guide (in a
  single frame);
* Lipschitz dependence of its positions on spectators;
* the cheapness of the position's spatial part, to allow
  for moving frames.
-/

section
open Rotate
open scoped Matrix

variable [Zoom]

def wind (v : Sky) := (Iso.az (v 0) (v 1)).symm

theorem wind_m (v) : Price 0 (wind v).m := by
  rw [wind,Iso.symm_az,Iso.m_az,Iso.azMat]
  refine price_matrix_iff.mpr fun i j => ?_
  rw [Matrix.of_apply]
  split <;> zprice []

theorem wind_shift {v w} {p} {x y : K4} (hx : Price 0 (Fin.tail x))
    (h : Price p (w-v)) (hy : Price p (y-x)) :
    Price p ((wind w).pos y - (wind v).pos x) := by
  have h₁ : Price p ((wind w).pos y - (wind w).pos x) := by
    rw [Iso.pos,Iso.pos,add_sub_add_right_eq_sub,← Matrix.mulVec_sub]
    exact ((wind_m w).mulVec hy).mono (zero_add _).symm.le
  apply h₁.sub_trans
  rw [wind,wind,Iso.symm_az,Iso.symm_az,Iso.pos_az,Iso.pos_az]
  have hc : Price p (-w 1 - -v 1) := by simpa only [neg_sub_neg] using (h.apply 1).sub_symm
  have hx1 : Price 0 (x 1) := hx.apply 0
  have hx2 : Price 0 (x 2) := hx.apply 1
  refine price_pi_iff.mpr fun i => ?_
  fin_cases i
  · change Price p (x 0 + -w 0 - (x 0 + -v 0))
    rw [add_sub_add_left_eq_sub, neg_sub_neg]
    exact (h.apply 0).sub_symm
  · change Price _ ((-_ : K).cos * _ - (-_ : K).sin * _ - ((-_ : K).cos * _ - (-_ : K).sin * _))
    rw [sub_sub_sub_comm,← sub_mul,← sub_mul]
    exact ((hc.cos_sub.mul hx1).sub (hc.sin_sub.mul hx2)).mono (add_zero _).symm.le
  · change Price _ ((-_ : K).sin * _ + (-_ : K).cos * _ - ((-_ : K).sin * _ + (-_ : K).cos * _))
    rw [add_sub_add_comm,← sub_mul,← sub_mul]
    exact ((hc.sin_sub.mul hx1).add (hc.cos_sub.mul hx2)).mono (add_zero _).symm.le
  · change Price _ (x 3 - x 3)
    rw [sub_self]
    exact .zero

open Geod ZoomCalc.Cart

structure Airy (q : ℝ) (f : Site → K4) (g : Sky → Guide K) (x : Site) : Prop where
  nonneg : 0 ≤ q
  local_eq : f =ᶠ[nhdsZ x] (fun y => (wind y.1).pos ((g y.1).Z y.2))
  space : Price 0 (Fin.tail ((g x.1).Z x.2))
  ready : ∃ h w, (g x.1).Ready h w x.2
  jac : Low q ((g x.1).jac x.2).det
  speed (u) : size u ≤ 1 → Price (-q) (difZ (g x.1).ride x.2 u)
  sway (v) (p) : Price p (v - x.1) → Price (p - q) ((g v).Z x.2 - (g x.1).Z x.2)

variable [ArcTheory] {q : ℝ} {f : Site → K4} {g : Sky → Guide K} {x : Site}
namespace Airy
variable (h : Airy q f g x) (hf : HolAt f x)
include h

variable [ShootAPI]

omit [ArcTheory] in
theorem hol_ride : HolAt (g x.1).ride x.2 := by
  obtain ⟨_,_,d⟩ := h.ready
  have u := (ShootAPI.ride_fair d).holAt.fst
  simp only [Guide.report] at u
  simpa only [sub_add_cancel] using u.add (.const ((g x.1).Z x.2, 0))

omit [ArcTheory] in
theorem hol_Z : HolAt (g x.1).Z x.2 := h.hol_ride.fst

include hf in
theorem coord (u) : difZ f x (0,u) = (wind x.1).m *ᵥ difZ (g x.1).Z x.2 u := by
  let i := fun a : Coord K => (x.1,a)
  have hi : HolAt i x.2 := (HolAt.const _).pair .id
  have e : (fun a => (wind x.1).m *ᵥ ((g x.1).Z a) + (wind x.1).a)
      =ᶠ[nhdsZ x.2] (fun a => f (i a)) :=
    hi.contAtZ.tendsto.eventually h.local_eq.symm
  have j := ((HasDifZ.const (wind x.1).m).mulVecZ (h.hol_Z.hasDifZ u)).add
    (HasDifZ.const (wind x.1).a)
  rw [Matrix.zero_mulVec, zero_add, add_zero] at j
  have k : HasDifZ i x.2 u (0,u) := (HasDifZ.const x.1).pair HasDifZ.id
  have c := (show HolAt f (i x.2) from hf).hasDifZ_comp k
  exact c.uniq (j.congr e)

variable [GenericTheory]

theorem fast (u) (hu : Price 0 u) : Price (-q) (difZ (g x.1).Z x.2 u) := by
  let c := 1 + size u
  have pos : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one (size_nonneg _)
  have hs : size (c⁻¹ • u) ≤ 1 := by
    rw [size_smul, abs_of_pos (inv_pos.mpr pos), inv_mul_le_iff₀ pos, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have pc : Price 0 c := Price.one.add (price_size.mpr hu)
  change Price _ (difZ (fun a => ((g x.1).ride a).1) x.2 u)
  rw [h.hol_ride.difZ_fst, ← smul_inv_smul₀ pos.ne' u, h.hol_ride.difZ_dir_smul]
  exact (pc.smul (h.speed _ hs)).fst.mono (zero_add _).symm.le

theorem price_jac : Price (-q) ((g x.1).jac x.2) := by
  rw [Guide.jac, basis4]
  refine price_matrix_iff.mpr fun i j => ?_
  rw [Matrix.of_apply, pack]
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact (h.fast (0,1) (.pair .zero .one)).apply i
  | cast k =>
    rw [Fin.snoc_castSucc]
    have p : Price 0 (Pi.single k (1 : K) : Launch K) := price_pi_iff.mpr fun m => by
      by_cases m = k
      · subst m; rw [Pi.single_eq_same]; exact .one
      · rw [Pi.single_eq_of_ne ‹_›]; exact .zero
    exact (h.fast _ (p.pair .zero)).apply i

theorem solve [ShaftAPI] {u} (hu : Price (-q) (difZ (g x.1).Z x.2 u)) :
    Price (-(5*q)) u := by
  have p := (h.price_jac.matrix_invZ h.jac).mulVec hu
  rw [Fintype.card_fin, Nat.cast_ofNat] at p
  obtain ⟨_,_,r⟩ := h.ready
  rw [← (ShaftAPI.toChart r h.jac.ne_zero).1 u]
  exact ((price_pi_iff.mpr fun i : Fin 3 => p.apply i.castSucc).pair
    (p.apply (Fin.last 3))).mono (by rarith)

include hf

omit [GenericTheory] [ShootAPI] in
theorem sky {v} (hv : Price 0 v) : Price (-q) (difZ f x (v,0)) := by
  let i (w : Sky) : Site := (w,x.2)
  have hi : HolAt i x.1 := HolAt.id.pair (.const _)
  let F (w : Sky) := f (i w) - f x
  have u : HolAt f (i x.1) := hf
  have gF : HolAt F x.1 := (u.comp hi).sub (.const _)
  obtain ⟨r,hr⟩ := gF
  have e := hi.contAtZ.tendsto.eventually h.local_eq
  obtain ⟨s,hs⟩ := eventually_nhdsZ_iff.mp e
  let p := max r s
  have bound (w) (hw : w ∈ disc p x.1) : Price (p-q) (F w) := by
    have a := (mem_disc.mp hw).price
    change Price _ (f (i w) - f x)
    rw [hs w (a.mono (le_max_right ..)), eq_of_eventuallyEq_nhdsZ h.local_eq]
    exact wind_shift h.space (a.mono (by rarith [h.nonneg])) (h.sway w p a)
  have b := (hr.mono (disc_anti (le_max_left ..))).price_difZ_disc bound mem_disc_self hv
  have k : HasDifZ i x.1 v (v,0) := HasDifZ.id.pair (HasDifZ.const x.2)
  have a := (u.hasDifZ_comp k).sub (HasDifZ.const (f x))
  rw [sub_zero] at a
  rw [← show difZ F x.1 v = _ from a.difZ]
  exact b.mono (by unfold p; rarith)

omit [GenericTheory] in
theorem split_dif (d) : difZ f x d =
    difZ f x (d.1,0) + (wind x.1).m *ᵥ difZ (g x.1).Z x.2 d.2 := by
  rw [← h.coord hf, ← hf.difZ_dir_add]
  simp

theorem fwd {d} (hd : Price 0 d) : Price (-q) (difZ f x d) := by
  rw [h.split_dif hf]
  exact (h.sky hf hd.fst).add (((wind_m x.1).mulVec
    (h.fast _ hd.snd)).mono (zero_add _).symm.le)

theorem inv [ShaftAPI] {d : Site} (hd : Price 0 d.1) (p : Price 0 (difZ f x d)) :
    Price (-(5*q)) d.2 := by
  have a := (p.mono (neg_nonpos.mpr h.nonneg)).sub (h.sky hf hd)
  rw [h.split_dif hf d, add_sub_cancel_left] at a
  have m : Price 0 ((wind x.1).m)ᵀ :=
    price_matrix_iff.mpr fun i j => price_matrix_iff.mp (wind_m _) j i
  have t := m.mulVec a
  rw [Matrix.mulVec_mulVec, (wind _).orth, Matrix.one_mulVec, zero_add] at t
  exact h.solve t

end Airy

/-- Sharpness after changing clocks. -/
theorem Clock.Law.sharp [ShootAPI] [GenericTheory] [ShaftAPI] {c : Clock} {p b η : ℝ}
    {r : Sky → Chart K} (L : c.Law p) (B : Bare p b r)
    (A : ∀ x, 0 < lamp (c.chart ∘ r) x →
      ∃ q g, 5*q ≤ η ∧ Airy q (pos (c.chart ∘ r)) g x) :
    Sharp η (c.chart ∘ r) where
  fwd {x} hx d hd := by
    obtain ⟨_,_,le,h⟩ := A x hx
    exact (h.fwd ⟨_,(L.wide_pos B).hol _⟩ hd).mono (by rarith [le,h.nonneg])
  inv {x} hx _ hd hz := by
    obtain ⟨_,_,le,h⟩ := A x hx
    exact (h.inv ⟨_,(L.wide_pos B).hol _⟩ hd hz).mono (neg_le_neg le)

end

/-!
## Existence of a bounded-displacement clock

Integrate an elementary bump to clip the old affine parameter, and
invert the resulting small perturbation by the weak fixed point
theorem. In particular this construction needs **no** conditioning
for the spindle rate at the sharp price. The reserve pays the
cost of changing clock. On the illuminated set the new clock is
exactly linear.
-/

section

variable [Zoom]

def bump (s : K) := (5-s).smoothTransition * (5+s).smoothTransition

def clip (t : K) := integralZ (boxZ 0 t) bump

open ZoomCalc.K.smoothTransition

theorem bump_sm {U} : LiftsOn bump U :=
  ((LiftsOn.const 5).sub .id).smoothTransition.mul
    ((LiftsOn.const 5).add .id).smoothTransition

theorem hol_bump [ElemTheory] (s : K) : Hol bump (disc 0 s) := by
  apply Hol.mul
  · apply (hol_smoothTransition (5-s)).comp ((Hol.const 5).sub .id)
    intro t ht
    rw [mem_disc, sub_sub_sub_cancel_left]
    exact (mem_disc.mp ht).sub_symm
  · apply (hol_smoothTransition (5+s)).comp ((Hol.const 5).add .id)
    intro t ht
    rwa [mem_disc, add_sub_add_left_eq_sub, ← mem_disc]

theorem bump_abs (t) : |bump t| ≤ 1 := by
  rw [bump, abs_of_nonneg (mul_nonneg (nonneg _) (nonneg _))]
  exact (mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _)

theorem clip_eq {t} (ht : |t| ≤ 4) : clip t = t := by
  have e : Set.EqOn bump (fun _ => 1) (boxZ 0 t).set := by
    rw [boxZ_set_k]
    intro s hs
    have h : s ∈ Set.Icc (-4) 4 :=
      Set.uIcc_subset_Icc ⟨by karith, by karith⟩ (abs_le.mp ht) hs
    rw [bump, one_of_one_le (by karith [h.2]), one_of_one_le (by karith [h.1]), mul_one]
  rw [clip, integralZ_congr e, integralZ_const, boxZ_mass_k, sub_zero, smul_eq_mul, mul_one]

private theorem box_row (s x : K) : Cart.boxMap 0 s x = s * x := by
  change 0 + (s - 0) * x = _
  rw [zero_add, sub_zero]

variable [IntegrationTheory]

theorem width_clip [ElemTheory] : UniformZ 0 clip where
  lifts :=
    liftsOn_boxZ (.const 0) .id (LiftsOn.id.snd.post bump_sm)
  hol t := by
    intro f hf hw
    refine arc_boxZ (f := fun _ => bump) (.const 0) hf (fun _ _ => bump_sm) ?_
    intro x hx
    rw [unitZ_set_k] at hx
    have px := Price.one.of_le hx.1 hx.2
    simp only [box_row]
    refine hol_bump (t*x) (hf.mul (.const x)) ?_
    intro s hs
    rw [mem_disc,← sub_mul]
    exact ((mem_disc.mp (hw hs)).mul_price px).mono (zero_add _).symm.le

theorem clip_slope (t s) : clip t - clip s = integralZ (boxZ s t) bump :=
  sub_eq_of_eq_add' (boxZ_add_k bump_sm).symm

variable [GenericTheory]

theorem bump_mass (t s : K) : |integralZ (boxZ s t) bump| ≤ |t - s| := by
  have h := size_integralZ_le (μ := boxZ s t) bump_sm (fun x _ => by rw [Cart.size_k]; exact bump_abs x)
  rwa [Cart.size_k, boxZ_mass_k, mul_one] at h

theorem clip_lip (t s) : |clip t - clip s| ≤ |t - s| := by
  rw [clip_slope]; exact bump_mass _ _

theorem clip_raw (t) : |clip t| ≤ |t| :=
  (bump_mass _ _).trans (by rw [sub_zero])

theorem clip_bound (t) : |clip t| ≤ 5 := by
  have off (a) (ha : |a| ≤ 5) (h : ∀ s ∈ Set.uIcc a t, bump s = 0) : |clip t| ≤ 5 := by
    rw [show clip t = clip a by
      rw [← sub_eq_zero, clip_slope]
      rw [← boxZ_set_k] at h
      exact (integralZ_congr (g := fun _ => 0) h).trans (integralZ_zero _)]
    exact (clip_raw _).trans ha
  rcases le_total 5 t with p|p
  · refine off 5 ((abs_of_nonneg (by karith)).le) ?_
    rw [Set.uIcc_of_le p]
    intro s hs
    rw [bump, zero_of_nonpos (by karith [hs.1]), zero_mul]
  rcases le_total t (-5) with n|n
  · refine off (-5) (by rw [abs_neg, abs_of_nonneg (by karith)]) ?_
    rw [Set.uIcc_of_ge n]
    intro s hs
    rw [bump, zero_of_nonpos (a := 5+s) (by karith [hs.2]), mul_zero]
  exact (clip_raw _).trans (abs_le.mpr ⟨n,p⟩)

theorem clip_price (t) : Price 0 (clip t) :=
  (show Price 0 (5 : K) by zprice []).of_abs_le
    ((clip_bound t).trans (le_abs_self _))

end

section
variable [Zoom]

theorem Joint.time [ArcTheory] {p : ℝ} {f : K × K → K}
    (hp : 0 ≤ p) (h : UniformZ p f) (cheap : ∀ x, Price 0 (f x - x.2)) :
    Joint p f where
  toUniformZ := h
  nonneg := hp
  rate x v hv := by
    have a := (h.hol x).sub Hol.id.snd
    have b := a.price_difZ_disc (fun y _ => cheap y) mem_disc_self hv
    have e := (show HolAt f x from ⟨_,h.hol x⟩).hasDifZ v
    rw [(e.sub HasDifZ.id.snd).difZ] at b
    rw [← sub_add_cancel (difZ f x v) v.2]
    exact (b.mono (by rarith)).add (hv.snd.mono (neg_nonpos.mpr hp))

structure Tune (p : ℝ) (μ : K → K) : Prop where
  width : UniformZ p μ
  nonneg : 0 ≤ p
  close (x) : |μ x - 1| ≤ 1 / 2

def send (μ : K → K) (z : K × K) := z.2 + (μ z.1 - 1) * clip z.2

def step (μ : K → K) (z : K × K) (s : K) := z.2 - (μ z.1 - 1) * clip s

theorem send_center {μ : K → K} (x) {t} (ht : |t| ≤ 4) :
    send μ (x,t) = μ x * t := by rw [send, clip_eq ht]; karith

theorem fixed_iff {μ : K → K} {z s} :
    step μ z s = s ↔ send μ (z.1,s) = z.2 :=
  sub_eq_iff_eq_add.trans eq_comm

namespace Tune
variable {p : ℝ} {μ : K → K} (h : Tune p μ)
include h

theorem price (x) : Price 0 (μ x - 1) :=
  Price.one.of_abs_le ((h.close _).trans (by rw [abs_one]; karith))

theorem near [ArcTheory] {x y} (hp : High p (y-x)) : High 0 (μ y - μ x) := by
  have b := ((h.width.hol x).sub (Hol.const 1)).high_sub_disc
    (fun y _ => h.price y) (mem_disc.mpr hp) mem_disc_self hp
  rwa [sub_sub_sub_cancel_right, add_sub_cancel_right] at b

theorem holμ (z : K × K) :
    Hol (fun w => μ w.1 - 1) (disc p z) :=
  ((h.width.hol _).comp Hol.id.fst (fun _ hw =>
    mem_disc.mpr (mem_disc.mp hw).fst)).sub (.const 1)

variable [IntegrationTheory] [GenericTheory]

theorem drift (x t) : Price 0 ((μ x - 1) * clip t) :=
  (zero_add (0 : ℝ)) ▸ (h.price x).mul (clip_price _)

theorem contraction (x t s) :
    |(μ x - 1) * clip t - (μ x - 1) * clip s| ≤ 1/2 * |t-s| := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (h.close _) (clip_lip ..) (abs_nonneg _) (by karith)

theorem strict (x) : StrictMono (fun t => send μ (x,t)) := by
  intro s t a
  have e := h.contraction x t s
  rw [abs_of_pos (sub_pos.mpr a), abs_le] at e
  simp only [send]
  karith [a,e.1]

theorem cross [ArcTheory] {z w s} (he : step μ z s = s) (hw : w ∈ disc p z) :
    step μ w s ∈ disc 0 s := by
  rw [mem_disc]
  suffices High 0 (step μ w s - step μ z s) by rwa [he] at this
  rw [step, step, sub_sub_sub_comm, ← sub_mul, sub_sub_sub_cancel_right]
  have a := mem_disc.mp hw
  exact (a.snd.mono h.nonneg).sub
    (((h.near a.fst).mul_price (clip_price s)).mono (zero_add _).symm.le)

variable [ElemTheory]

theorem forward [ArcTheory] : Joint p (send μ) := by
  apply Joint.time h.nonneg
  · exact {
      lifts := LiftsOn.id.snd.add
        (((LiftsOn.id.fst.post h.width.lifts).sub (.const 1)).mul
          (LiftsOn.id.snd.post width_clip.lifts))
      hol := fun z => Hol.id.snd.add ((h.holμ z).mul
        ((width_clip.hol _).comp Hol.id.snd (fun _ hw =>
          mem_disc.mpr ((mem_disc.mp hw).snd.mono h.nonneg)))) }
  · intro z
    rw [send, add_sub_cancel_left]
    exact h.drift ..

omit [GenericTheory] in
theorem step_lift {S} : LiftsOn (Function.uncurry (step μ)) S :=
  LiftsOn.id.fst.snd.sub
    (((LiftsOn.id.fst.fst.post h.width.lifts).sub (.const 1)).mul
      (LiftsOn.id.snd.post width_clip.lifts))

omit [GenericTheory] in
theorem step_hol (z s) :
    Hol (Function.uncurry (step μ))
      {w | w.1 ∈ disc p z ∧ w.2 ∈ disc 0 s} :=
  Hol.id.fst.snd.sub (((h.holμ z).comp Hol.id.fst fun _ hw => hw.1).mul
    ((width_clip.hol s).comp Hol.id.snd fun _ hw => hw.2))

theorem weak {z s r} (e : step μ z s ∈ disc r s) : WeakDisc r (step μ z) s := by
  refine WeakDisc.of_real ?_ (d := 1/2) ?_ (by rarith) (by rarith) e
  · exact ((LiftsOn.const z).pair .id).post h.step_lift
  · intro t _ v _
    rw [Cart.size_k,Cart.size_k,map_div₀,map_one,map_ofNat,
      step,step,sub_sub_sub_cancel_left, abs_sub_comm]
    exact h.contraction ..

theorem coarse (z) : WeakDisc (-1) (step μ z) z.2 := by
  refine h.weak (mem_disc.mpr ?_)
  rw [step, sub_right_comm, sub_self, zero_sub]
  exact (h.drift ..).neg.high (by rarith)

end Tune

def calibrated (μ : K → K) : Clock where
  fwd := send μ
  rev z := fixedZ (step μ z) (disc (-1) z.2)

namespace Tune

variable {p : ℝ} {μ : K → K} (h : Tune p μ)
  [IntegrationTheory] [GenericTheory] [ElemTheory]
include h

theorem fixed (z) : step μ z ((calibrated μ).rev z) = (calibrated μ).rev z :=
  (h.coarse z).fixed

theorem right (z) : send μ (z.1,(calibrated μ).rev z) = z.2 :=
  fixed_iff.mp (h.fixed z)

theorem left (x s) : (calibrated μ).rev (x, send μ (x,s)) = s :=
  (h.strict x).injective (h.right (x,_))

theorem mono (x) : StrictMono (fun t => (calibrated μ).rev (x,t)) :=
  fun {s t} hs => (h.strict x).lt_iff_lt.mp
    ((h.right (x,s)).trans_lt (hs.trans_eq (h.right (x,t)).symm))

variable [ArcTheory]

theorem reverse : Joint p (calibrated μ).rev := by
  refine Joint.time h.nonneg ⟨?_,?_⟩ ?_
  · exact WeakDisc.lifts_fixedZ (r := fun _ => -1) (fun z _ => h.coarse z)
      LiftsOn.id.snd h.step_lift
  · intro z
    let s := (calibrated μ).rev z
    have w : ∀ y ∈ disc p z, WeakDisc 0 (step μ y) s :=
      fun y hy => h.weak (h.cross (h.fixed z) hy)
    apply (WeakDisc.hol_fixedZ (u := fun _ => s) w (.const s) (h.step_hol z s)).congr
    intro y hy
    exact (h.strict y.1).injective ((fixed_iff.mp (w y hy).fixed).trans (h.right y).symm)
  · intro z
    rw [← h.fixed z, step, sub_right_comm, sub_self, zero_sub]
    exact (h.drift ..).neg

theorem law : (calibrated μ).Law p where
  fwd := h.forward
  rev := h.reverse
  undo := h.left
  redo x t := h.right (x,t)
  mono := h.mono

end Tune

theorem exact_time (μ : K → K) (z : Coord K) (hz : |z.2| ≤ 4) :
    ((calibrated μ).next z).2 = μ (pitch z) * z.2 :=
  send_center _ hz

end

/-!
## Glider conditioning token

Apply the re-clocking device to the glider wings.
Old lit events, and even tag supports, satisfy strict frame
control. The stationary camera identifies duplicates. After
the time change, flight estimates in the actual geometry
give sharp joint conditioning on lit events.
-/

open Geod T.Glide Silo Stage
open ZoomCalc.Cart (size)

theorem slot_le [Request] [Design] [Block] {a b : ℚ}
    (ha : Slot.Valid a := by decide) (hb : Slot.Valid b := by decide)
    (h : a < b := by decide) : s a ≤ s b :=
  (Slot.lt_step _).le.trans (s_step ha hb h)

/-- Abstract the geometric data and the costume from the construction
to make the argument a bit more transparent. -/
structure Venue [Zoom] where
  h : Hall K
  dw : ℝ
  m : Model
  w : ℝ
  F : K → K
  c : Costume K
  band : K → K4 → K

namespace Venue
variable [Request] [Design] [Forecast] [Block]
variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [Zoom]
variable (V : Venue)

abbrev f (e : Bool) := V.c.half e

def rule := Passport.ruling V.c.sky.stave

abbrev charts (e : Bool) (v : Sky) := (V.rule e v).chart
abbrev warps (e : Bool) (v : Sky) := (V.rule e v).warp

def x (t : K) := V.h.ann.x (-t)
def μ (t : K) := V.F (V.x t)
def clk := calibrated V.μ

def table := Table.of V.h V.m
def ray (e : Bool) (v : K) := V.table.unit V.h e (V.c.nom v)
def view := V.table.view V.h V.m

/-- Width for clock change. -/
def p := V.c.gear.b / 4
/-- Cheap rate for unit shots. -/
def q := V.dw * s 603

structure Plays : Prop where
  flight : Station V.h V.dw FlightTheory.threshold
  camera : Station V.h V.dw Cinema.threshold
  reel (v) : Reel V.h V.dw V.w (V.c.nom v)
  near (v v') : Neighbor V.h (V.c.nom v) (V.c.nom v')
    (V.h.d ^ s 649 * min 1 |v' - v|)
  width : UniformZ (bid V.c.gear / 10^10) V.F
  freq (x) : V.F x ∈ Set.Icc 0.99 1.01
  ink (e v z) : 0 < (V.f e v).ink z →
    let y := scaleTime V.h V.F z
    |y.2| ≤ range V.h V.m ∧ (V.view e y).Good V.h ∧
      (V.f e v).win.pos z = (V.ray e v).Z y
  fit : V.c.Fit V.band
  dressed : V.c.Dressed V.band
  rate : 10^100 * (V.dw * s 650) < V.c.gear.η

namespace Plays
variable {V} (H : V.Plays)
include H

/-! ### Some scales -/

theorem d : 0 < V.h.d ∧ V.h.d ≤ 1 ∧ 0 ≤ V.dw ∧ ExactPrice V.dw V.h.d := by
  obtain ⟨mag, _, _, h, hd, _⟩ := H.flight.data
  rw [← hd]
  exact ⟨h.pos _, (h.anti zero_lt_one).le.trans_eq h.zero, h.weight,
    by simpa only [mul_one] using h.exactPrice 1⟩

theorem dpow (n : ℕ) : V.h.d ^ n ≤ 1 := pow_le_one₀ H.d.1.le H.d.2.1

theorem dw : 0 ≤ V.dw := H.d.2.2.1

theorem q₀ : 0 ≤ V.q := mul_nonneg H.dw (Nat.cast_nonneg _)

theorem cheap : Low V.q (V.h.d ^ s 603) := by
  unfold q
  rw [mul_comm]
  exact (H.d.2.2.2.pow _).low

theorem valid : V.c.gear.Valid := (H.dressed.entry.stave.legal 0).valid

theorem b₀ : 0 ≤ V.c.gear.b := H.valid.η_nonneg.trans H.valid.η_le

theorem five : 5 * V.q ≤ V.c.gear.η := by
  have : V.q ≤ V.dw * s 650 :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr slot_le) H.dw
  rarith [this,H.rate,H.q₀]

theorem qp : V.q ≤ V.p := by
  unfold p
  rarith [H.q₀,H.five,H.valid.η_le]

theorem p₀ : 0 ≤ V.p := H.q₀.trans H.qp

theorem room : 3 * V.p ≤ V.c.gear.b := by
  unfold p
  rarith [H.b₀]

theorem regular : V.h.ann.Regular V.p := by
  obtain ⟨_, _, _, _, _, _, hw, he⟩ := H.flight.data
  have : V.dw * s 602 ≤ V.q :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr slot_le) H.dw
  exact he.regular.mono (hw.trans (this.trans H.qp))

theorem span {v : View} (hv : v.Good V.h) : v.Span V.h :=
  ⟨hv.1,(mul_pos (by karith) (pow_pos H.d.1 _)).trans_le hv.2⟩

theorem base {e z} (hz : (V.view e z).Good V.h) : Base V.h z.1 := by
  have ht : 0 < tip V.h := pow_pos H.d.1 _
  exact hz.1.trans (by karith [ht])

theorem short (m : Model) : range V.h m ≤ 2 := by
  cases m
  case right => simp only [range]; karith [H.regular.offR.2]
  case left => simp only [range]; karith [H.regular.offL.2]
  case long =>
    have : (K.pi : K) ≤ 4 := by
      simpa only [K.pi,map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
    simp only [range]
    karith [this]

theorem pdag : Price 0 V.h.ann.pdag := by
  have r := H.regular
  have l : V.h.ann.quiet ≤ 1 := by
    karith [r.quiet_small,r.near_small,r.wide_small]
  have g := Price.one.of_abs_le (r.pdag.trans
    (show V.h.ann.quiet / 8 ≤ |1| from by rw [abs_one]; karith [l]))
  simpa only [sub_add_cancel] using g.add r.p₀

theorem pitch_price {l} (hl : Base V.h l) : Price (-V.p) (l 2) := by
  have r := H.regular
  have g : Price 0 (level V.h.ann l) := by
    have s : tip V.h ≤ 1 := H.dpow _
    exact (Price.ofNat 5).of_abs_le (hl.trans ((by karith [s] :
      5 * tip V.h ≤ 5).trans (le_abs_self _)))
  have t := ((r.a.inv.mul g).mono (add_zero _).ge).add
    (H.pdag.mono (neg_nonpos.mpr H.p₀))
  unfold level Ann.x at t
  rw [inv_mul_cancel_left₀ r.a.pos.ne', sub_add_cancel] at t
  simpa only [neg_neg] using t.neg

/-! ### The time change -/

theorem x_width (t : K) :
    Set.MapsTo V.x (disc V.p t) (disc V.p (V.x t)) := by
  have a : Price 0 V.h.ann.a :=
    Price.one.of_le H.regular.a.pos.le H.regular.a_le
  intro u hu
  rw [mem_disc,x,x,Ann.x,Ann.x,← mul_sub,
    sub_sub_sub_cancel_right,neg_sub_neg,← neg_sub]
  exact (a.mul_high (mem_disc.mp hu).neg).mono (zero_add _).ge

theorem μ_bounds (t) : 0.99 ≤ V.μ t ∧ V.μ t ≤ 1.01 := H.freq _

theorem tune : Tune V.p V.μ where
  nonneg := H.p₀
  close t := abs_le.mpr ⟨by karith [(H.μ_bounds t).1], by karith [(H.μ_bounds t).2]⟩
  width := by
    have w : UniformZ V.p V.F := widen H.width (by unfold bid p; rarith [H.b₀])
    refine ⟨?_, fun t => (w.hol _).comp ?_ (H.x_width t)⟩
    · exact ((LiftsOn.const _).mul (LiftsOn.id.neg.sub (.const _))).post w.lifts
    · exact (Hol.const _).mul (Hol.id.neg.sub (.const _))

theorem law [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] :
    V.clk.Law V.p :=
  H.tune.law

variable {e : Bool} {v : K} {z : Coord K}

theorem scaled (hz : 0 < (V.f e v).ink z) :
    |V.μ (pitch z) * z.2| ≤ 2 :=
  (H.ink _ _ _ hz).1.trans (H.short _)

theorem short_z (hz : 0 < (V.f e v).ink z) : |z.2| ≤ 4 := by
  have t : 0.99 * |z.2| ≤ 2 :=
    calc
      _ ≤ |V.μ (pitch z)| * |z.2| := mul_le_mul_of_nonneg_right
        ((H.μ_bounds _).1.trans (le_abs_self _)) (abs_nonneg _)
      _ ≤ _ := by rw [← abs_mul]; exact H.scaled hz
  karith [t]

theorem record (hz : 0 < (V.f e v).ink z) :
    let y := V.clk.next z
    |y.2| ≤ 2 ∧ (V.view e y).Good V.h ∧
      (V.f e v).win.pos z = (V.ray e v).Z y := by
  have : V.clk.next z = scaleTime V.h V.F z :=
    Prod.ext rfl (exact_time _ _ (H.short_z hz))
  rw [this]
  exact ⟨H.scaled hz, (H.ink _ _ _ hz).2⟩

theorem groom (e v) : (V.f e v).Groom V.c.gear := (H.fit.broad e).groom v

theorem one (hz : 0 < (V.f e v).light z) : (V.f e v).ink z = 1 :=
  (H.groom _ _).aperture.extend hz

theorem lit (hz : 0 < (V.f e v).light z) : 0 < (V.f e v).ink z :=
  (H.one hz).symm ▸ zero_lt_one

/-! ### The original charts -/

theorem deck {z'} (hz : 0 < (V.f e v).light z) (hz' : 0 < (V.f e v).light z')
    (h : (V.f e v).win.pos z = (V.f e v).win.pos z') : pitch z = pitch z' := by
  obtain ⟨_,g,t⟩ := H.record (H.lit hz)
  obtain ⟨_,g',t'⟩ := H.record (H.lit hz')
  have S := Cinema.plays H.camera
  have r := H.reel v
  have k : (V.view e (V.clk.next z)).cart V.h.ann =
      (V.view e (V.clk.next z')).cart V.h.ann :=
    (S.projects r).left.injective <|
      (S.shadow r V.m e _ g).trans <|
        (t.symm.trans (h.trans t')).trans (S.shadow r V.m e _ g').symm
  exact (((S.circuit r V.m e).deck (H.span g) (H.span g')).mp k).1

theorem same {i z'} (h : (V.charts e i).Same z z') : pitch z = pitch z' := by
  apply H.deck (v := i 2) (e := e) h.left h.right
  have : Function.LeftInverse (wind i).symm.pos (wind i).pos :=
    (wind i).pos_symm_pos
  exact this.injective h.pos

theorem tag_price (hz : (V.f e v).win.Tagged z) :
    Price (-V.p) (pitch z,z.2) := by
  have t : 0 < (V.f e v).ink z := by rw [(H.groom _ _).check (.inr hz)]; exact zero_lt_one
  exact (H.pitch_price (H.base (H.record t).2.1)).pair
    (((Price.ofNat 4).of_abs_le ((H.short_z t).trans (le_abs_self _))).mono
      (neg_nonpos.mpr H.p₀))

theorem back_price (e j) (x : Sky × K4) :
    Price (-V.p) (pitch (back (V.charts e) j x), (back (V.charts e) j x).2) := by
  by_cases h : back (V.charts e) j x = 0
  · rw [h]
    exact Price.zero (A := K × K)
  · obtain ⟨z,r,hz,_,hr,k⟩ := ((H.dressed.snap x.1).window e).support_eq
      (j := j) (x := x.2) h
    rw [show back (V.charts e) j x = r • z from k]
    have g := H.tag_price (v := x.1 2) (e := e) hz
    exact ((Price.one.of_le hr.1 hr.2).smul g).mono (zero_add _).ge

theorem bare [Hammock.Theory] (e) : Bare V.p V.c.gear.b (V.charts e) := by
  have hc : V.c.h ≤ V.p ∧ 10^4 * V.c.h ≤ V.p := by
    rw [H.fit.fee]
    unfold cleared p
    constructor <;> rarith [H.b₀]
  have old := (H.dressed.entry.stave.wing e).chart
  have esc := H.dressed.entry.escort e
  exact {
    legal := old.legal
    width_pos := widen esc.window.pos hc.1
    width_lamp := widen esc.light hc.1
    width_back := fun j => widen ((Hammock.valid.window esc.window).back j) hc.2
    width_pad := old.pad
    width_share := old.share
    price := H.back_price e
    pitch_eq := fun _ => H.same }

/-! ### The unit speed shots -/

theorem fare : 0 ≤ Fly.fare V.dw ∧ Fly.fare V.dw ≤ V.w := by
  have h : 0 ≤ Fly.fare V.dw := mul_nonneg H.dw (Nat.cast_nonneg _)
  exact ⟨h, by rarith [h,(H.reel 0).fare]⟩

theorem op : Operates V.h V.dw V.m V.table :=
  FlightTheory.operates H.flight V.m

variable {y : Coord K} (hy : Base V.h y.1) (hs : |y.2| ≤ 2)

section
include hy hs

theorem shoots (e v) : Shoots V.h V.table e (V.c.nom v) 1 V.w y := by
  have h : 0 ≤ V.w / 10 := by rarith [H.fare.1,H.fare.2]
  exact H.op.shoot e {
    fare := (H.reel v).fare
    base := hy
    time := hs.trans (by karith)
    air := (H.reel v).toAir
    smooth := FairZ.const h (Price.one.mono (neg_nonpos.mpr h))
    norm := show (1 : K) ∈ _ from ⟨by karith, by karith⟩ }

theorem jac (e v) : Low V.q ((V.ray e v).jac y).det := by
  have j := (H.shoots hy hs e v).jac.1
  rw [one_div,toll,inv_inv] at j
  exact H.cheap.of_abs_le (by rw [abs_of_pos (pow_pos H.d.1 _)]; exact j)

variable [GenericTheory]

theorem speed (e v u) (hu : size u ≤ 1) :
    Price (-V.q) (difZ (V.ray e v).ride y u) :=
  Cart.price_size.mp (H.cheap.inv.of_le (Cart.size_nonneg _)
    ((H.op.cruise e (H.reel v).toAir H.fare.2 hy (hs.trans (by karith))).speed _ hu))

theorem sway (e) {v v' p} (hp : Price p (v - v')) :
    Price (p - V.q) ((V.ray e v).Z y - (V.ray e v').Z y) := by
  let ε := V.h.d ^ s 649 * min 1 |v' - v|
  have n : Neighbor V.h (V.c.nom v) (V.c.nom v') ε := H.near v v'
  have little : ε ≤ V.h.d ^ s 645 :=
    (mul_le_of_le_one_right (pow_nonneg H.d.1.le _) (min_le_left ..)).trans
      (pow_le_pow_of_le_one H.d.1.le H.d.2.1 slot_le)
  have b : size ((V.ray e v).ride y - (V.ray e v').ride y) ≤ toll V.h * ε :=
    H.op.compare e (H.reel v).toAir (H.reel v').toAir H.fare.2 n little
      hy (hs.trans (by karith))
  have pe : Price p ε := hp.abs.of_le n.1
    ((mul_le_of_le_one_left (le_min zero_le_one (abs_nonneg _)) (H.dpow _)).trans
      ((min_le_right ..).trans_eq (abs_sub_comm ..)))
  have pt : Price (p - V.q) (toll V.h * ε) :=
    (H.cheap.inv.mul pe).mono (by rarith)
  exact (Cart.price_size.mp (pt.of_le (Cart.size_nonneg _) b)).fst

end

/-! ### Reading the new chart -/

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]

theorem read (hy : 0 < (V.f e v).light (V.clk.prev y)) :
    Base V.h y.1 ∧ |y.2| ≤ 2 ∧ Price 0 (Fin.tail ((V.ray e v).Z y)) ∧
      (V.f e v).win.pos (V.clk.prev y) = (V.ray e v).Z y := by
  obtain ⟨b,g,t⟩ := H.record (H.lit hy)
  rw [H.law.next_prev] at b g t
  refine ⟨H.base g,b,?_,t⟩
  have bright : Stave.Bright ((V.f e v).ink (V.clk.prev y)) := by
    rw [H.one hy]
    exact ⟨1,zero_lt_one,(map_one _).le⟩
  rw [← t, (H.groom e v).pos bright]
  exact ((H.groom e v).seat bright).space

variable [Hammock.Theory]

theorem airy {x} (hx : 0 < lamp (V.clk.chart ∘ V.charts e) x) :
    Airy V.q (pos (V.clk.chart ∘ V.charts e)) (fun i => V.ray e (i 2)) x := by
  obtain ⟨b,s,g,-⟩ := H.read (e := e) (v := x.1 2) (y := x.2) hx
  refine ⟨H.q₀, ?_, g, ⟨_,_,(H.shoots b s e _).ready⟩,
    H.jac b s e _, H.speed b s e _, fun _ _ h => H.sway b s e (h.apply 2)⟩
  exact (near_pos ⟨_,(H.law.wide_lamp (H.bare e)).hol _⟩ hx).mono fun z hz =>
    congrArg (wind z.1).pos (H.read (e := e) hz).2.2.2

variable [ShootAPI] [ShaftAPI]

theorem sharp (e) : Sharp V.c.gear.η (V.clk.chart ∘ V.charts e) :=
  H.law.sharp (H.bare e) (fun _ hx => ⟨_,_,H.five,H.airy hx⟩)

/-- With existing warp reserve, we now have a conditioning token.
This will be used with the breeze cost in the wardrobe layer. -/
theorem token {t : Toll} (hb : t.charge = V.c.gear.b) (hr : t.η = V.c.gear.η)
    (e) (hw : Warp.Quality (V.c.gear.b/2) V.c.gear.cost (V.charts e) (V.warps e)) :
    Passport.Token t (Passport.ruling (Passport.stave V.c.stave) e) := by
  rw [← H.dressed.stave]
  unfold Passport.Token Toll.Token
  rw [hb,hr]
  exact ⟨fun _ v => V.clk.rule (V.rule e v),
    ⟨rfl,fun _ _ => H.law.replace _⟩,
    le_rfl,H.b₀,H.valid.η_nonneg,H.b₀,
    (fun _ => H.law.chart (H.bare e) H.room (H.sharp e)),
    (fun _ => H.law.warp H.room H.valid.cost_le hw)⟩

end Plays
end Venue

/-! ### Putting this into the relay -/

variable [Request] [Design] [Forecast] [PiecerAll]
variable [Block] [Aperture] [Vista] [Bell] [Rider]
variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [Spindle] [Show] [Fit] [Cellar] [Shuttle] [Lining]
variable [Cash] [Slide] [Ember] [WardrobePlus]
variable [Hammock.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
variable [Geod.Theory]

public theorem adjustment : Adjustment := by
  constructor
  intro _ _ _ _ p s₀ a t hp hs hr ha e
  -- Expense and wardrobe.
  have room := ha.roomy
  rw [hr] at room
  have means : Means s₀.b.slip s₀.w a.crop Role.fly.rank t :=
    (Cash.audit hp hs).means (.inl (ha.eq ▸ room))
  have fit := (Lining.runs hp hs hr ha).fit
  have paid := Ember.paid hp hs ha.pays
  have hw := WardrobePlus.boost fit paid (by
    have fee := means.fee.resolve_right (fun k => (by decide : ¬ 6 ≤ Role.fly.rank) k.1)
    have g : 0 ≤ t.cap := paid.valid.cap_nonneg
    change 100 * (t.cap + t.η + t.fee + t.fee) ≤ t.charge
    rarith [g, fee, means.cap_fee, means.cap_charge]) e

  -- Spindle guarantees; in particular, retiming on the ink.
  have loaded : Loaded a s₀ := by
    refine ⟨ha.eq, hr, ?_⟩
    rw [← Show.colors, ← Fit.eq, ← hr]
    exact ha.plays
  have spun := Shuttle.pencils hp hs loaded
  obtain ⟨_,scene⟩ := Lining.scene hp
  have lit := scene.lit (ha.valid hs) hr

  -- Palace for our whole venue.
  have screens := Cellar.screens hp
  have palace : Palace a.b.hall Calendar.dw := by
    rw [ha.eq,hs.hall]
    exact screens.palace

  let V : Venue := {
    h := a.b.hall
    dw := Calendar.dw
    m := model a.color
    w := max (100 * fare Calendar.dw) s₀.w
    F := spindleGain a
    c := a.costume t
    band := a.band }
  suffices g : V.Plays from g.token (t := t) rfl rfl e hw
  refine {
    flight := palace.flight
    camera := palace.camera
    reel := ?_
    near := ?_
    width := (spun.spins room).width
    freq := spun.cut.range
    ink := ?_
    fit := fit
    dressed := Ember.dressed hp hs ha.pays
    rate := means.η }
  · intro v
    have r := (screens.film hs).reel v (le_max_left ..) (le_max_right ..)
    rw [← ha.eq] at r
    exact r
  · have n := (Slide.floe hp hs).neigh
    rw [← ha.eq] at n
    exact n
  · intro e v z hz
    obtain ⟨good,c,en,-⟩ := lit.ink e v hz
    rw [frame,Drum.frame,lit.gain] at good
    have ride := spun.cut.ride en e v
    rw [← lit.bare] at ride
    exact ⟨en.lap, good, ride⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Adjust.adjustment

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Adjust
