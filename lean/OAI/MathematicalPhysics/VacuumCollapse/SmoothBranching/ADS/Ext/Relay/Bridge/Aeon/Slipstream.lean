module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon.Breeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSeal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Following a thinner facet

Return-ride price estimates when cutting movement by a facet.
The cut splits off as a test on the labels (no dependence
on affine position). We do this with depth and width fields
on steps. The benefit of keeping the cut at label level is
the ability to use it to pull back arcs even when the reply
is anchored just at one pin.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped KArith

open Ultra ZoomCalc

open Silo Stage Lantern Room Room.Zones DSL Stave

open Wax
open Heel (Step)

variable [Zoom]

/-! ## Scalar marks -/

def ramp (r : ℝ) (x : K) :=
  K.smoothTransition (10 * (x - K.real r))

/-- Following a scalar even on paths not anchored at zero. -/
structure Glint (x : K) (f : K → K) : Prop where
  arc : Arc f
  close : ∀ t ∈ delta, High 0 (f t - x)

namespace Glint

lemma const (x : K) : Glint x (fun _ => x) := ⟨.const x,fun _ _ => by simp⟩

variable {x y : K} {f g : K → K}

lemma congr (h : Glint x f) (e : Set.EqOn f g delta) :
    Glint x g where
  arc := h.arc.congr e
  close _ t := e t ▸ h.close _ t

lemma sub (h : Glint x f) (k : Glint y g) :
    Glint (x-y) (fun t => f t - g t) where
  arc := h.arc.sub k.arc
  close t ht := by
    rw [sub_sub_sub_comm]
    exact (h.close t ht).sub (k.close t ht)

lemma scale (h : Glint x f) {c : K} (k : Price 0 c) :
    Glint (c*x) (fun t => c * f t) where
  arc := (Arc.const _).mul h.arc
  close t ht := by simpa only [mul_sub,zero_add] using k.mul_high (h.close t ht)

lemma lit (k : Bright x) : 0 < x := by
  obtain ⟨r,p,le⟩ := k
  refine lt_of_lt_of_le ?_ le
  simpa using K.real_strictMono p

lemma bright (h : Glint x f) (k : Bright x) {t} (ht : t ∈ delta) : Bright (f t) := by
  obtain ⟨r,p,le⟩ := k
  have hp := half_pos p
  refine ⟨_,hp,?_⟩
  have i := (abs_lt.mp (tiny (h.close _ ht) hp)).1
  rw [map_div₀,map_ofNat] at i ⊢
  karith [le,i]

lemma sig [ArcTheory] [GenericTheory] [ElemTheory] (h : Glint x f) :
    Glint x.smoothTransition (fun t => (f t).smoothTransition) where
  arc := hol_smoothTransition x h.arc (fun _ t => h.close _ t)
  close t ht := by
    have k := (hol_smoothTransition x).high_sub_disc
      (fun _ _ => Price.smoothTransition _) (h.close t ht) mem_disc_self (h.close t ht)
    simpa using k

end Glint

/-! ## Relative movement -/

def follows (d e d' : K) : Prop := High 0 ((d'-d)/(|d|+e))

structure Near (d e d' e' : K) : Prop where
  pos : 0 < e
  slow : High 0 ((e'-e) / e)
  depth : follows d e d'

namespace Near

variable {d e d' e' : K} (h : Near d e d' e')
include h

lemma high : High 0 ((d'-d)/(|d|+e)) := h.depth

lemma pos' : 0 < e' := by zprice +sign [h.pos,h.slow]

lemma ratio : ExactPrice 0 ((|d'|+e')/(|d|+e)) := by zprice +sign [h.pos,h.slow,h.high]

lemma pair {d''} (k : follows d e d'') : follows d' e' d'' := by
  unfold follows at *
  rw [← sub_sub_sub_cancel_right d'' d' d]
  zprice [h.ratio,h.high,k]

lemma score (k : Price 0 (d/e)) : High 0 (d'/e' - d/e) := by
  have a := h.pos.ne'
  have b := h.pos'.ne'
  rw [show d'/e' - d/e = ((d'-d)-d/e*(e'-e))/e' by field_simp; ring]
  zprice +sign [h.high,h.slow,h.pos,k]

lemma full (k : ¬ Price 0 (d/e)) (u : 0 < d/e) (r : ℝ) : K.real r < d'/e' := by
  zprice +sign [k,u,h.pos,h.slow,h.high]

end Near

lemma follows.refl (d e) : follows d e d := by simp [follows]

lemma Near.refl (d) {e} (h : 0 < e) : Near d e d e :=
  ⟨h,by simp,.refl ..⟩

lemma ramp_pos {x} (h : 0 < ramp 42 x) : 0 < x := by
  by_contra! k
  apply h.ne'
  apply K.smoothTransition.zero_of_nonpos
  rw [map_ofNat]
  karith [k]

lemma ramp_full {x} {r} (h : K.real (r+1) < x) : ramp r x = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [map_add,map_one] at h
  karith [h]

lemma ramp_glint [GenericTheory] [ArcTheory] [ElemTheory] {d e : K}
    (pos : 0 < d/e) {d' e' : K → K}
    (hd : Arc d') (he : Arc e')
    (h : ∀ t ∈ delta, Near d e (d' t) (e' t)) (r) :
    Glint (ramp r (d/e)) (fun t => ramp r (d' t / e' t)) := by
  have p := (h _ zero_mem_delta).pos
  by_cases k : Price 0 (d/e)
  · have g : Glint (d/e) (fun t => d' t / e' t) :=
      ⟨arc_ratio hd he p.ne' (fun _ ht => (h _ ht).slow),fun _ ht => (h _ ht).score k⟩
    exact ((g.sub (.const _)).scale (.ofNat _)).sig
  · rw [ramp_full ((Near.refl d p).full k pos _)]
    exact (Glint.const _).congr fun _ ht => (ramp_full ((h _ ht).full k pos _)).symm

/-! ## Label cut -/

structure Crest where
  D : Heel.Tag → K
  E : Heel.Tag → K

namespace Crest

variable (m : Crest)

abbrev d (a : Step) := m.D (Heel.tag a)
abbrev e (a : Step) := m.E (Heel.tag a)
abbrev follows (a a' : Step) := Aeon.follows (m.d a) (m.e a) (m.d a')
abbrev dye (a : Step) (r : ℝ) := ramp r (m.d a/m.e a)

open Drizzle (Profile Ruler)

variable (P : Profile) (n : Ruler)

def skid : Heel.Skid :=
  fun i j => P.skid n i j ∧ Aeon.follows (m.D i) (m.E i) (m.D j)

abbrev cloud := Heel.cloud P.grid (m.skid P n)

lemma mem {a a'} : a' ∈ m.cloud P n a ↔ P.run n a a' ∧ m.follows a a' :=
  ⟨fun ⟨⟨k,h⟩,u⟩ => ⟨⟨k,u⟩,h⟩,fun ⟨⟨k,u⟩,h⟩ => ⟨⟨k,h⟩,u⟩⟩

lemma sub {a} : m.cloud P n a ⊆ P.box n a := fun _ h => ((m.mem ..).mp h).1

structure Moist (a : Step) : Prop where
  pos : 0 < m.e a
  slow {b} : P.run n a b → High 0 ((m.e b - m.e a)/m.e a)
  depth : Hol m.d (P.box n a)
  width : Hol m.e (P.box n a)

namespace Moist
variable {m P n} {a : Step} (k : m.Moist P n a)
include k

lemma near {b} (h : b ∈ m.cloud P n a) : Near (m.d a) (m.e a) (m.d b) (m.e b) :=
  ⟨k.pos,k.slow (m.sub _ _ h),((m.mem ..).mp h).2⟩

lemma pair {b c} (h : b ∈ m.cloud P n a) (g : c ∈ m.cloud P n a) :
    c ∈ m.cloud P n b :=
  (m.mem ..).mpr
    ⟨(Profile.run.symm (m.sub _ _ h)).trans (m.sub _ _ g), (k.near h).pair (k.near g).depth⟩

lemma dye [GenericTheory] [ArcTheory] [ElemTheory] (pos : 0 < m.dye a 42)
    {x} (hx : Arc x) (in_cloud : Set.MapsTo x delta (m.cloud P n a)) (r) :
    Glint (m.dye a r) (fun t => m.dye (x t) r) :=
  have u := in_cloud.mono_right (m.sub P n)
  ramp_glint (ramp_pos pos) (k.depth hx u) (k.width hx u)
    (fun _ ht => k.near (in_cloud ht)) r

end Moist
end Crest

/-! ## Dial stamps -/

variable [Request] [Design] [Forecast] [Block]

def dial (b : Brochure) (a : Step) :=
  K.smoothTransition (0.5 + a.2.2 / b.hall.d ^ s 270.5)

lemma Season.dial_glint [GenericTheory] [ArcTheory] [ElemTheory]
    {dw : ℝ} {μ : K} {b : Brochure} (sd : Season dw μ b)
    {P : Drizzle.Profile} (h : Sharp dw μ b P) {n : Drizzle.Ruler} {a x}
    (hx : Arc x) (inside : Set.MapsTo x delta (P.box n a)) :
    Glint (dial b a) (fun t => dial b (x t)) := by
  apply Glint.sig
  constructor
  · simp_rw [div_eq_mul_inv]
    exact (Arc.const _).add (hx.snd.snd.mul (.const _))
  · intro t ht
    rw [add_sub_add_left_eq_sub, ← sub_div]
    exact (((inside ht).2.mono h.dial).div (sd.coins.d.pow _).low).mono (by ring_nf; exact le_rfl)

/-- The pattern seen on the steps' guards. -/
structure Marks (m : Crest) (b : Brochure) (f : K → Half K) (short : Bool)
    (a : Step) : Prop where
  ink : Bright ((f a.1).haze short a.2) → (f a.1).ink a.2 = 1
  haze : (f a.1).haze short a.2 = m.dye a 42
  mark : (f a.1).mark short a.2 = m.dye a 42.2
  light : (f a.1).light a.2 = m.dye a 42.4
  canvas : (f a.1).canvas a.2 = m.dye a 42.6
  shine : (f a.1).shine a.2.1 = m.dye a 43
  hinge : (f a.1).hinge a.2 = K.smoothTransition (5*dial b a - 2)
  plus : (f a.1).plus a.2 = 1 - K.smoothTransition (10*dial b a - 13/2)
  minus : (f a.1).minus a.2 = K.smoothTransition (10*dial b a - 5/2)

/-! ## Buying the ride -/

open Drizzle (Profile post)

def demand (s : Seal) (c : Coupon) (μ : K) : Profile :=
  if s == .roost then .wind (s.frame c) ⟨Wage.palm c.dw c.y.slip, μ⟩
  else .pace (s.frame c)

lemma demand_grid (s : Seal) (c : Coupon) (μ : K) :
    s.grid c μ = (demand s c μ).grid := by
  unfold Seal.grid demand; split <;> rfl

abbrev unit (b : Brochure) := ruler b.hall.s
abbrev spot [Tube] (i : Stick) (b : Brochure) (e : Bool) := post (pose i b e)
abbrev glow (f : K → Half K) (short : Bool) (a : Step) := Bright ((f a.1).haze short a.2)

open Zinc
variable [Tube] [Grain] [Iron]

section
variable (s : Seal) (c : Coupon) (μ : K) (X : Token) (d : Bool)
variable (i : Stick) (b : Brochure) (e : Bool) (short : Bool)
variable (f : K → Half K) (m : Crest)

structure Fountain (a : Step) : Prop where
  heat : Heated i b e a
  buy : Access i c.dw μ b (demand s c μ)
  moist : m.Moist (demand s c μ) (unit b e) a
  paints : ∀ w ∈ (demand s c μ).box (unit b e) a, Marks m b f short w
  free : ¬ s.exposed → ∀ w ∈ (demand s c μ).box (unit b e) a, m.follows a w
  depth : s.exposed → let x := spot i b e
    let r := reply c X (s.query (x a))
    ∀ w ∈ (demand s c μ).box (unit b e) a, r.D d (x w) = m.d w ∧ r.E d (x w) = m.e w

end

variable {s : Seal} {c : Coupon} {μ : K} {X : Token} {d : Bool}
variable {i : Stick} {b : Brochure} {e : Bool} {short : Bool}
variable {f : K → Half K} {m : Crest} {a : Step}
variable [GenericTheory] [Drizzle.Theory]

namespace Fountain
variable {r : Gear}
variable (day : LitDay i c.dw μ b) (F : Painted i c.dw b e r f)
variable (g : Fountain s c μ X d i b e short f m a)
include g day F

lemma ticket : Heel.Ticket (s.grid c μ) (m.skid (demand s c μ) (unit b e)) (charts f) a
      (s.goal c μ X d (Heel.pin (charts f) a)) := by
  let P := demand s c μ
  let x := spot i b e
  let n := unit b e
  have ctr : P.run n a a := .refl ..
  have pt {w} (hw : P.run n a w) :
      (charts f w.1).pos w.2 = pose i b e w :=
    F.pose_pos day (g.heat.box day.coins.s.ne_zero g.buy.sharp.valid hw)
  have p : Heel.pin (charts f) a = x a := Prod.ext rfl (pt ctr)
  have trust := day.trust g.heat g.buy
  rw [p, demand_grid]
  apply trust.ticket
  refine {
    near := by
      intro y h
      have k := h.1
      rw [demand_grid] at k
      exact k
    sub := m.sub ..
    self := (m.mem ..).mpr ⟨ctr,Aeon.follows.refl ..⟩
    pair := fun _ h _ k => g.moist.pair h k
    pos := fun _ h => pt (m.sub _ _ h)
    iff_mem := ?_ }
  intro w hw
  let l := reply c X (s.query (x a))
  change ((s.grid c μ).near (x a) (x w) ∧
    (s.exposed → follows (l.D d (x a)) (l.E d (x a)) (l.D d (x w)))) ↔
    w ∈ m.cloud P n a
  rw [demand_grid,and_iff_right (trust.toDrift.near hw),m.mem,and_iff_right hw]
  by_cases k : s.exposed
  · obtain ⟨d₀,e₀⟩ := g.depth k _ ctr
    rw [imp_iff_right k,d₀,e₀,(g.depth k _ hw).1]
  · exact iff_of_true (fun h => False.elim (k h)) (g.free k _ hw)

lemma arc [ArcTheory] [ElemTheory] (lit : glow f short a)
    {x : K → Step} (hx : Arc x)
    (inside : Set.MapsTo x delta (m.cloud (demand s c μ) (unit b e) a)) :
    Hazy r (fun t => f (x t).1) short (fun t => (x t).2) := by
  have br : Bright (m.dye a 42) :=
    (g.paints a (Drizzle.Profile.run.refl ..)).haze ▸ lit
  have dye := g.moist.dye (Glint.lit br) hx inside
  have box := inside.mono_right (m.sub ..)
  have mk {t} (ht : t ∈ delta) := g.paints _ (box ht)
  have haze : Glint (m.dye a 42)
      (fun t => (f (x t).1).haze short (x t).2) :=
    (dye 42).congr fun _ ht => (mk ht).haze.symm
  have ink (t) (ht : t ∈ delta) : 9/10 ≤ (f (x t).1).ink (x t).2 := by
    rw [(mk ht).ink (haze.bright br ht)]
    norm_num
  have dial := day.toSeason.dial_glint g.buy.sharp hx box
  obtain ⟨M,ne,mesh⟩ := F.mesh
  refine {
    toAlong := F.along day g.heat g.buy hx box ink
    plus := ?_
    minus := ?_
    hinge := ?_
    shine := (dye _).arc.congr fun _ ht => (mk ht).shine.symm
    canvas := (dye _).arc.congr fun _ ht => (mk ht).canvas.symm
    mesh _ := (Arc.const _).congr fun _ _ => (mesh ..).symm
    meshDet _ _ _ := by simp [mesh,ne]
    fine _ v :=
      let ⟨_,h⟩ := F.fine v
      (Arc.const _).congr fun _ _ => (h ..).symm
    fires _ ht := haze.bright br ht
    haze := haze.arc
    light := (dye _).arc.congr fun _ ht => (mk ht).light.symm
    mark := (dye _).arc.congr fun _ ht => (mk ht).mark.symm
  }
  · have q := ((dial.scale (.ofNat 10)).sub (.const (13/2))).sig
    exact ((Arc.const _).sub q.arc).congr fun _ ht => (mk ht).plus.symm
  · exact ((dial.scale (.ofNat 10)).sub (.const (5/2))).sig.arc.congr
      fun _ ht => (mk ht).minus.symm
  · exact ((dial.scale (.ofNat 5)).sub (.const 2)).sig.arc.congr fun _ ht => (mk ht).hinge.symm

end Fountain

lemma Painted.ride [ArcTheory] [ElemTheory] [Peaks] [PiecerAll]
    {r : Gear} (F : Painted i c.dw b e r f) (day : LitDay i c.dw μ b)
    (light : ∀ a : Step, Bright ((f a.1).light a.2) → Within i b e a)
    (springs : ∀ a, glow f short a → s.charge c (Heel.pin (charts f) a) →
      Fountain s c μ X d i b e short f m a) :
    Ride s c μ X d r short f (m.skid (demand s c μ) (unit b e)) where
  ticket lit h := (springs _ lit h).ticket day F
  arc lit h := by
    rw [demand_grid]
    exact fun _ hx mem => (springs _ lit h).arc day F lit hx mem
  tile lit h := by
    rw [demand_grid]
    intro x hx mem
    have k := springs _ lit h
    exact F.tile day k.heat k.buy hx (mem.mono_right (m.sub ..))
  fast :=
    let ⟨_,p,q⟩ := F.fast day.toSeason
    ⟨_,p,fun _ lt _ => q (light _ lt)⟩

end

open Ultra ZoomCalc Silo Stage Lantern Room Room.Zones Wax

/-! ## Which rates are accessible

We use the opening and three upper seals ("windward").
-/

def windward : Seal → Prop
  | .wide | .upper | .roost => True
  | _ => False

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable {c : Coupon} {μ : K} {s : Seal}

namespace windward

variable (h : windward s)
include h

omit [Request] [Design] [Forecast] [Block] [Zoom] in
lemma exposed : s.exposed := by
  cases s <;> first | rfl | cases h

lemma upper [Grain] [Peaks] (k : s.earned c μ) : c.Upper μ := by
  cases s <;> first | exact k | exact k.1 | cases h

omit [Request] [Design] [Forecast] [Block] [Zoom] in
lemma top {P} (e : s.panel = some P) : P.top := by
  cases s <;> cases h <;> cases e <;> rfl

lemma location [Grain] [Peaks] [PiecerAll] [Zinc.Iron]
    {x} (k : s.charge c x) :
    Zinc.Anchor c (s.query x) ∧ Zinc.Top c.y.hall (s.query x) := by
  cases s <;> first | exact k.2 | exact ⟨k.2.1,k.2.2.1⟩ | cases h

lemma raises (sd : Season c.dw μ c.y) :
    (demand s c μ).Raises (sunbeam c.dw c.y.hall.s μ) := by
  cases s <;> cases h
  · exact sd.raises_pace le_rfl
  · exact sd.raises_wind sd.palm
  · exact sd.raises_pace (le_max_left ..)

lemma cost (sd : Season c.dw μ c.y) (X : Zinc.Token) :
    s.cost c μ X ≤ (demand s c μ).T := by
  unfold Seal.cost
  split
  · apply le_trans _ (h.raises sd).le
    rw [sd.sun_T]
    unfold feeSpace
    eprice [sd.dw_nn]
  · rw [demand_grid]; exact le_rfl

end windward

variable [Tube]

structure Weathered (i : Stick) (c : Coupon) (μ : K) : Prop where
  season (d) : Season c.dw μ (c.day d)
  hall (d) : (c.day d).hall = c.y.hall
  solo : c.pair = false → ∀ d, c.day d = c.y
  sun : c.Upper μ → ∀ d, AblazeOn i (c.day d) (sunbeam c.dw (c.day d).hall.s μ)
  dawn : c.Fresh → AblazeOn i c.y (daybreak c.y.hall.s)

variable {i : Stick}

namespace Weathered
variable (k : Weathered i c μ)
include k

lemma first : Season c.dw μ c.y := k.season false

lemma upper [Grain] [Peaks] (h : windward s) (l : s.earned c μ) (d) :
    Access i c.dw μ (c.day d) (demand s c μ) := by
  refine ((k.season d).access_sun (k.sun (h.upper l) d)).raise (k.season d) ?_
  rw [k.hall]
  exact h.raises k.first

lemma opening (h : c.Fresh) (d) :
    Access i c.dw μ (c.day d) (demand .opening c μ) := by
  rw [k.solo h.solo]
  exact k.first.access_day (k.dawn h) h.age (fun v => by rw [h.fixed,h.blank])

lemma access [Grain] [Peaks] (h : windward s ∨ s = .opening) (l : s.earned c μ) (d) :
    Access i c.dw μ (c.day d) (demand s c μ) := by
  rcases h with h|rfl
  · exact k.upper h l d
  · exact k.opening l d

end Weathered

variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]

omit [Tube] [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] in
lemma day_eq (g : Ensemble) (d) : g.coupon.day d = (g.day d).b := by cases d <;> rfl

lemma weathered [Forecast.Ready] {p : Province} {g : Ensemble}
    (hp : p.OK) (hg : g.OK p) (w : Weather p i) :
    Weathered i g.coupon Calendar.slow := by
  have hall (d) : (g.coupon.day d).hall = g.coupon.y.hall := by
    rw [day_eq, (hg.day d).hall]
    exact hg.y.hall.symm
  refine ⟨fun d => ?_,hall,?_,?_,?_⟩
  · rw [day_eq]
    exact season hp (hg.day d)
  · intro e d
    change g.pair = false at e
    cases d
    · rfl
    · exact congrArg Stagebill.b (hg.solo (by simp [e])).symm
  · intro upper d
    rw [day_eq]
    apply w.sunbeam (hg.day d)
    unfold sunny
    rw [← day_eq,hall]
    exact upper.sharp d
  · intro fresh
    refine w.daybreak hg.y ⟨fresh.age,(season hp hg.y).age fresh.age,
      fun v => ?_,fresh.dawn⟩
    change (g.coupon.y.ledger v).graze = _
    rw [fresh.fixed,fresh.blank]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon
