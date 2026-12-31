module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.FavorPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.LauncherInfuse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.LauncherKettle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher.Swag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.LauncherTrimmer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin.Merlin

/-!
# The wall studios in assembly

Having proved the core launch calculations, we specialize to
the estimates we need and give assembly providers.

* `Notes`, `ScaleTest`, `Conservatory`: prepare uniform estimates, derive
  tour criteria
* `Aria`: trajectory estimates
* `Chime`: torque readings and chirp
* The wall pencils as unary and pair actors
* Providers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.Cloud.RGrow

/-!
# Collecting estimates for wall studios

We set up the uniform estimates we ask for on ready molds.
Recall the two smallness choices: first a real grain `p` for the
wall aperture, then an upper bound on ambient scale. Thus in verifying
the uniform estimates it suffices to go to clouds with grain tending
to zero and scale smaller even than powers of it.
-/

section
open Ultra ZoomCalc
open scoped Grease
variable [Request] [Design] [Forecast] [Block]

section
open Geod ZoomCalc.Cart Set
variable [Zoom]

/-- Ambient powers. -/
structure TempoMap where
  mag : T.Magnitude
  wage : ℝ
  valid : mag.Valid wage

abbrev TempoMap.note (t : TempoMap) (j : ℕ) := t.mag.pow j
abbrev TempoMap.mild (t : TempoMap) := t.mag.pow (T.hVal/1000)
abbrev TempoMap.meter (t : TempoMap) (g : Background K) :=
  Round.Profile t.mild t.mag.s (t.note (s 295)) g

/-- Leading record estimates, even of variations. -/
structure Octave (f : Mold K) (e : K) : Prop where
  orbit (z) : z ∈ band f.r.p → size (f.course z - orbit f.r.p f.r.copy z) ≤ e
  dif (z d) : z ∈ band f.r.p → size d ≤ 1 →
    size (difZ f.course z d - orbitVar f.r.p f.r.copy z d) ≤ e
  speed (z d) : z ∈ band f.r.p → size d ≤ 1 →
    size (difZ f.course.speed z d - orbitVarDot f.r.p f.r.copy z d) ≤ e

variable [Grain]

/-- Applicability criteria. -/
structure Audition (C : ℝ) (t : TempoMap) (f : Mold K) : Prop where
  ok : Taut f.r (t.wage * T.sVal)
  grain : f.r.p = K.real Grain.p
  pitch : f.r.ℓ = K.real interval
  scale : f.r.s = t.mag.s
  dials : f.d = Dials.zoom
  meter : t.meter f.g
  service : Round.Service (K.real C) t.mild t.mag.s (t.note (s 295)) f.g

/-- Pointwise and sensitivity estimates at these scales. -/
structure Notes (C : ℝ) (t : TempoMap) : Prop where
  meridian {c : Course K} {w} :
    c.Ready (K.real Grain.p) w (t.note (s 390)) (t.note (s 630)) →
      c.Sound (K.real Grain.p) t.mag.s
  prime {f} : Audition C t f → ∀ x, RawBand f.r.p x → Primed f x
  fields {f} : Audition C t f → ∀ z ∈ field f.r.p, LitAt f z ∧ Chill f.answer z
  octave {f} : Audition C t f → Octave f (t.note (s 390))
  sound {f fee} : Audition C t f → Framed f fee → ∀ z ∈ Course.sheet f.r.p, Sounding f z
  sensitive {f g δ} : Audition C t f → t.meter g → δ ∈ Icc 0 1 →
    Round.jetClose f.g g (t.note (s 649) * δ) →
      f.course.Dist f.r.p (f.over g).course (t.note (s 630) * δ) ∧
      ∀ z ∈ field f.r.p, size (f.answer z - (f.over g).answer z) ≤ t.note (s 630) * δ

end

/-- Prepared scale. -/
def permit (C : ℝ) (g : Grain) (m : Margin) : Prop :=
  letI := g
  ∀ [Zoom] (t : TempoMap), t.mag.pow 1 ≤ K.real m.ceiling → Notes C t

/-- The early geometry estimates we need. -/
class Conservatory : Prop where
  prepare {C : ℝ} : 1 ≤ C → PreGrains (fun g => Prepares (permit C g))

section

attribute [-instance] Block.zoom
open ZoomCalc.Cloud

class Cluster where
  grain [Drop] : Grain

attribute [instance_reducible] Cluster.grain
attribute [local instance] Cluster.grain

/-- Scale hierarchy in the clouds. -/
structure ScaleTest [Overcast] [Cluster] (C : ℝ) (t : [Drop] → TempoMap) : Prop where
  one : 1 ≤ C
  tiny : (K.real Grain.p) ≺ᶜ 1
  hierarchy (n : ℕ) : t.mag.pow 1 ≺ᶜ K.real Grain.p ^ n

private abbrev count [i : Drop] := @UIdx.index i.val

omit [Request] [Design] [Forecast] [Block] in
private theorem tiny [Overcast] [Cluster]
    (h : ∀ [Drop], Grain.p ≤ 1 / (count + 1)) :
    (K.real Grain.p) ≺ᶜ 1 := by
  refine strict_one_iff.mpr fun c hc => ?_
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hc
  refine (index n).mono fun k => ?_
  rw [abs_of_pos width_pos]
  exact K.real_strictMono ((h.trans (one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast Nat.succ_le_succ k))).trans_lt hn)

omit [Request] [Design] [Forecast] [Block] in
private theorem hierarchy [Overcast] [Cluster]
    (p : (K.real Grain.p) ≺ᶜ 1) {t : [Drop] → TempoMap}
    (h : ∀ [Drop], t.mag.pow 1 ≤ K.real (Grain.p ^ count)) (n : ℕ) :
    t.mag.pow 1 ≺ᶜ K.real Grain.p ^ n := by
  have i : Fell (0 < t.mag.pow 1 ∧ t.mag.pow 1 ≤ K.real Grain.p ^ (n+1)) := by
    refine (index (n+1)).mono fun k => ⟨t.valid.pos _, h.trans ?_⟩
    rw [map_pow]
    exact pow_le_pow_of_le_one width_pos.le (width_small.trans (by norm_num)) k
  simp only [pow_succ] at i
  rgrow [i,p]

theorem conservatory_of_cloud (h : ∀ [Overcast] [Cluster]
    (C : ℝ) (t : [Drop] → TempoMap), ScaleTest C t → Fell (Notes C t)) :
    Conservatory where
  prepare {C} c := by
    unfold PreGrains Prepares permit
    by_contra! bad
    choose g hp a using fun n : ℕ => bad (1/(n+1)) (by positivity)
    choose m hm z t hs e using fun n : ℕ => a n ((g n).p ^ n) (pow_pos (g n).pos _)
    let : Overcast := ⟨z count⟩
    let : Cluster := ⟨g count⟩
    have i := tiny (hp count)
    obtain ⟨_,k⟩ := (h C (t count) ⟨c,i,hierarchy i
      ((hs _).trans (K.real_strictMono.monotone (hm _)))⟩).exists
    exact e _ k

end

/-! ## Finishing trajectory criteria from these estimates -/

open ZoomCalc.Cart Stage Silo
variable [Grain] [Zoom]

omit [Request] [Design] [Forecast] [Block] [Grain] in
theorem scope {w : ℝ} {g : K → Cloth K}
    (h : ∀ x, Hol (Function.uncurry g) (disc w x)) (φ t : K) (x) :
    Hol (Function.uncurry (fun v => tuck φ t (g v))) (disc w x) := by
  let i := Rotate.Iso.az t φ
  unfold Function.uncurry
  dsimp only
  unfold tuck tick
  simp only [←Rotate.Iso.pos_az_eq]
  have m := h (x.1,i.pos x.2)
  have a : Hol (fun y => (y.1,i.pos y.2)) (disc w x) :=
    Hol.id.fst.pair (((Hol.const _).mulVecZ Hol.id.snd).add (.const _))
  refine ((Hol.const _).matMulZ (m.comp a ?_)).matMulZ (.const _)
  intro y hy
  refine high_prod_iff.mpr ⟨(mem_disc.mp hy).fst, ?_⟩
  change High w (i.pos _ - i.pos _)
  rw [Rotate.Iso.pos_sub]
  have j : High w (y.2 - x.2) := (mem_disc.mp hy).snd
  zprice [Pose.price_m i,j]

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory]
variable [Desk] [Calendar] [AlmanacTables]

/-- Eligible playbill supervised by one depot. -/
structure Study {p : Province} (hp : p.Depot) (y : Stagebill) : Prop
    extends Swag y where
  ok : y.OK p
  notes : Notes roundC ⟨season,Calendar.dw,hp.mag⟩

namespace Study
variable {p : Province} {hp : p.Depot} {y z : Stagebill} (a : Study hp y)
include a
variable (w : Copy) (e : Bool)
local notation "P" => paint y.b w e
local notation "D" => p.hall.d
local notation "T" => TempoMap.mk season Calendar.dw hp.mag

def backdrop (y : Stagebill) (w : Copy) (e : Bool) (g : K → Cloth K) : Palette :=
  { paint y.b w e with g }

theorem tryout (g v) (m : (T).meter (g v)) :
    Audition roundC T ((backdrop y w e g).mix v) where
  ok := a.taut w e
  grain := rfl
  pitch := rfl
  scale := a.thin
  dials := rfl
  meter := m
  service := by
    change Geod.Round.Profile season_mh season.s (season.pow (s 295)) _ at m
    change Geod.Round.Service _ season_mh season.s (season.pow (s 295)) (g v)
    rw [←hp.s_eq,hp.pow_d] at m ⊢
    exact hp.service m

theorem solo (v) : Audition roundC T ((P).mix v) := by
  apply a.tryout w e
  change Geod.Round.Profile season_mh season.s (season.pow (s 295)) _
  rw [←hp.s_eq,hp.pow_d]
  exact hp.round a.ok.taut v

def shifted (y : Stagebill) (φ t v : K) := tuck φ t (y.b.nom v)

theorem partner (φ t v) :
    Audition roundC T ((backdrop y w e (shifted y φ t)).mix v) := by
  apply a.tryout w e
  change Geod.Round.Profile season_mh season.s (season.pow (s 295)) _
  rw [←hp.s_eq,hp.pow_d]
  exact hp.round_pull a.ok.taut v φ t

theorem active (g)
    (m : ∀ v, Audition roundC T ((backdrop y w e g).mix v))
    (air : ∀ x, Hol (Function.uncurry g) (disc y.w x))
    (symm : ∀ v x, (g v x).IsSymm) : Lamp (backdrop y w e g) spinFee y.w where
  toTaut := a.taut w e
  prime v {_} := a.notes.prime (m v) _
  burn v _ h := (a.notes.fields (m v) _ h).1
  price := a.price
  air := air
  symm := symm

theorem beacon : Lamp P spinFee y.w :=
  a.active w e _ (a.solo w e) a.air.hol a.symm

theorem flare (φ t) : Lamp (backdrop y w e (shifted y φ t)) spinFee y.w :=
  a.active w e _ (a.partner w e φ t) (scope a.air.hol _ _)
    fun v _ => by
      unfold Matrix.IsSymm shifted tuck
      rw [Matrix.transpose_mul,Matrix.transpose_mul,a.symm v,Matrix.transpose_transpose,mul_assoc]

local notation "p₀" => K.real Grain.p

omit a [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory] [AlmanacTables] [Desk] [Calendar] in
private theorem same {h i : Brochure} (s : h.hall.s = i.hall.s) (g : K → Cloth K) (v u) :
    (((paint h w e).mix v).over (g u)).course =
    (((paint i w e).mix v).over (g u)).course := by
  simp only [paint,cloth,rig,Palette.mix]
  rw [s]; rfl

theorem together (b : Study hp z) {δ} (d : δ ∈ Set.Icc 0 1)
    (g : K → Cloth K) (v u) (m : (T).meter (g u))
    (j : Geod.Round.jetClose (y.b.nom v) (g u) (D ^ s 649 * δ)) :
    ((P).courses v).Dist p₀ ((backdrop z w e g).courses u)
      (D ^ s 630 * δ) := by
  rw [←hp.pow_d] at j ⊢
  have k := (a.notes.sensitive (a.solo w e v) m d j).1
  rw [same w e (a.thin.trans b.thin.symm) g v u] at k
  exact k

theorem shift {v u t} (ht : 0 ≤ t) (j : High t (u-v)) {x} (hx : x ∈ field p₀)
    [GenericTheory] :
    High t (((P).mix u).answer x - ((P).mix v).answer x) := by
  have h : |u-v| ≤ 1 := ((j.mono ht).abs_lt (show Low 0 (1:K) by zprice [])).le.trans abs_one.le
  have k := hp.jet_sway a.ok.taut le_rfl h
  rw [←hp.pow_d] at k
  have e := (a.notes.sensitive (a.solo w e v) (a.solo w e u).meter
    ⟨abs_nonneg _,h⟩ k).2 x hx
  refine High.sub_symm (high_size.mp (High.of_abs_le ?_
    ((abs_of_nonneg (size_nonneg _)).le.trans (e.trans (le_abs_self _)))))
  change High _ (season.pow (s 630) * _)
  zprice [j,a.mag.exactPrice (s 630),Calendar.dw_nonneg]

theorem cool [GenericTheory] : Cool P spinFee y.w where
  toLamp := a.beacon w e
  lifts := a.air.lifts
  chill v _ h := (a.notes.fields (a.solo w e v) _ h).2
  shift ht j hx := a.shift w e ht j hx

variable [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.MatchAPI]

theorem peek (v t φ) {x} (hx : x ∈ band p₀) :
    look ((P).courses v) (unflip e t) (unflip e φ) =ᶠ[nhdsZ x]
      (backdrop y w e (shifted y φ t)).courses v := by
  let i := Rotate.Iso.az t φ
  have sight : Pose ((backdrop y w e (shifted y φ t)).mix v) ((P).mix v) i
      (unflip e t) (unflip e φ) :=
    ⟨rfl,rfl,rfl,rfl,a.spin_pos.ne',rfl,rfl,.az _ _ _⟩
  refine sight.look_eq ((a.flare w e φ t).printed le_rfl v) ((a.beacon w e).printed le_rfl v)
    ?_ (band_field width_pos hx)
  intro y'
  change y.b.nom v (i.pos y') = i.m * shifted y φ t v y' * _
  unfold shifted tuck tick
  rw [←Rotate.Iso.azMat_eq_rotM,←Rotate.Iso.pos_az_eq]
  change _ = i.m * (i.m.transpose * _ * i.m) * _
  rw [←mul_assoc,←mul_assoc,i.orth',one_mul,mul_assoc,i.orth',mul_one]

theorem sway_dist (b : Study hp z) (v u t φ) {δ} (d : δ ∈ Set.Icc 0 1)
    (k : Geod.Round.jetClose (y.b.nom v)
      (tuck (unflip e φ) (unflip e t) (z.b.nom u)) (D ^ s 649 * δ))
    {x} (hx : x ∈ band p₀) :
    Gauge x ((P).courses v) (look ((paint z.b w e).courses u) t φ) (D ^ s 630 * δ) := by
  have peek := b.peek w e u (unflip e t) (unflip e φ) hx
  have i s : unflip e (unflip e s) = s := by cases e <;> simp [unflip]
  rw [i,i] at peek
  have j := a.together w e b d (shifted z (unflip e φ) (unflip e t)) v u
    (b.partner w e _ _ u).meter k
  exact Gauge.congr ⟨j.pos _ hx,fun r => j.var _ r hx⟩ peek.symm

theorem loyal (b : Study hp z) : Loyal y.b z.b := by
  intro w e v u t
  rw [a.ok.hall]
  have d x (h : x ∈ band p₀) :=
    a.sway_dist w e b v u t 0 ⟨zero_le_one,le_rfl⟩
      (by rw [mul_one]; exact hp.jet_pull a.ok.taut b.ok.taut v u _ _) h
  simp only [look_time,mul_one] at d
  exact ⟨fun x h => (d x h).pos, fun x v h => (d x h).var v⟩

theorem enters (v) {x} (hx : x ∈ band p₀) :
    ∀ᶠ t in nhdsZ 0, ∀ u φ, |φ| ≤ |t| → |u| ≤ |t| →
      Gauge x ((P).courses v) (look ((P).courses v) u φ) (D ^ s 630 * |t|) := by
  refine ⟨0, fun t k u φ i j => ?_⟩
  have d := mem_disc.mp k
  rw [sub_zero] at d
  have l := (d.abs_lt (show Low 0 (1:K) by zprice [])).le.trans abs_one.le
  refine a.sway_dist w e a v v u φ ⟨abs_nonneg _,l⟩
    (hp.jet_roll a.ok.taut (by simp) ?_ ?_ l) hx
  · cases e <;> simpa [unflip] using i
  · cases e <;> simpa [unflip] using j

variable [Geod.ShootAPI] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]

theorem ready (v) :
    ((P).courses v).Ready p₀ w (D ^ s 390) (D ^ s 630) := by
  let g := a.cool w e
  have day {x} (h : x ∈ band p₀) :
      Hol ((P).courses v) (disc y.w x) :=
    (g.wet g.price (Court.of_band h) (g.normal v _)).hol.comp
      (f:= fun z => (v,z)) ((Hol.const v).pair .id) fun _ i => high_prod_iff.mpr ⟨by simp,i⟩
  have tollyaw {x} (h : x ∈ band p₀) :=
    yaw_toll ⟨_,day h⟩
      ((a.enters w e v h).mono fun _ k => k 0 _ le_rfl (by simp))
  have tolltime {x} (h : x ∈ band p₀) :=
    time_toll ⟨_,day h⟩
      ((a.enters w e v h).mono fun _ k => k _ 0 (by simp) le_rfl)
  have oct := a.notes.octave (a.solo w e v)
  unfold TempoMap.note at oct
  change Octave _ (season.pow _) at oct
  rw [hp.pow_d] at oct
  exact {
    temper := ⟨_,fun _ => day⟩
    lifts := (g.answers g.lifts).fst.comp ((LiftsOn.const v).pair .id)
      (fun _ h => band_field width_pos h)
    unit _ h := (g.burn v (band_field width_pos h)).stamp.unit
    periodic h d := (g.printed le_rfl v).periodic (band_field width_pos h) d
    launch _ h := (g.burn v (band_field width_pos h)).stamp.at_start
    pos := oct.orbit
    var := oct.dif
    varDot := oct.speed
    yaw _ h := (tollyaw h).pos
    d_yaw _ d h := (tollyaw h).var d
    time _ h := (tolltime h).pos
    d_time _ d h := (tolltime h).var d
  }

theorem grand : Grand P spinFee y.w := by
  let g := a.cool w e
  have on : Solid P := by
    intro v
    change Course.Sound _ _ y.b.hall.s
    rw [a.thin]
    have k := a.ready w e v
    rw [←hp.pow_d,←hp.pow_d] at k
    exact a.notes.meridian k
  exact { g with
    tiny := width_small.trans (by norm_num)
    thickness := a.thin_one
    solid := on
    sound v _ := a.notes.sound (a.solo w e v) (g.framed le_rfl (on v)) _
    plot v := ⟨_,_,pow_le_one₀ hp.d_pos.le (hp.d_small.trans (by norm_num)),a.ready w e v⟩ }

theorem soiree : Soiree y where
  toSwag := a.toSwag
  grand w e := a.grand w e
  ready _ _ _ := by rw [a.ok.hall]; exact a.ready _ _ _
  lips w e {v u} h := by
    rw [a.ok.hall]
    rw [abs_sub_comm v u] at h ⊢
    exact a.together w e a ⟨abs_nonneg _,h⟩ y.b.nom v u (a.solo w e u).meter
      (hp.jet_sway a.ok.taut le_rfl h)

end Study

theorem Study.increments [GenericAPI.SizeTheory]
    {p : Province} {hp : p.Depot} {y z : Stagebill}
    (a : Study hp y) (b : Study hp z) (hy : y.i = 0) (hz : z.i = 1)
    (h : Change y.b z.b) : Smooth y.b z.b := by
  intro w e v
  have k := hp.jet_change (hy ▸ a.ok : Event p 0 y.b y.w)
    (hz ▸ b.ok : Event p 1 z.b z.w) h v
  let lo := y.b.slip.x * y.b.slip.page.v 216
  let hi := y.b.slip.x * y.b.slip.page.v 220
  have l : 0 < lo := by unfold lo; eprice [y.b.slip.pos]
  have gap : Calendar.dw * s 649 + lo < hi := by
    unfold lo hi
    eprice [Calendar.dw_nonneg,y.b.slip.pos,a.capital.η]
  have pay := pow_pos hp.d_pos (s 649)
  have lt : mon hi < p.hall.d ^ s 649 * mon lo := by
    have cost : ExactPrice (Calendar.dw * s 649) (p.hall.d ^ s 649) := a.ok.hall ▸ a.exact _
    have cheap : High (Calendar.dw * s 649 + lo) (mon hi) := ⟨_,gap,Price.mon _⟩
    simpa only [abs_of_pos (mon_pos _),abs_of_pos (mul_pos pay (mon_pos lo))] using
      cheap.abs_lt (cost.mul (ExactPrice.mon lo)).low
  have j := a.together w e b ⟨(mon_pos lo).le,
    by simpa using (mon_strictAnti l).le⟩ z.b.nom v v (b.solo w e v).meter
    (fun _ x _ y _ z => (k _ x _ y _ z).trans lt.le)
  have lm := mul_le_of_le_one_left (mon_pos lo).le
    (pow_le_one₀ hp.d_pos.le (hp.d_small.trans (by norm_num)) (n:=s 630))
  exact ⟨fun z h => price_size.mp ((Price.mon lo).of_le (size_nonneg _) ((j.pos z h).trans lm)),
    fun z d h i => price_size.mp ((Price.mon lo).of_le (size_nonneg _) ((j.var z d h i).trans lm))⟩

theorem notes_tour [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.MatchAPI]
    [Geod.ShootAPI] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
    [Margin] [Rider] [Province.Trust] [Cash] {p : Province} (hp : p.OK)
    (n : Notes roundC ⟨season,Calendar.dw,hp.depot.mag⟩) : Tour p :=
  have j {y : Stagebill} (k : y.OK p) : Study hp.depot y := ⟨swag hp k,k,n⟩
  { one k := (j k).soiree
    two k l := (j k).loyal (j l)
    step h pair :=
      (j h.y).increments (j h.z) (h.pair pair).1 (h.pair pair).2.1 (h.pair pair).2.2 }

end

/-!
# Trajectory estimates in testing clouds

Here we specialize our earlier trajectory estimates to actual
tiers of precision, to obtain octave and sensitivity estimates on
the two wall copies. These are estimates in clouds with scale
sufficiently small relative to grain, as in the preparation
procedure above.
-/

section
open Ultra ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod ZoomCalc.Cart
open scoped Grease

attribute [-instance] Block.zoom
attribute [local instance] Cluster.grain
variable [Overcast] [Cluster]
local notation "p₀" => K.real Grain.p

/-! ## Fare tiers -/

abbrev Score := [Drop] → TempoMap

variable {C : ℝ} {t : Score}

theorem positive : Fell (0 < p₀) := .of_forall width_pos

/-- Bounds are polynomial in inverse grain. -/
structure Treble (r : Fare) : Prop where
  bounds : r.ring = polyCut p₀ 1

namespace Treble
variable [GenericAPI.SizeTheory] {r : Fare} (h : Treble r)
variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
include h

theorem cheap {x : [Drop] → A} (g : r.Good x) : Fell (Price 0 x) := by
  change r.ring.raw (size x) at g
  rw [h.bounds] at g
  obtain ⟨n,c,_,k⟩ := g
  exact k.mono fun i => price_size.mp (Price.of_abs_le
    (by zprice [Price.real c,ExactPrice.real Grain.pos.ne']) (i.trans (le_abs_self _)))

theorem low {x : HK} (g : r.Base x) : Fell (Low 0 x) := by
  filter_upwards [g.ne,h.cheap g.inv] with _ i j
  zprice [i,j]

theorem exact {x : HK} (g : r.Good x) (k : r.Base x) : Fell (ExactPrice 0 x) := by
  filter_upwards [h.cheap g,h.low k] with _ i j
  zprice [i,j]

variable [ArcTheory]
variable {B : [Drop] → Type} [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
  [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]

theorem chill {x y : [Drop] → A} {f g : [Drop] → A → B} (k : r.Tab x y f g) :
    Fell (Chill f x) := by
  refine fell_forall.mpr fun v => fell_imp.mpr fun i => ?_
  obtain ⟨d,l,e⟩ := Fare.factor v
  filter_upwards [k.hol,i,e,h.cheap (k.dif (Good.of_unit l).pair).left] with _ b m w a
  refine ⟨_,b.hasDifZ _, ?_⟩
  rw [←w,b.difZ_dir_smul]
  simpa using (price_size.mpr m).smul a

end Treble

def Hush (δ : HK) : Prop := Fell (δ ∈ Set.Icc 0 1)
omit [Cluster] in
theorem Hush.one : Hush 1 := Fell.of_forall ⟨zero_le_one,le_rfl⟩

/-- Fare precision is a magnitude tier times `δ`, allowing polynomial factors. -/
structure Layer (r : Fare) (t : Score) (a : ℝ) (δ : HK) : Prop extends Treble r where
  tier : r.ideal = polyCut p₀ (t.mag.pow a * δ)
  hush : Hush δ

namespace ScaleTest
variable (h : ScaleTest C t)
include h

theorem faint {a : ℝ} (ha : 1 ≤ a) (n : ℕ) : t.mag.pow a ≺ᶜ p₀^n := by
  rgrow [h.hierarchy n,
    show Fell (0 < t.mag.pow a ∧ t.mag.pow a ≤ t.mag.pow 1) from
    .of_forall ⟨t.valid.pos _, t.valid.anti.antitone ha⟩]

theorem dim {a : ℝ} (ha : 1 ≤ a) : t.mag.pow a ➝ᶜ 0 := by
  apply lim_zero.mpr
  simpa only [pow_zero] using h.faint ha 0

theorem gap {a b : ℝ} (e : b+1 ≤ a) (n : ℕ) :
    t.mag.pow a ≺ᶜ t.mag.pow b * p₀^n := by
  have k : Fell (0 < t.mag.pow b ∧ 0 < t.mag.pow a ∧
      t.mag.pow a ≤ t.mag.pow b * t.mag.pow 1) :=
    .of_forall ⟨t.valid.pos _, t.valid.pos _, by
      rw [←t.valid.add]; exact t.valid.anti.antitone e⟩
  rgrow [k,h.hierarchy n]

theorem layer {δ : HK} (d : Hush δ) {a : ℝ} (ha : 1 ≤ a) :
    ∃ r, Layer r t a δ := by
  refine ⟨poly p₀ (t.mag.pow a * δ) (fun n => ?_), ⟨rfl⟩, rfl, d⟩
  change Fell (0 ≤ δ ∧ δ ≤ 1) at d
  rgrow [d,h.faint ha n]

end ScaleTest

omit [Cluster] in
theorem audible (t : Score) (a : ℝ) : Fell (0 < t.mag.pow a) :=
  .of_forall (t.valid.pos a)

namespace Layer
variable {a b : ℝ} {δ : HK} {r : Fare} (l : Layer r t a δ)
include l

variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]

theorem leak (h : ScaleTest C t) {x : [Drop] → A} (k : r.Small x)
    (e : b+1 ≤ a) : Fell (size x ≤ t.mag.pow b * δ) := by
  change r.ideal.raw (size x) at k
  rw [l.tier] at k
  obtain ⟨n,i⟩ := k
  have d : Fell (0 ≤ δ ∧ δ ≤ 1) := l.hush
  rgrow [d,i,h.gap e n,audible t b]

variable [GenericAPI.SizeTheory]

theorem pay : r.Small (t.mag.pow a * δ) := by
  rw [Fare.Small,FareCut.fits_k,l.tier]
  exact polyCut.basic (.refl _)

theorem climb {u : Fare} (m : Layer u t b δ) {z : HK}
    (d : t.mag.pow a ≲ᶜ t.mag.pow b * z) (e : t.mag.pow a ≲ᶜ t.mag.pow b) :
    Climb r u z where
  grows := by unfold Grows; rw [l.bounds,m.bounds]; exact fun i => i
  relax := by
    unfold Looser
    rw [l.tier,m.tier]
    exact fun ⟨n,k⟩ => ⟨n,by rgrow [k,e]⟩
  divide := by
    intro x
    rw [Fare.Small,Fare.Small,FareCut.fits_k,FareCut.fits_k,l.tier,m.tier]
    exact fun ⟨n,k⟩ => ⟨n,by rgrow [k,d]⟩

theorem step {u : Fare} (m : Layer u t b δ) {z : HK}
    {c : ℝ} (d : Fell (z = t.mag.pow c)) (e : b+c ≤ a) (k : b ≤ a) :
    Climb r u z := by
  refine l.climb m (.of_le (d.mono fun h => ?_)) (.of_le (.of_forall ?_))
  · rw [h,←t.valid.add]
    simpa only [abs_of_pos (t.valid.pos _)] using t.valid.anti.antitone e
  · intro
    simpa only [abs_of_pos (t.valid.pos _)] using t.valid.anti.antitone k

end Layer

/-! ## Firing up -/

section
omit [Cluster]

omit [Overcast] in
private theorem copying (w : [Drop] → Copy) : ∃ u, Fell (w = u) := by
  rcases fell_or.mp (show Fell (w = .plus ∨ w = .minus) from
    .of_forall (by intro; cases w <;> simp)) with i | i <;> exact ⟨_,i⟩

omit [Overcast] in
private theorem side (w : [Drop] → Bool) : ∃ u, Fell (w = u) := by
  rcases fell_or.mp (show Fell (w = false ∨ w = true) from
    .of_forall (by intro; cases w <;> simp)) with i | i <;> exact ⟨_,i⟩

private theorem wide {x : HK} (i : Fell (0.039 ≤ x ∧ x ≤ 1.161)) :
    ∃ a ∈ Set.Icc 0.039 1.161, x ➝ᶜ a := by
  obtain ⟨a,h : x ➝ᶜ a⟩ := exists_limit (x:=x) (by rgrow [i])
  exact ⟨a,⟨CLim.le (by rlim []) h (i.mono fun p => p.1),
    h.le (by rlim []) (i.mono fun p => p.2)⟩,h⟩

private theorem duration {x : HK} (i : Fell (|x| ≤ 1.2)) :
    ∃ a, |a| ≤ 1.2 ∧ x ➝ᶜ a := by
  obtain ⟨a,h : x ➝ᶜ a⟩ := exists_limit (x:=x) (by rgrow [i])
  exact ⟨a,h.abs.le (by rlim []) i,h⟩

end

theorem ScaleTest.pitch (h : ScaleTest C t) : K.real interval / p₀ ➝ᶜ 0.01 := by
  have i := (.of_forall interval_close : Fell _)
  have j : K.real interval / p₀ - 0.01 ➝ᶜ 0 :=
    lim_zero.mpr (by rgrow [i,h.tiny])
  simpa using j.add (show 0.01 ➝ᶜ 0.01 by rlim [])

variable [Request] [Design] [Block]

/-- An audition on test scales. -/
structure Aria (C : ℝ) (t : Score) (f : FactoryLine) : Prop extends ScaleTest C t where
  audition : Fell (Audition C t f)

variable [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
variable {f : FactoryLine} {x : Labels} {b : Point}

namespace Aria
variable (a : Aria C t f)
include a

def boiler : Boiler f where
  C := C
  m := t.mild
  E := t.note (s 295)
  lower := a.one
  tiny_m := a.dim (by eprice [])
  profile := a.audition.mono fun i => i.scale.symm ▸
    (i.meter : Round.Profile _ t.mag.s _ _)
  serve := a.audition.mono fun i => i.scale.symm ▸ i.service

structure Tune (p : Press f x) : Prop where
  tier : Layer p.fare t T.sVal 1
  heat : p.toBoiler = a.boiler

theorem press (k : Fell (RawBand f.r.p x)) : ∃ p : Press f x, a.Tune p := by
  obtain ⟨r,l⟩ := a.layer .one (show 1 ≤ T.sVal by eprice [])
  obtain ⟨α,d,i⟩ := wide (k.mono fun v => v.range)
  obtain ⟨w,j⟩ := copying f.r.copy
  obtain ⟨s,v⟩ := side f.r.south
  have e := a.audition.mono fun y => y.grain.symm
  let clim : Climate f x := {
    fare := r, α := α, band := d, w := w, sign := j
    south := s, surface := v, a_scaled := i
    p_pos := a.audition.mono fun y => y.ok.p_pos
    s_pos := a.audition.mono fun y => y.ok.s_pos
    d := a.audition.mono fun y => y.dials
    thin := l.pay.congr (a.audition.mono fun y => by rw [y.scale,mul_one])
    base := by
      refine ⟨a.audition.mono fun y => y.ok.p_pos.ne', ?_⟩
      rw [Fare.Good,FareCut.fits_k,l.bounds]
      exact ⟨1,by simp only [pow_one]; rgrow [e]⟩
    p_lim := (lim_zero.mpr a.tiny).congr e
    pitch := a.pitch.congr (a.audition.mono fun y => by rw [y.pitch,y.grain]) }
  exact ⟨clim.press a.boiler,l,rfl⟩

theorem journey (wide : Fell (RawBand f.r.p (f.label b))) (time : Fell (|b.2| ≤ 1.2)) :
    ∃ j : Journey f b, a.Tune j.toPress := by
  obtain ⟨p,h⟩ := a.press wide
  obtain ⟨d,w,u⟩ := duration time
  exact ⟨⟨p,d,w,u⟩,h⟩

theorem tour (k : Fell (b ∈ field f.r.p)) : ∃ j : Journey f b, a.Tune j.toPress := by
  refine a.journey ?_ (k.mono fun y => y.2.le.trans (by norm_num))
  filter_upwards [k,a.audition] with _ i j
  have : (f.label b) 1 = b.1 1 := rfl
  refine ⟨_,⟨?_,?_⟩,show High 0 (_ - b.1 1 / f.r.p) by simp [this]⟩
  · exact le_trans (by norm_num) ((le_div_iff₀ j.ok.p_pos).mpr i.1.1.le)
  · exact le_trans ((div_le_iff₀ j.ok.p_pos).mpr i.1.2.le) (by norm_num)

omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] in
theorem inside (k : Fell (b ∈ band f.r.p)) : Fell (b ∈ field f.r.p) :=
  (a.audition.and k).mono fun i => band_field i.1.ok.p_pos i.2

end Aria

theorem Aria.octave (a : Aria C t f) : Fell (Octave f (t.note (s 390))) := by
  have k : Fell (∀ b ∈ band f.r.p,
      size (f.course b - orbit f.r.p f.r.copy b) ≤ t.note (s 390) ∧
      ∀ d, size d ≤ 1 →
        size (difZ f.course b d - orbitVar f.r.p f.r.copy b d) ≤ t.note (s 390) ∧
        size (difZ f.course.speed b d - orbitVarDot f.r.p f.r.copy b d) ≤ t.note (s 390)) := by
    drip b i
    have u := a.inside i
    obtain ⟨j,q⟩ := a.tour u
    have k : (s 390 : ℝ) + 1 ≤ T.sVal := by eprice []
    have tab := j.tempo.tab
    apply fell_and.mpr
    constructor
    · simpa only [mul_one] using q.tier.leak a.toScaleTest tab.val k
    drip d h
    have v := (Good.of_unit (R:=j.fare) h).pair
    have m := q.tier.leak a.toScaleTest (tab.dif v).sub_small k
    have n := q.tier.leak a.toScaleTest (j.speed.dif v).sub_small k
    simp only [mul_one] at m n
    filter_upwards [u,m,n] with _ z w y
    have e := short.expOk (z.2.le.trans (by norm_num))
    rw [(dif_orbit _ _ HasDifZ.id e.1 e.2).difZ] at w
    rw [(dif_orbitDot _ _ HasDifZ.id e.1 e.2).difZ] at y
    exact ⟨w,y⟩
  exact k.mono fun g =>
    ⟨fun b h => (g b h).1, fun b d h l => ((g b h).2 d l).1,
      fun b d h l => ((g b h).2 d l).2⟩

/-! ## Sensitivity -/

variable {g : Met} {δ : HK}

omit [Cluster] [Request] [Design] [Block] in
theorem Dual.answer {r u v : Fare} (d : Dual r f b g)
    (c : Climb r u (d.m^2000)) (e : Climb u v f.r.s) :
    v.Tab b b f.answer (f.over g).answer := by
  have p : u.Good (f.arrive b).2 :=
    (Good.of_bound (show 10 ≲ᶜ 1 by rgrow [])).bound
      (d.journey.passport.mono fun k => k.frame.bounds.1)
  have a := (d.arrive c).snd.bill p
  have i := ((d.journey.input.left d.grows).charge d.toDuplex.factor).relax c.grows c.relax
  exact (d.course_tab c e).prodMk ((i.smul a).tab.relax e.grows e.relax)

omit [Overcast] [Cluster] [Request] [Design] [Block] [GenericAPI.SizeTheory] [ArcTheory]
    [ElemTheory] in
theorem TempoMap.power [Zoom] (t : TempoMap) (a : ℝ) (n : ℕ) :
    t.mag.pow a ^ n = t.mag.pow (n*a) := by
  induction n with
  | zero => simp [t.valid.zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,t.valid.add]

structure Partner (C : ℝ) (t : Score) (f : FactoryLine) (g : Met) (δ : HK) : Prop
    extends Aria C t f where
  meter : Fell (t.meter g)
  hush : Hush δ
  close : Fell (Round.jetClose f.g g (t.note (s 649) * δ))

namespace Partner
variable (k : Partner C t f g δ)
include k

theorem answer (w : Fell (b ∈ field f.r.p)) :
    ∃ v, Layer v t (s 635) δ ∧ v.Tab b b f.answer (f.over g).answer := by
  obtain ⟨j,a⟩ := k.tour w
  obtain ⟨r,i⟩ := k.layer k.hush (show 1 ≤ (s 649 : ℝ) by eprice [])
  obtain ⟨u,l⟩ := k.layer k.hush (show 1 ≤ (s 640 : ℝ) by eprice [])
  obtain ⟨v,n⟩ := k.layer k.hush (show 1 ≤ (s 635 : ℝ) by eprice [])
  let d : Dual r f b g := {
    toPress := j.toPress
    target := j.target
    window := j.window
    time := j.time
    cost := t.note (s 649) * δ
    cheap := i.pay
    nonneg := Fell.mono k.hush fun z => mul_nonneg (t.valid.pos _).le z.1
    close := k.close
    grows := by unfold Grows; rw [a.tier.bounds,i.bounds]; exact fun e => e
    other := by
      rw [a.heat]
      exact (k.meter.and k.audition).mono fun ⟨p,m⟩ =>
        m.scale.symm ▸ (p : Round.Profile _ t.mag.s _ _) }
  have p : Fell (j.m ^ 2000 = t.mag.pow ((2000:ℕ)*(T.hVal/1000))) := by
    rw [a.heat]
    exact .of_forall (t.power ..)
  exact ⟨_,n,d.answer (i.step l p (by eprice []) (by eprice []))
    (l.step n (k.audition.mono fun t => t.scale) (by eprice []) (by eprice []))⟩

theorem sensitive :
    Fell (f.course.Dist f.r.p (f.over g).course (t.note (s 630) * δ) ∧
      ∀ z ∈ field f.r.p, size (f.answer z - (f.over g).answer z) ≤ t.note (s 630) * δ) := by
  have e : (s 630 : ℝ) + 1 ≤ s 635 := by eprice []
  have i : Fell (∀ b ∈ band f.r.p,
      size (f.course b - (f.over g).course b) ≤ t.note (s 630) * δ ∧
      ∀ d, size d ≤ 1 →
        size (difZ f.course b d - difZ (f.over g).course b d) ≤ t.note (s 630) * δ) := by
    drip b w
    obtain ⟨_,n,a⟩ := k.answer (k.inside w)
    refine fell_and.mpr ⟨n.leak k.toScaleTest a.fst.val e,?_⟩
    drip d l
    exact n.leak k.toScaleTest (a.fst.dif (Good.of_unit l).pair).sub_small e
  refine fell_and.mpr ⟨i.mono (fun j => ⟨fun b w => (j b w).1,
    fun b d w => (j b w).2 d⟩), ?_⟩
  drip b w
  obtain ⟨_,n,a⟩ := k.answer w
  exact n.leak k.toScaleTest a.val e

end Partner

theorem Aria.chill (a : Aria C t f) (w : Fell (b ∈ field f.r.p)) :
    Fell (Chill f.answer b) := by
  have k : Partner C t f f.g 1 :=
    ⟨a,a.audition.mono (fun i => i.meter),.one,.of_forall (by
      intro _ x _ j h d _
      interval_cases j <;> simpa [iterZ,size_zero] using (t.valid.pos (s 649)).le)⟩
  obtain ⟨_,n,h⟩ := k.answer w
  exact n.chill h

/-! ## Prices at the launch -/

namespace Motor
omit [Request] [Design] [Block]
variable (m : Motor f x)
include m

omit [Cluster] in
theorem column : m.fare.Good (f.column x) :=
  have h := m.turns
  have v := h.step.val
  (m.axes_bill.val.mulVec
    ((((v.apply 0).smul h.y.val).add ((v.apply 1).smul h.z.val)).add
      ((v.apply 2).smul (Ratchet.constT (x:=x)).val))).left

omit [Cluster] in
theorem excess : m.fare.Good (f.excess x) := by
  have q := m.column.pair
  have a := m.metric.val
  have b := m.lead_bill.dif m.turns.step.val
  have c := m.metric.dif m.lead_bill.val
  have i := ((q.dotProduct (c.mulVec q)).add (b.dotProduct (a.mulVec q))).add
    (q.dotProduct (a.mulVec b))
  have u : f.desired x ➝ᶜ m.freq * leadRate :=
    have d : 1.25 ➝ᶜ 1.25 := by rlim []
    m.gain_lim.mul (d.ch_wall.div d.sh_wall
      (Real.sinh_pos_iff.mpr (by norm_num)).ne')
  have j := u.good.pair.mul (q.dotProduct (a.mulVec q))
  have p := (show 2 ➝ᶜ 2 by rlim []).base (R:=m.fare) (by norm_num)
  exact ((i.left.div p).sub j.left).congr (m.d.mono fun e => by unfold Mold.excess; rw [e]; rfl)

variable (h : Treble m.fare) (k : Fell (ExactPrice 0 f.r.k))
include h k

theorem focus : Fell (Price 0 (f.focus x)) := by
  have a := m.χ_bill.dif m.turns.step.val
  have l := h.cheap a.left
  have e := h.cheap m.excess
  filter_upwards [k,m.d,e,l] with _ z d u v
  unfold Mold.focus
  rw [d]
  dsimp only [Dials.zoom]
  zprice [z,u,v]

theorem primed : Fell (Primed f x) := by
  have t := m.turns
  have v := t.firm_left
  have z := h.cheap m.lead_bill.val.left
  have j := h.cheap t.χ.val.left
  have a := h.cheap t.offset.val.left
  filter_upwards [m.ground,
    h.exact t.pivot.val.left v.pivot, h.exact t.disc.val.left v.gap,
    h.exact t.top.val.left v.top, h.exact t.bottom.val.left v.bottom,
    h.exact t.square.val.left v.square, z,j,a, m.focus h k]
  exact fun _ => Primed.mk

theorem twist {l : Labels} (i : Fell (f.Lit l x)) :
    Fell (ExactPrice 0 ((f.shaft l x).twist / (f.shaft l x).tv)) := by
  have v := m.across_lim
  have p := h.exact m.p_lim.good m.base
  have w := h.exact v.good (v.base (by have := m.gap; exact neg_ne_zero.mpr (by positivity)))
  filter_upwards [i,m.χ_bill.hol,k,p,w] with _ z a u vp b
  rw [z.twist a]
  zprice [vp,u,b]

omit k in
theorem framed {l : Labels} (i : Fell (f.Lit l x)) :
    Fell (ExactPrice 0 (f.guide.frame l).det) := by
  have v := m.frame_sq i
  have p := h.exact m.p_lim.good m.base
  have w := h.exact v.good (v.base (by have := m.panel_pos; positivity))
  filter_upwards [p,w] with _ n z
  zprice [n,z]

omit h k [Cluster] in
theorem fits : Fell (Drizzle.fits (f.factor x)) := by
  have n : Motor.speed m ≠ 0 := abs_pos.mp (by rw [m.abs_speed]; exact m.freq_pos)
  obtain ⟨a,ha,i⟩ := m.factor_lim.bound
  obtain ⟨b,hb,j⟩ := (m.factor_lim.inv n).bound
  filter_upwards [i,j,m.factor_lim.fell_ne_zero n] with _ u v z
  rw [abs_one,mul_one] at u v
  rw [abs_inv] at v
  exact ⟨max a b,lt_max_of_lt_left ha,
    (inv_inv |f.factor x|).symm ▸
      inv_anti₀ (inv_pos.mpr (abs_pos.mpr z)) (v.trans
        (K.real_strictMono.monotone (le_max_right a b))),
    u.trans (K.real_strictMono.monotone (le_max_left _ _))⟩

end Motor

namespace Aria
variable (a : Aria C t f)
include a

omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] in
theorem laser : Fell (ExactPrice 0 f.r.k) :=
  a.audition.mono fun i => i.ok.laser

theorem prime (k : Fell (RawBand f.r.p x)) : Fell (Primed f x) :=
  let ⟨p,h⟩ := a.press k
  p.primed h.tier.toTreble a.laser

theorem lit (w : Fell (b ∈ field f.r.p)) : Fell (LitAt f b) := by
  obtain ⟨j,q⟩ := a.tour w
  have i : Fell (f.Lit (f.r.encode b).1 (f.label b)) := by
    refine j.lit (a.laser.mono fun k => by zprice [k])
      (j.s_pos.mono fun v => f.unscale_scale v.ne' (f.label b)) ?_
    filter_upwards [w,j.p_pos] with _ u v
    change f.openAperture (b.1 1)
    exact ⟨lt_trans (by norm_num) ((lt_div_iff₀ v).mpr u.1.1),
      lt_trans ((div_lt_iff₀ v).mpr u.1.2) (by norm_num)⟩
  filter_upwards [i,j.passport,j.fits,j.framed q.tier.toTreble i]
  exact fun _ => LitAt.mk

end Aria

end

/-!
# Ringing the wall

Apply the torque test on normalized times. We read off its central
first-column norms from our course estimates, and its initial rate
from the focal calibration.
-/

section
open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Grease
open scoped Matrix
local notation "bil" => Geod.bil
open ZoomCalc.Cart Filter
open AxK (srad sdir dr)

/-! ## Chart quadratic form -/

section
variable [Zoom]

namespace Mold
variable (f : Mold K)

def tone (b d : Param K) :=
  bil (f.g (f.place b)) (difZ f.place b d) (difZ f.place b d)

/-- Map the second tangent back to the course. -/
def second (x : Vec K) : Param K :=
  let w := (f.crank x).step
  (![w 0, w 1, sqrt 27 * (w 2 - f.r.copy.sign * f.r.ℓ * w 0)],0)

theorem pack_second (x : Vec K) (s : f.r.s ≠ 0) :
    f.r.pack (f.second x).1 = f.r.s • f.tangent x := by
  funext i
  fin_cases i <;> simp [Rig.pack,second,tangent,Crank.step,Rig.form,s]
  · rw [mul_div_cancel₀ _ s]
  · rw [mul_div_cancel₀ _ s]
  · rw [mul_div_cancel_left₀ _ (show sqrt (27:K) ≠ 0 by
      change K.sqrt _ ≠ _
      exact (K.sqrt_pos.mpr (by norm_num)).ne'),sub_add_cancel]

def lamp (b) := f.factor (f.label b)
def spot (b) := Round.screen f.r.s (f.siren b) (f.phase (f.label b)) (f.lamp b)

def center (b) := 3 + f.r.s * (f.course b).2.2

def space (b d) :=
  (f.r.s * (difZ f.course b d).2.2) • (f.course b).2.1 +
  f.center b • (difZ f.course b d).2.1

def date (b d) := (difZ f.course b d).1

variable {f} {b : Param K}

theorem Passport.center (p : f.Passport b) : srad (f.place b) = f.center b := by
  rw [Mold.center,p.at_place]
  change _ = 3 + f.r.s * ((srad (f.arrive b).1 - 3)/f.r.s)
  rw [mul_div_cancel₀ _ p.ground.spin]; ring

theorem Passport.dir (p : f.Passport b) : sdir (f.place b) = tail f.r.south (f.course b).2.1 := by
  rw [p.at_place]
  exact (tail_tail ..).symm

theorem Passport.symm (p : f.Passport b) : (f.g (f.place b)).IsSymm :=
  p.at_place.symm ▸ p.frame.symm

theorem Passport.band (p : f.Passport b) : f.place b ∈ Round.band :=
  p.at_place.symm ▸ p.frame.band.trans (by norm_num)

theorem dif_flip {x : Param K → Pt K} {v a} (h : HasDifZ x b v a) (i : Bool) :
    HasDifZ (fun y => flip i (x y)) b v (flip i a) := by
  cases i
  · exact h
  apply hasDifZ_pi_iff.mpr
  intro j; fin_cases j
  · exact (h.apply 0).neg
  · exact h.apply 1
  · exact (h.apply 2).neg
  · exact (h.apply 3).neg

variable [ArcTheory]

theorem wind (h : HolAt f.course b) (d) :
    difZ f.place b d = flip f.r.south (Matrix.vecCons (f.date b d) (f.space b d)) := by
  have v := h.hasDifZ d
  have e := (HasDifZ.const 3).add ((HasDifZ.const f.r.s).mul v.snd.snd)
  rw [zero_mul,zero_add,zero_add] at e
  exact (dif_flip (difCons v.fst (e.smul v.snd.fst)) _).difZ

theorem Passport.form (p : f.Passport b) (h : HolAt f.course b) (d) :
    bil (Round.schwarz (f.place b)) (difZ f.place b d) (difZ f.place b d) =
      f.space b d ⬝ᵥ f.space b d +
      2 / (f.center b - 2) * ((f.course b).2.1 ⬝ᵥ f.space b d)^2 +
      (2 / f.center b - 1) * (f.date b d)^2 := by
  rw [model_form,p.center,dr_dot,p.dir,wind h,flip_space,sp_cons,tail_dot,
    flip_dot,flip_date,Matrix.cons_val_zero]
  rw [Matrix.cons_dotProduct_cons]
  split <;> ring

end Mold

private theorem null_slide {g : Mat4 K} (s : g.IsSymm) {l w : Pt K}
    (m : bil g l l = 0) (n : bil g l w = 0) (a c : K) :
    bil g (a • w + c • l) (a • w + c • l) = a^2 * bil g w w := by
  have j := (bil_symm s w l).trans n
  simp only [Geod.bil,Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,
    dotProduct_smul,smul_dotProduct,smul_eq_mul] at *
  rw [m,n,j]
  ring

namespace Framed
variable {f : Mold K} {b} {u : ℝ} (r : Framed f u) (h : b ∈ field f.r.p)
include r h

local notation "e" => f.r.encode b
local notation "o" => f.siren b
local notation "l" => (e).1

theorem active : ∃ w, (o).Ready u w (e).2 :=
  let ⟨_,i⟩ := r.safe h
  ⟨_,i,r.fringe h,(r.lit h).axes⟩

theorem visited : f.elapsed b / f.lamp b = (e).2 := by
  rw [Mold.elapsed,f.step_tick]
  exact mul_div_cancel_left₀ _ (r.stamp h).ground.factor_ne

variable [ArcTheory] [ShootAPI]

omit [ArcTheory] in
theorem lit_speed : (difZ f.guide.ride (l,0) (0,1)).1 = f.guide.lead l := by
  obtain ⟨_,z⟩ := r.safe h
  exact (r.lit h).pure.speed (by simpa only [mul_zero] using z.subtime (t:=0) ⟨le_rfl,zero_le_one⟩)

theorem starts :
    (fun y => (difZ f.guide.ride (y,0) (0,1)).1) =ᶠ[nhdsZ l] f.guide.lead := by
  have j : HolAt (fun y => f.r.parse (y,(e).2)) l :=
    (r.parse h).comp (f:=fun y => (y,(e).2)) (HolAt.id.pair (.const _))
  have u : Tendsto (fun y => f.r.parse (y,(e).2)) (nhdsZ l) (nhdsZ (f.r.parse e)) :=
    j.contAtZ.tendsto
  rw [r.rig.parse_encode] at u
  refine (u.eventually (field_open h)).mono fun y k => ?_
  simpa only [r.rig.encode_parse] using r.lit_speed k

theorem fly (d : Param K) (v : Vec K) (a : K) (k : f.r.pack d.1 = a • v) :
    difZ f.place b d =
      a • (difZ f.guide.ride e (v,0)).1 + (difZ f.r.encode b d).2 • ((o).L (e).2) := by
  obtain ⟨_,z⟩ := r.safe h
  have i : (difZ f.guide.ride e (v,0)).1 = difZ f.guide.Z e (v,0) :=
    ((hol_ride z).hasDifZ _).fst.difZ.symm
  have w := r.holZ h
  rw [i,r.dif h]
  change _ = _ + _ • difZ f.guide.Z (f.r.encode b) (0,1)
  rw [←w.difZ_dir_smul,←w.difZ_dir_smul,←w.difZ_dir_add]
  congr 1
  exact Prod.ext (by simp [Crossing.labels (r.encode h),k]) (by simp)

variable [ShaftAPI]

theorem soar (d : Param K) (v : Vec K) (a : K) (k : f.r.pack d.1 = a • v)
    (n : bil ((o).g (e).2) ((o).L (e).2) (difZ f.guide.ride e (v,0)).1 = 0) :
    f.tone b d = a^2 * bil ((o).g (e).2) (difZ f.guide.ride e (v,0)).1 (difZ f.guide.ride e (v,0)).1 := by
  obtain ⟨_,z⟩ := r.active h
  have i : (o).g (e).2 = f.g (f.place b) := congrArg _ (r.match_place h)
  rw [Mold.tone,←i,r.fly h d v a k]
  exact null_slide (i.symm ▸ (r.stamp h).symm) z.frame.orth_ll n _ _

theorem angular :
    f.tone b (Mold.across,0) = (o).C (e).2 0 0 := by
  obtain ⟨_,z⟩ := r.active h
  have i : f.r.pack (Mold.across, (0:K)).1 = (1:K) • Mold.across := by
    simp [Rig.pack,Mold.across,Rig.form]
  rw [r.soar h _ _ _ i z.frame.orth_u,one_pow,one_mul]
  rfl

theorem radial :
    f.tone b (f.second (f.label b)) = f.r.s ^ 2 * (o).C (e).2 1 1 :=
  let ⟨_,z⟩ := r.active h
  r.soar h _ _ _ (f.pack_second _ r.rig.s_pos.ne') z.frame.orth_n

end Framed
end

/-! ## Tone of a journey -/

variable [Overcast] [GenericAPI.SizeTheory]

theorem safeFlip {r : Fare} {d : HK} {x : [Drop] → Vec K}
    (h : r.Good d) (k : r.Good x) (s : Bool) :
    r.Good (flip s (Matrix.vecCons d x)) := by
  apply FareCut.Fits.pi
  intro i
  cases s
  · fin_cases i
    · exact h
    · exact k.apply 0
    · exact k.apply 1
    · exact k.apply 2
  · fin_cases i
    · exact h.neg
    · exact k.apply 0
    · exact (k.apply 1).neg
    · exact (k.apply 2).neg

theorem unitGood {r : Fare} {x : [Drop] → Vec K} (h : Fell (x ⬝ᵥ x = 1)) :
    r.Good x := by
  apply FareCut.Fits.pi
  intro i
  refine Good.of_bound (.of_le (h.mono fun k => le_of_sq_le_sq ?_ (abs_nonneg _)))
  rw [sq_abs,sq_abs,one_pow,←k,sq]
  exact Finset.single_le_sum (f:=fun j => x j * x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)

variable {f : FactoryLine} {b : Point}
namespace Journey
variable [ArcTheory] [ElemTheory] (j : Journey f b)
include j

local notation "r" => j.fare
local notation "p" => f.r.p
local notation "w" => f.r.copy
local notation "Y" => f.place b

theorem n_pair : (r).Pair (f.course b).2.1 (orbit p w b).2.1 :=
  ⟨unitGood (j.passport.mono fun i => i.unit),j.tempo.tab.val.snd.fst⟩

theorem center_pair : (r).Pair (f.center b) 3 := by
  have d : (r).Good (orbit p w b).2.2 :=
    (j.center_lim.add ((j.tip_lim.sub j.center_lim).mul j.time.ch_wall) |>.add
      (j.vel_lim.mul j.time.sh_wall)).good
  have h : (r).Good (f.course b).2.2 :=
    (j.tempo.tab.snd.snd.symm.bill d).val.right
  have v := Pair.of_small (j.thin.mul_good h) FareCut.Fits.zero
  simpa only [add_zero] using! (show 3 ➝ᶜ 3 by rlim []).good.pair.add v

omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] in
theorem duration : Fell (Launcher.short b.2) := by
  unfold Launcher.short
  rlim [j.time]
  exact lt_of_le_of_lt j.window (by norm_num)

section
variable {d : Point} (h : j.fare.Good d)
include h
local notation "q" => orbitVar p w b d

theorem dif_pair : (r).Pair (difZ f.course b d) q := by
  refine (j.tempo.tab.dif h.pair).congr (.of_forall rfl) (j.duration.mono fun k => ?_)
  exact (dif_orbit p w HasDifZ.id k.expOk.1 k.expOk.2).difZ

theorem space_pair : (r).Pair (f.space b d) ((3:K) • (q).2.1) := by
  have i := (j.dif_pair h).snd
  have v := Pair.of_small (j.thin.mul_good i.snd.left) FareCut.Fits.zero
  simpa only [zero_smul,zero_add] using! (v.smul j.n_pair).add (j.center_pair.smul i.fst)

theorem model_pair : (r).Pair
    (bil (Round.schwarz Y) (difZ f.place b d) (difZ f.place b d))
    (9 * ((q).2.1 ⬝ᵥ (q).2.1) + (2/3 - 1) * (q).1^2) := by
  have three : 3 ➝ᶜ 3 := by rlim []
  have two : 2 ➝ᶜ 2 := by rlim []
  have u := j.space_pair h
  have v := j.center_pair
  have a := two.good.pair.div (v.sub two.good.pair) ((three.sub two).base (by norm_num))
  have c := (two.good.pair.div v (three.base (by norm_num))).sub Pair.one
  have e := (u.dotProduct u).add (a.mul ((j.n_pair.dotProduct u).pow 2))
  refine (e.add (c.mul ((j.dif_pair h).fst.pow 2))).congr ?_ (.of_forall ?_)
  · filter_upwards [j.passport,j.tempo.tab.hol] with _ k n
    exact (k.form n d).symm
  · intro
    rw [smul_dotProduct,dotProduct_smul,dotProduct_smul,orbit_tan]
    simp only [smul_eq_mul]; ring

theorem path : (r).Good (difZ f.place b d) := by
  refine (safeFlip (j.dif_pair h).fst.left (j.space_pair h).left j.south).congr ?_
  filter_upwards [j.surface,j.tempo.tab.hol] with _ k n
  rw [Mold.wind n,k]; rfl

omit h in
theorem slate :
    Fell (Round.Slate (K.real j.C) j.m f.r.s f.g Y) :=
  (j.serve.and j.passport).mono fun ⟨c,k⟩ => c.slate Y k.band

theorem tone : (r).Pair (f.tone b d) (9 * ((q).2.1 ⬝ᵥ (q).2.1) + (2/3 - 1) * (q).1^2) := by
  have g : (r).Pair (f.g Y) (Round.schwarz Y) :=
    ⟨(show 5 ➝ᶜ 5 by rlim []).good.bound (j.slate.mono fun k => k.norm),
      ((show 100 ➝ᶜ 100 by rlim []).good.mul_small j.thin).bound (j.slate.mono fun k => k.close)⟩
  have v := (j.path h).pair
  exact (v.dotProduct (g.mulVec v)).trans (j.model_pair h)

end

theorem angular_tone :
    f.tone b (Mold.across,0) ➝ᶜ 9 * Real.cos j.target ^ 2 := by
  have a : (r).Good Mold.across := by
    refine FareCut.Fits.pi fun i => ?_
    fin_cases i
    · exact FareCut.Fits.zero
    · exact Good.one
    · exact FareCut.Fits.zero
  apply (j.tone (a.prodMk FareCut.Fits.zero)).lim
  refine ((show 9 ➝ᶜ 9 by rlim []).mul (j.time.cos.pow 2)).congr (.of_forall ?_)
  intro
  simp [orbitVar,Mold.across,dotProduct_smul,smul_dotProduct,south_south,sq]
  rfl

theorem second : (r).Good (f.second (f.label b)) := by
  have v : (r).Good (f.crank (f.label b)).step := j.turns.step.val.left
  refine FareCut.Fits.prodMk (FareCut.Fits.pi fun i => ?_) FareCut.Fits.zero
  fin_cases i
  · exact v.apply 0
  · exact v.apply 1
  · exact (show K.sqrt 27 ➝ᶜ Real.sqrt 27 by rlim []).good.mul ((v.apply 2).sub
      ((j.sign_lim.good.mul (j.tiny j.pitch).good).mul (v.apply 0)))

theorem margin : Fell (-(f.g Y).det ∈ Set.Icc p p⁻¹) := by
  have i : Fell (p ≤ 0.5) := by rlim [j.p_lim]; norm_num
  filter_upwards [i,j.p_pos,j.slate] with _ a n k
  obtain ⟨x,y⟩ := abs_le.mp k.det
  exact ⟨a.trans (by linear_combination y),
    le_trans (by linear_combination x) (inv_anti₀ n a)⟩

end Journey

/-! ## Through trial times -/

variable [ArcTheory] [ElemTheory] [ShootAPI] [ShaftAPI]

/-- Framed on this ray segment. -/
structure Chime (f : FactoryLine) (b : Point) : Prop where
  field : Fell (b ∈ Launcher.field f.r.p)
  frame : Fell (∃ u, Framed f u)

namespace Chime
variable (c : Chime f b)
include c

local notation "x" => f.label b
local notation "o" => f.siren b
local notation "s" => f.r.s
local notation "t" => f.elapsed b
local notation "a" => f.lamp b

section
omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] [ShootAPI] [ShaftAPI]

theorem lit : Fell (f.Lit (f.r.encode b).1 x) :=
  (c.field.and c.frame).mono fun ⟨h,_,r⟩ => r.lit h

theorem index : Fell (t / a = (f.r.encode b).2) :=
  (c.field.and c.frame).mono fun ⟨h,_,r⟩ => r.visited h

theorem active : Fell (∃ u w, (o).Ready u w (t / a)) :=
  (c.field.and c.frame).mono fun ⟨h,_,r⟩ => by rw [r.visited h]; exact ⟨_,r.active h⟩

end

omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] [ShaftAPI] in
theorem launch : Fell (∃ u w, (o).Ready u w 0) := by
  refine c.active.mono fun ⟨_,_,k⟩ => ?_
  exact ⟨_,_,by simpa using k.guide.subtime («t»:=0) ⟨le_rfl,zero_le_one⟩,k.fringe,k.axes⟩

variable (j : Journey f b)
include j

theorem angular :
    (o).C (t/a) 0 0 / 9 ➝ᶜ Real.cos j.target ^ 2 := by
  have i := j.angular_tone.div (by rlim [] : 9 ➝ᶜ 9) (by norm_num)
  refine (i.change (by ring : 9 * Real.cos j.target ^ 2 / 9 = Real.cos j.target ^ 2)).congr ?_
  exact (c.field.and c.frame).mono fun ⟨h,_,r⟩ => by rw [r.visited h,r.angular h]

theorem radial :
    j.fare.Good (s^2 * (o).C (t/a) 1 1) :=
  (j.tone j.second).left.congr ((c.field.and c.frame).mono fun ⟨h,_,r⟩ => by
    rw [r.visited h,r.radial h])

omit c [ShaftAPI] [ShootAPI] in
theorem elapsed : t ➝ᶜ j.B * j.target :=
  j.elapsed.val.lim j.idealTime

omit [ShaftAPI] [ShootAPI] in
theorem time : Fell (|t| ≤ 1.2) := by
  have k := j.time.abs.le (by rlim [] : 1.17 ➝ᶜ 1.17) (c.field.mono fun h => h.2.le)
  rlim [elapsed j]
  rw [abs_mul,j.β_abs,one_mul]
  exact k.trans_lt (by norm_num)

omit [ShootAPI] in
theorem sample [ScreenAPI] {u : HK} (e : Fell (t = u)) : Sample (f.spot b) a u := by
  have n : j.m ^ 994 ➝ᶜ 0 := by simpa using j.tiny_m.pow 994
  refine ⟨_,lim_zero.mp n,?_⟩
  filter_upwards [e,c.lit,c.active,j.passport,j.serve,j.seed,j.short] with _ k i r m v w d
  obtain ⟨_,_,r⟩ := r
  rw [←k]
  have y := v.angle w d.four (Eq.refl f.g) m.ground.factor_ne i.initial r
  exact beat r y.1 rfl rfl rfl

variable {u : HK} {U : ℝ}

omit [ShaftAPI] [ShootAPI] in
theorem cuts (h : u ➝ᶜ U) (d : |U| ≤ 1) :
    ∃ z : HK, Chime f (b.1,z) ∧ z ➝ᶜ (U/j.B) ∧ Fell (f.elapsed (b.1,z) = u) := by
  let z : HK := u / f.beat x + f.r.start (b.1 1)
  have n : j.B ≠ 0 := abs_pos.mp (by rw [j.β_abs]; norm_num)
  have v := j.beat_at.val.lim j.south_lim
  have i : z ➝ᶜ U/j.B := ((h.div v n).add j.start_lim).change (add_zero _)
  have w : Fell (|z| < 1.17) := by
    rlim [i]
    rw [abs_div,j.β_abs,div_one]
    exact d.trans_lt (by norm_num)
  exact ⟨z,⟨(c.field.and w).mono fun k => ⟨k.1.1,k.2⟩,c.frame⟩,i,
    (v.fell_ne_zero n).mono fun k => by
      change f.beat x * (z - f.r.start (b.1 1)) = _
      rw [show z - f.r.start (b.1 1) = u / f.beat x by unfold z; ring]
      exact mul_div_cancel₀ _ k⟩

variable [ScreenAPI]

theorem readings (h : u ➝ᶜ U) (d : |U| ≤ 1) :
    Sample (f.spot b) a u ∧
    ((o).C (u/a) 0 0 / 9 ➝ᶜ Real.cos U ^ 2) ∧
    j.fare.Good (s^2 * (o).C (u/a) 1 1) := by
  obtain ⟨z,r,v,e⟩ := c.cuts j h d
  have k : |U/j.B| = |U| := by rw [abs_div,j.β_abs,div_one]
  let y : Journey f (b.1,z) := ⟨j.toPress,_,k.le.trans (d.trans (by norm_num)),v⟩
  have m : Real.cos (U/j.B) ^ 2 = Real.cos U ^ 2 := by
    rw [←Real.cos_abs,k,Real.cos_abs]
  exact ⟨r.sample y e, ((r.angular y).change m).congr (e.mono (fun g => by rw [g]; rfl)),
    (r.radial y).congr (e.mono (fun g => by rw [g]; rfl))⟩

variable [LensTheory]

theorem trial : Trial (f.spot b) a j.toMotor.speed j.panel := by
  have front := c.readings j CLim.one (by simp)
  have back := c.readings j CLim.one.neg (by simp)
  rw [Real.cos_neg] at back
  exact {
    zero := (c.readings j CLim.zero (by simp)).1
    plus := front.1
    minus := back.1
    start := j.start c.lit c.launch
    front := front.2.1
    back := back.2.1
    orthog := Motor.orthog c.lit c.launch
    radial := j.radial c.lit c.launch
    pos := j.panel_pos
    clock := j.factor_lim
    ne := abs_pos.mp (by rw [j.abs_speed]; exact j.freq_pos)
    rate := by
      rw [j.abs_speed]
      exact j.rate c.lit c.launch
        ((c.field.and c.frame).mono fun ⟨v,_,r⟩ => r.starts v) }

theorem rings : Fell (Ringing f.r.p o (f.r.encode b).2) :=
  (((c.trial j).ringing (c.sample j (.of_forall rfl)) (c.time j)
    j.p_pos (lim_zero.mp j.p_lim)).and c.index).mono fun ⟨v,e⟩ => e ▸ v

theorem kappa : j.fare.Good (s * (o).kappa) := by
  have m := (c.readings j CLim.one (by norm_num)).2.2
  let d : HK := (o).C (1/a) 1 1
  let q : HK := K.sqrt |s^2 * d|
  have i : j.fare.Good (1 + q) := Good.one.add (Good.sqrt (m.down (by unfold d; rgrow [])))
  have k : (o).kappa ≲ᶜ (1 + q) / s :=
    (c.trial j).bound_kappa
      (by unfold q; rgrow [j.s_pos,j.spin_lim.bound])
      (show d ≲ᶜ _ by unfold q; rgrow [j.s_pos])
  exact i.down (by rgrow [k,j.s_pos])

variable [Cluster]

theorem sounding (h : Treble j.fare) (k : Fell (ExactPrice 0 f.r.k)) :
    Fell (Sounding f b) := by
  filter_upwards [j.margin,c.rings j,j.twist h k c.lit,k,j.s_pos,h.cheap (c.kappa j)]
    with _ m r n v y z
  refine ⟨m,r,n,?_⟩
  rw [show (o).tv = f.r.k / s from f.tv ..]
  zprice [v,y,z]

end Chime

variable [ScreenAPI] [LensTheory]

attribute [-instance] Block.zoom
attribute [local instance] Cluster.grain
variable [Cluster] [Request] [Design] [Block] {C : ℝ} {t : Score}

theorem Aria.sound (a : Aria C t f)
    {u : [Drop] → ℝ} (r : Fell (Framed f u)) (w : Fell (b ∈ Course.sheet f.r.p)) :
    Fell (Sounding f b) := by
  have c : Chime f b := ⟨(r.and w).mono fun i => i.1.field_mem i.2,
    r.mono fun i => ⟨_,i⟩⟩
  obtain ⟨j,h⟩ := a.tour c.field
  exact c.sounding j h.tier.toTreble a.laser

/-! ## Final preparation -/

variable [Merlin.Table]

local infixl:60 " ◁ " => fell_imp.mp

theorem notes (h : ScaleTest C t) : Fell (Notes C t) := by
  have [Drop] : Nonempty (Mold K) := ⟨⟨⟨0,0,.plus,false,0,0,0,0⟩,0,Dials.zoom⟩⟩
  have a {f : FactoryLine} (j : Fell (Audition C t f)) : Aria C t f := ⟨h,j⟩
  have i := Fell.of_forall (Notes.mk (C:=C) (t:=t))
  refine i ◁ ?_ ◁ ?_ ◁ ?_ ◁ ?_ ◁ ?_ ◁ ?_
  · have book := Merlin.Table.decant Grain.p positive h.tiny
    have d : Fell (t.note (s 390) ≤ K.real Grain.p ^ 500 * K.real Grain.p ^ 500) := by
      simp only [TempoMap.note,←pow_add]
      rgrow [positive,h.faint (show 1 ≤ (s 390 : ℝ) by eprice []) (500+500)]
    filter_upwards [book,d] with _ m n
    intro _ _ ready
    exact ((m.page (pow_pos width_pos _) le_rfl).atlas ⟨_,_,⟨(t.valid.pos _).le,n⟩,ready⟩).sound
      (t.valid.pos _) (t.valid.zero ▸ t.valid.anti.antitone (by eprice []))
  · drip f j x v
    exact (a j).prime v
  · drip f j z v
    exact ((a j).lit v).and ((a j).chill v)
  · drip f j
    exact (a j).octave
  · drip f fee j r z w
    exact (a j).sound r w
  · drip f g δ j m v e
    exact Partner.sensitive ⟨a j,m,v,e⟩

end

/-!
# The wall pencils as unary and pair actors

Assuming our tour criteria (analytic estimates on the palettes)
we conclude unary and year-on-year pair obligations, and the
sharp trimming criterion.
-/

section
open Ultra ZoomCalc Stage Silo Stave
open scoped Grease

variable [Request] [Design] [Forecast] [Block] [Grain]
variable [PiecerAll]
variable [Zoom] [Desk] [Calendar] [AlmanacTables] [Bell]

/-! ## Putting on a wall costume -/

/-- Use the wall pencils at an eligible year. -/
structure Guest (y : Stagebill) (w : Copy) (a : Take) : Prop extends Soiree y where
  cast : atelier.cast
  role : a.role = .wall
  color : a.color = w.color
  bill : a.b = y.b

namespace Guest

variable {y : Stagebill} {w : Copy} {a : Take}

theorem reception (h : Soiree y) (c : atelier.cast) (r : a.role = .wall)
    (m : a.plays) (b : a.b = y.b) : Guest y (Copy.ofColor a.color) a :=
  ⟨h,c,r,(Copy.color_ofColor ((c.plays r).mp m)).symm,b⟩

variable (h : Guest y w a)
include h
local notation "Y" => y.b.toTicket

theorem copy : Copy.ofColor a.color = w := h.color.symm ▸ Copy.ofColor_color w
theorem cell : a.cell = seat w := by rw [Take.cell,h.role,h.color]; rfl

theorem ratio_eq : a.ratio = ratio Y w := by rw [Take.ratio,h.bill,h.cell]; rfl
theorem woven : a.half = weave y.b w := by
  rw [h.cast.half h.role,h.bill,h.copy,h.half]

theorem stripe : a.band = fun _ _ => y.b.hall.d ^ s 630 := by
  obtain ⟨_,k⟩ := h.card
  rw [h.cast.band h.role,h.bill,k]

theorem gear (o) : a.gear o = tariff Y w o := by
  rw [Take.gear,h.bill,h.cell,h.woven,h.role]
  rfl

theorem costume (o) :
    a.costume o = { gear := tariff Y w o
                    nom := y.b.nom
                    short := a.short
                    half := weave y.b w
                    h := cleared (tariff Y w o) } := by
  rw [Take.costume,h.gear,h.bill,h.woven]

theorem fare {o} (m : a.Pays y o) : FareBox y w o :=
  h.box w (h.role ▸ h.bill ▸ m.fees : Fees o _ _ _ a.crop _)

theorem solo [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.ShootAPI]
    [GenericTheory] [Geod.LensTheory] [Geod.ShaftAPI]
    [IntegrationTheory] [TransferTheory] [FilterTheory]
    {o} (m : a.Pays y o) : a.Solo o := by
  have d e := h.dress (h.fare m) (h.grand w e)
  obtain ⟨_,k⟩ := h.cast
  constructor
  · rw [h.costume,h.stripe]
    exact {
      fee := rfl
      broad e := (d e).broad
      duo := Dress.duo d (fun _ => rfl)
      metric _ _ := Eq.refl (y.b.nom _)
      lifts := LiftsOn.const _
      band _ := ⟨pow_pos h.pos _,(h.band (h.fare m)).1,(h.band (h.fare m)).2,.const _⟩ }
  · rw [h.costume]
    exact fun _ e => (d e).sharp
  · intro e v
    rw [Take.tau,h.bill,h.cell,h.woven]
    exact Eq.refl (wick Y w).tau
  · rw [h.woven,h.role,k,h.bill]
    simp only [Studio.piece,h.copy]
    exact fun link e => (h.reads_year (h.grand w e) link).2
  · rw [h.stripe,h.role,k,h.bill]
    exact fun _ _ _ _ _ => h.hall.d.pow _

/-! ## Reprise -/

variable [ArcTheory] [ElemTheory] [Drizzle.Theory]

theorem echo {v u i int e j t z}
    (m : Rotate.NomMatch i Set.univ (a.b.nom v) (a.b.nom u))
    (sight : Sighting e j i t z)
    (jump : int → IntK (t / (2*K.pi)) ∧ IntK (z / (2*K.pi))) :
    (a.half e v).reprise i int a.ratio (a.band v) (a.band u) (a.half j u)
      ((paint y.b w e).r.step z t) := by
  rw [h.woven,h.ratio_eq,h.stripe]
  rw [h.bill] at m
  exact (h.dupe h.toSwag rfl sight w v u).reprise
    (h.frame w e v).toPrinted (h.frame w j u).toPrinted (fun x => m (Set.mem_univ x))
    (h.snap w e v) jump _

theorem spin_echo {v u t z} (m : a.CanSpin v u t z) :
    a.Spin v u t z
      (fun e => (paint y.b w e).r.step (unflip e z) (unflip e t)) := by
  intro e
  rw [Bool.xor_false]
  apply h.echo m.1 (.az e t z)
  rintro ⟨i,rfl⟩
  cases e
  · exact ⟨i, by simp [unflip]⟩
  · exact ⟨by rw [unflip,ite_eq_left rfl, neg_div]; exact i.neg, by simp [unflip]⟩

theorem reprise : a.Reprise where
  spin _ _ _ _ m := ⟨_,h.spin_echo m⟩
  rev v u m := by
    refine ⟨fun e => (paint y.b w e).r.step 0 0, fun e => ?_⟩
    rw [Bool.xor_true]
    refine h.echo m.1 (.rev _ ?_) (by simp)
    intro x; rw [Rotate.Iso.pos_rev]; funext i; fin_cases i <;> rfl

end Guest

/-! ## Score -/

omit [Desk] [Calendar] [AlmanacTables] [Bell] in
theorem refresh (k : atelier.cast) {a b : Take} (r : a.role = .wall) (m : a.Same b) :
    a.Refresh b := by
  have t := m.role.symm.trans r
  constructor
  · unfold Take.stave
    rw [k.half r,k.half t]
    exact Eq.refl (K.real Grain.p ^ 8)
  · intro e _ _ _
    apply Take.Tip.of_eq
    · rw [k.half r,k.half t,m.color,e]
      intro; rfl
    · rw [k.band r,k.band t,e]

theorem score [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.ShootAPI]
    [GenericTheory] [Geod.LensTheory] [Geod.ShaftAPI]
    [IntegrationTheory] [TransferTheory] [FilterTheory] [Aperture] [Vista] [Rider]
    (k : atelier.cast) (h : ∀ {p : Province}, p.OK → Tour p) :
    Role.wall.Score where
  live _ hp _ y _ r _ m := (Guest.reception ((h hp).one y) k r m.plays m.eq).solo m
  refresh _ _ _ _ r m _ _ := refresh k r m
  reprise _ hp a r v := by
    obtain ⟨i,w,E⟩ := v.event
    let y : Stagebill := { i, w, b := a.b }
    exact (Guest.reception ((h hp).one (y:=y) E) k r v.plays rfl).reprise

/-! ## Status for other years -/

theorem Guest.status [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.ShootAPI]
    [GenericTheory] [Geod.LensTheory]
    {y : Stagebill} {a : Take} {w : Copy} (h : Guest y w a)
    (pl : ∀ e v c, Bright ((a.half e v).haze a.short c) →
      a.Places ((a.half e v).win.pos c)) (o) : a.RoleAt o where
  places := pl
  clad i := (by rw [h.role] at i; exact absurd i (by decide))
  surveyed _ _ := by
    let b := {a with crop := .lite}
    have hb : b.role = .wall := h.role
    left
    exact ⟨fun _ => by rw [h.cast.half h.role,h.cast.half hb],
      by rw [h.cast.band h.role,h.cast.band hb]⟩
  splendid _ _ := by
    rw [h.costume]
    intro v _ e _ _ _
    exact (h.grand w e).cut _ _ v _

/-! ## Duets -/

namespace Guest

variable {y z : Stagebill} {w : Copy} {a b : Take}
  (h : Guest y w a) (j : Guest z w b)
  (ch : Change y.b z.b) (step : Smooth y.b z.b)
local notation "Y" => y.b.toTicket
local notation "S" => y.b.slip
local notation "Z" => z.b.toTicket
local notation "μ" => pace Y w

include h

theorem width_lt : y.w < μ := h.width.trans_lt (lt_of_le_of_lt (by eprice [(S).pos]) (h.pace_lt w))

theorem budget : 6 * μ < (S).x * (S).page.v 216 := by
  have i : 10^100*μ < moveFee S := h.capital.moveFee_pitch (seat w)
  unfold moveFee at i
  eprice [i,(S).pos,h.gear_pos w]

theorem prices (e) : Low μ (paint y.b w e).r.w ∧ Low μ (paint y.b w e).r.ν := by
  have k := h.box w (.inl (h.audit.base .full _))
  have less := (div_le_self (k.cap.trans k.lift) (show (1:ℝ) ≤ 10^75 by norm_num)).trans k.ceiling
  exact ⟨h.wide.exactPrice.low.mono ((h.pay k).2.2.2.trans less),
    (h.exact _).low.mono ((h.pay k).2.2.1.trans less)⟩

include j ch step

theorem chorus : Chorus (paint y.b w) (paint z.b w) spinFee y.w μ μ (wick Y w) where
  pair i := {
    both := rfl
    copy := rfl
    side := rfl
    scale := h.thin.trans j.thin.symm
    pitch := rfl
    close v _ hz := High.sub_symm
      ⟨_,h.budget,(step w i v).pos _ (sheet_band width_pos hz)⟩
    singer := h.grand w i
    partner := { j.grand w i with
      price := (h.gear_pos w).le
      air x := (ch.width.hol x).mono (disc_anti (h.pace_lt w).le) }
    chord := h.width_lt.le
    drum := le_rfl }
  side _ := rfl
  wide i := (h.prices i).1
  ν i := (h.prices i).2
  turn i := (h.snap w i 0).turns
  τ := (h.cost w).low

theorem duets [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.ShootAPI]
    [GenericTheory] [Geod.LensTheory] [Geod.ShaftAPI]
    [IntegrationTheory] [TransferTheory] [FilterTheory] [Geod.MatchAPI]
    (i) : ∃ B, ∀ ⦃o⦄, a.Pays y o → b.Pays z o → a.Duet b o i B := by
  have c := h.chorus j ch step
  refine ⟨⟨true, fun _ => rigRoll (paint y.b w i).r (wick Y w).tau⟩, ?_⟩
  intro o m _
  constructor
  · have f := h.fare m
    have nn : 0 ≤ o.charge / 10^51 := div_nonneg (f.cap.trans f.lift) (by positivity)
    have cap : o.cap ≤ 5 * μ :=
      f.lift.trans (f.ceiling.trans (by linarith only [h.gear_pos w]))
    rw [h.costume,j.costume]
    exact {
      strong n := by cases n
      weak _ e := c.weak (add_nonneg nn nn) (wick Z w) e i
      tiled _ := rfl
      roll _ := uniform_roll _ _ _
      rolled _ e := c.rolled cap (wick Z w) _ _ e i
      holds _ := c.holds (wick Z w) _ i }
  · intro _ v u t d l r
    refine ⟨_,_,h.spin_echo l,j.spin_echo r,?_⟩
    dsimp only [Take.Agree]
    rw [h.woven,j.woven, ←(c.pair i).step]
    exact fun e _ _ g k m => c.concord g k m u
      (fun n => (paint y.b w n).r.step (unflip n d) (unflip n t))
  · rw [h.costume,j.costume]
    intro _ _ _ _ v _ e _ _ p q
    exact (h.grand w e).sync _ v p.stamp.1 q.stamp.1 _ _ _ _ e

end Guest

theorem Tour.duets [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.ShootAPI]
    [GenericTheory] [Geod.LensTheory] [Geod.ShaftAPI]
    [IntegrationTheory] [TransferTheory] [FilterTheory] [Geod.MatchAPI]
    [Aperture] [Vista] {p : Province} (h : Tour p) (k : atelier.cast)
    {g : Ensemble} (hg : g.OK p) {d a d' b t}
    (v : Versus g d a d' b) (r : a.role = .wall) (s : b.role = .wall)
    (c : a.color = b.color) (m : a.At (g.day d) t) (n : b.At (g.day d') t)
    (i) : ∃ B, ∀ ⦃o⦄, a.Pays (g.day d) o → b.Pays (g.day d') o → a.Duet b o i B := by
  rcases v with ⟨_,lt,_⟩ | ⟨pair,rfl,rfl,_⟩
  · rw [Take.cell,Take.cell,r,s,c] at lt
    exact (lt_irrefl _ lt).elim
  · have l := Guest.reception (h.one hg.y) k r m.plays m.eq
    rw [c] at l
    exact l.duets (Guest.reception (h.one hg.z) k s n.plays n.eq) (hg.pair pair).2.2
      (h.step hg pair) i

/-! ## Sharp rides -/

open Wax Heel Room Zinc

namespace Guest

variable {y : Stagebill} {w : Copy} {a : Take} (h : Guest y w a)
include h
variable {e : Bool} {o : Ext.Toll}
local notation "Y" => y.b.toTicket

theorem coating (m : a.Pays y o) (cap : o.cap = 0)
    {t : ℝ} (n : 0 ≤ t) (b : Calendar.dw * s 270 ≤ t)
    (avail : ∃ u, ∀ v, Lens.Shot.Solo u (a.gear o) (a.half e v).shot) :
    Glaze (paint y.b w e) spinFee y.w t (wick Y w) (mesh Y w) (tariff Y w o) where
  toDress := h.dress (h.fare m) (h.grand w e)
  pos := n
  guard := (h.exact (s 269.9)).low.mono (by eprice [b,Calendar.dw_nonneg])
  fee_wax := by
    change 10^10 * (o.charge / 10^75) ≤ pace Y w / 3
    linarith only [(h.fare m).ceiling,h.gear_pos w]
  cap := cap
  solo := by rw [h.gear,h.woven] at avail; exact avail

variable [Peaks] [Iron] [Factory]
variable {i : Seal} {c : Coupon} {μ : K} {X : Token} {d : Bool}

/-- Criteria in the palette. -/
def Clearances (p : Palette) (f : Wick K) (short : Bool)
    (i : Seal) (c : Coupon) (μ : K) (X : Token) (d : Bool) : Prop :=
  ∀ (x : Pin), i.charge c x → ∀ z, (p.mix x.1).place z = x.2 →
  p.r.Zone 44 1.149 z → Bright ((p.half f x.1).haze short (p.r.encode z)) →
    Weather p (i.T c) x.1 z ∧
    ∀ y, (i.frame c).pace x y → ∀ z', (p.mix y.1).place z' = y.2 →
      z' ∈ Course.sheet p.r.p → High (i.T c) (z'-z) →
        (y ∈ i.goal c μ X d x ↔ slip p.r (z.1 1) (z'.1 1))

theorem clearances (st : Factory.studio = atelier)
    (tr : Trimmed i c μ X d a e) :
    Clearances (paint y.b w e) (wick Y w) a.short i c μ X d := by
  dsimp only [Trimmed,Studio.place] at tr
  rw [st,h.bill,h.copy,h.chart,h.woven] at tr
  exact tr

omit h [Desk] [Calendar] [AlmanacTables] [Bell] [Factory] in
theorem coated_ride [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.ShootAPI]
    [GenericTheory] [Geod.LensTheory] [Geod.ShaftAPI]
    [IntegrationTheory] [TransferTheory] [FilterTheory]
    {p : Palette} {f : Wick K} {short : Bool} {σ width spool gear}
    (g : Glaze p σ width (i.T c) f spool gear)
    (pr : p.r.p = K.real Grain.p) (same : p.r.s = c.y.hall.s)
    (nr : i ≠ .roost)
    (clr : Clearances p f short i c μ X d) :
    Ride i c μ X d gear short (p.half f) (g.skid (i.T c)) := by
  let grid := (calm p.r (i.T c)).grid
  have fr : grid = .pace (i.frame c) := by
    simp only [grid,calm,same]
    rfl
  have eq : i.grid c μ = grid := by simp [Seal.grid,nr,fr]
  unfold grid at fr eq
  have test (l : Heel.Step) (lit : Bright ((p.half f l.1).haze short l.2))
      (cost : i.charge c (pin (p.charts f) l)) :=
    clr _ cost _ (congrArg Prod.snd (g.street_pin lit)).symm (g.zone lit)
      (by rw [g.encode_parse]; exact lit)
  constructor
  · rw [eq]
    intro l lit cost
    refine g.ticket lit (test l lit cost).1 ?_ ?_
    · intro x y
      exact eq ▸ y.1
    · intro v z hz dif near
      have pace := fr ▸ near
      exact (test l lit cost).2 _ pace z rfl hz dif
  · rw [eq]
    intro l lit cost b a m
    exact g.arc lit (test l lit cost).1 a m
  · intro _ _ _ _ a _
    exact Glaze.tile p f a
  · refine ⟨Grain.p,Grain.pos,?_⟩
    rw [←pr]
    exact fun _ lit _ => g.fast _ lit

theorem ride [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.ShootAPI]
    [GenericTheory] [Geod.LensTheory] [Geod.ShaftAPI]
    [IntegrationTheory] [TransferTheory] [FilterTheory]
    (st : Factory.studio = atelier)
    (thin : c.y.hall.s = season.s)
    (m : a.Pays y o) (cap : o.cap = 0)
    (n : 0 ≤ i.T c) (b : Calendar.dw * s 270 ≤ i.T c) (nr : i ≠ .roost)
    (avail : ∃ u, ∀ v, Lens.Shot.Solo u (a.gear o) (a.half e v).shot)
    (tr : Trimmed i c μ X d a e) :
    ∃ skid, Ride i c μ X d (a.gear o) a.short (a.half e) skid := by
  rw [h.gear,h.woven]
  exact ⟨_,coated_ride (h.coating m cap n b avail) rfl (h.thin.trans thin.symm)
    nr (h.clearances st tr)⟩

end Guest

end

/-!
# Promoting the wall studios

Use `atelier` with `Notes` for ambient estimates. The low-level wall
launches, as well as all the unary criteria on these pencils, are
available this way. After unary criteria across all layers, and
putting in the lens on each such eligible pencil, we also have
sharp rides for this studio under `Trimmed`.
-/

section
open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block]

theorem makeConservatory [ArcTheory] [ElemTheory] [GenericTheory] [Geod.Theory]
    [Geod.ScreenTheory] [Geod.LensTheory] [Merlin.Table] :
    Conservatory :=
  conservatory_of_cloud fun _ _ => notes

variable [Geod.RoundTheory]

@[instance_reducible]
def makeFactory [Conservatory] : Factory where
  rig g := letI := g; atelier
  permit := permit roundC
  prep := Conservatory.prepare roundC_lower

/-- Identification of the factory. -/
class Venue [Factory] : Prop where
  loom [Grain] : Factory.studio = atelier
  ready : Factory.permit = permit roundC

theorem makeVenue [Conservatory] : @Venue _ _ _ _ _ makeFactory :=
  letI := makeFactory
  ⟨fun {_} => rfl,rfl⟩

variable [Factory] [Venue] [Grain] [Margin]

omit [Margin] in
theorem use_atelier [PiecerAll] [Casting] : atelier.cast := Venue.loom ▸ Casting.cast

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell]
variable [Rider] [Province.Trust] [Cash]
variable [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.Theory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]

theorem run [AlmanacTables] [Zoom] [Desk] [Calendar] (h : Factory.booked)
    {p : Province} (hp : p.OK) : Tour p := by
  rw [Factory.booked,Venue.ready] at h
  have le : season.pow 1 ≤ K.real Margin.ceiling := by
    rw [season.one,←hp.depot.d_eq]
    exact hp.margin
  exact notes_tour hp (h _ le)

variable [Geod.LensTheory]

theorem makeBroker : Broker where
  lease h hp := Venue.loom.symm ▸ (run h hp).lease

variable [PiecerAll] [Casting] [Credit]

theorem makeKettle : Kettle where
  score := score use_atelier (run Credit.booked)

theorem makeInfuse : Infuse where
  years hp y r m pl :=
    (Guest.reception ((run Credit.booked hp).one y) use_atelier r m.plays m.eq).status pl _
  duets hp hg v := (run Credit.booked hp).duets use_atelier hg v

theorem makeTrim [Ember] [Peaks] [Zinc.Iron] : Trim where
  ride {_ _ _ _ p g _ _ _ d _ _ e} hp hg nr n b r cap m tr :=
    have day : (g.day d).OK p := by cases d; exact hg.y; exact hg.z
    have tour := run Credit.booked hp
    (Guest.reception (tour.one day) use_atelier r m.plays m.eq).ride Venue.loom
      (tour.one hg.y).thin m.pays cap n b nr
      ⟨_,fun v => ((Ember.dressed hp day m.pays).calm v).shot e⟩ tr

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Wall.Launcher.makeConservatory
  SmoothBranching.ADS.Ext.Relay.Wall.Launcher.makeFactory
  SmoothBranching.ADS.Ext.Relay.Wall.Launcher.makeVenue
  SmoothBranching.ADS.Ext.Relay.Wall.Launcher.makeBroker
  SmoothBranching.ADS.Ext.Relay.Wall.Launcher.makeKettle
  SmoothBranching.ADS.Ext.Relay.Wall.Launcher.makeInfuse
  SmoothBranching.ADS.Ext.Relay.Wall.Launcher.makeTrim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher
