module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff.Launch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Binnacle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.Scenario
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.DetAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Final annuli

From a finalization input we equip the belt with a glider
annulus: we run the engine on the input metric itself.
The resulting family will be used again at late stages,
when we want the glider estimates in a different zoom. For
this we use tests chosen now to enable running the engine again
in such a setting.

Supplies `Binnacle`.

* `Handle` (including metric and marks): inputs to run on.
  First, tests of bounds and smallness; then, ticket (`audit`
  to access the Newton regime); finally the engine's program
  test to clear the annulus (given vacuum).
* `Heating`: from finalization, preparing a handle and a
  warm run. Tickets, flight and relations to the original
  naked annulus all use finalization price vs the naked one:
  so does obtaining vacuum for the new solution, since pitches
  (even clipped) stay close. Origin still flexible.
* `Post.restart`, `reset`: extracting the inputs in late scenarios,
  including reading the marks and, thanks to our choice of smallness
  threshold, controlling belt geometry. Re-running.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

set_option genSizeOf false
set_option genInjectivity false

open Set Filter Stage Motor

namespace Skiff

variable [Request] [Design] [Block] [Ridge] [Loop]
variable {l : Lane}

/-- Raw engine inputs. -/
structure Handle where
  a : BeltR
  b : Boost ℝ
  g : MetricR
  m : Motor.Mark ℝ

namespace Handle
variable (u : Route l) (x : Handle)

def sheet := dress (ppR x.a x.b x.g)
def stock := manifest u x.a x.b x.sheet

def write [Board.Theory] := (x.stock u).write u.P x.g x.m

def quiet := x.a.pow (u.P.quiet .final)

/-- Tests of moderate handle values. -/
structure Bounds (H : ℝ) : Prop where
  ut : |x.b.ut| ≤ 2
  uz : |x.b.uz| ≤ 2
  vz : |x.b.vz| ≤ 2
  right : |x.m.Rmark| ≤ 2
  left : |x.m.Lmark| ≤ 2
  pitch : |x.m.p₀| ≤ H

def fixed := |x.m.pdag - x.m.p₀| ≤ x.quiet u / 8

def ticket := audit u x.a.len (x.a.pow u.P.depth) (x.a.met x.g) (ppR x.a x.b x.g)

/-- Test. -/
structure Armed (δ H : ℝ) (d : Program) : Prop extends x.Bounds H where
  fixed : x.fixed u
  small : x.a.pow εVal ≤ δ
  ticket : x.ticket u
  test : d.test H (x.stock u) x.g x.m

end Handle

section
variable [Zoom]

/-- Engine configuration. -/
structure Setup (l : Lane) where
  x : Hy Handle
  k : Magnitude
  b : Boost K
  m : Motor.Mark K

namespace Setup
variable (u : Route l) (s : Setup l)

abbrev a : Belt := ⟨s.k,l⟩
abbrev g : MetricK := shadowMetric s.x.g

def engine : Engine :=
  feed u s.k s.b s.g s.x.a s.x.b s.x.sheet

def ann [Board.Theory] : Ann K :=
  (s.engine u).form u.P .final s.m

structure Set (t : ℝ) : Prop where
  valid : s.k.Valid t
  belt : s.a.Link s.x.a
  boost : s.b.Link s.x.b
  mark : s.m.Link s.x.m
  fixed : Ev (s.x.fixed u)
  slip : Slip s.a u.big (t * DVal)
  raw : RateZ s.x.g (patch s.a u.big) (-(t * cost l .final)) (t * cost l .final)
  sym : Symmetries s.g (patch s.a u.big)

end Setup

variable {u : Route l} {s : Setup l} {t : ℝ}

namespace Setup.Set

local notation "w" => t * cost l Mode.final

theorem price (h : s.Set u t) : 0 ≤ w :=
  mul_nonneg h.valid.weight (cost_pos _ _).le

theorem patch_width (h : s.Set u t) : t * DVal ≤ w :=
  mul_le_mul_of_nonneg_left (cost_bank _ _) h.valid.weight

theorem pp_reads (h : s.Set u t) :
    Reads (s.k.pow u.P.depth) (s.x.a.pow u.P.depth) := h.belt.pow _

theorem paper (h : s.Set u t) (c : Calibrated u) :
    (s.engine u).Paper u.P t s.m s.x.g s.x.m where
  metric := rfl
  mark := h.mark
  center := (h.mark.pdag.sub h.mark.p₀).abs.le
    ((h.belt.pow _).div (.ofNat _) (by norm_num)) h.fixed
  rate :=
    let i := mul_le_mul_of_nonneg_left (room u.P .final).2 h.valid.weight
    (h.raw.mono (patch_mono c.sub_hull)).weaken (neg_le_neg i) i

variable [ArcTheory] [TransferTheory]

theorem cart (h : s.Set u t) : Rate w (patch s.a u.big) s.g :=
  (h.slip.cuts h.belt h.patch_width h.raw).1

theorem cuts (h : s.Set u t) : Cut w u.hull (s.a.met s.g) (s.x.a.met s.x.g) :=
  (h.slip.cuts h.belt h.patch_width h.raw).2

theorem pp (h : s.Set u t) : Cut w u.hull (s.b.pp s.a s.g) (ppR s.x.a s.x.b s.x.g) :=
  h.slip.cut_pp h.belt h.boost h.cuts

theorem audit (h : s.Set u t) (c : Calibrated u)
    (r : Rich u s.a.len (s.k.pow u.P.depth) (s.a.met s.g) (s.b.pp s.a s.g)) :
    Ev (s.x.ticket u) :=
  r.passes c h.price (len_reads h.belt) h.pp_reads h.cuts h.pp

variable [AxK.Theory]

theorem header (h : s.Set u t) (c : Calibrated u) :
    Header u.h w (s.b.pp s.a s.g) s.x.sheet := by
  apply dressed c.sound.safe h.price
  · exact ⟨fun _ hx => h.pp.draw _ (c.sub_hull hx), fun _ hx => h.pp.hol _ (c.sub_hull hx)⟩
  · exact fun _ hx => h.slip.paired h.sym s.b _ (c.sub_hull hx)

theorem fueled [GenericTheory] [Board.Theory] (h : s.Set u t) (c : Calibrated u)
    (tix : Ev (s.x.ticket u)) :
    (s.engine u).Fueled u.P t .final := by
  have p := pays c h.price (len_reads h.belt) h.pp_reads h.cuts h.pp tix
  exact (prime c h.valid h.belt h.boost h.sym h.cart p (h.header c)).fueled c

end Setup.Set
end

variable [Forecast] [Board.Theory] [Fleet] [Cap]

namespace Post

variable (p : Post l)

/-- Raw handle, given world, metric and choice of depth origin. -/
def raw (i : UIdx) (g : MetricR) (y : ℝ) : Handle :=
  letI := i
  ⟨BeltR.world i l, repBoost p.r.b, g,
    ⟨rep p.r.m.p₀,y,rep p.r.m.Rmark,rep p.r.m.Lmark⟩⟩

def fill (g : Hy MetricR) (y : Hy ℝ) : Hy Handle :=
  fun [i : UIdx] => p.raw i g y

def proto (g : Hy MetricR) : Hy (Ann ℝ) :=
  (p.fill g 0).write p.r.u

def test (δ : ℝ) (i : UIdx) (r : Ann ℝ) : Prop :=
  let x := p.raw i r.gCart r.pdag
  r = x.write p.r.u ∧ x.Armed p.r.u δ p.H p.d

end Post

variable {p : Post l}

section
variable [Zoom] {s : Setup l} {t δ : ℝ}

theorem Prepared.solution [ArcTheory] [TransferTheory] [GenericTheory] [AxK.Theory]
    (a : Prepared p) (h : s.Set p.r.u t) (m : Ev (s.x.Armed p.r.u δ p.H p.d))
    (o : Oracle s.a (s.ann p.r.u) (s.x.write p.r.u) (t * annWidth l)) :
    Clears s.a (s.ann p.r.u) (s.x.write p.r.u) (t * annWidth l) :=
  a.works.solves a.coal.one (h.fueled a.cal (m.mono (·.ticket))) (h.paper a.cal)
    (m.mono (·.test)) a.limit (a.patch_core _) o
end

omit [Board.Theory] [Fleet] [Cap] [Ridge] [Loop] in
theorem charges [Forecast.Ready] (l : Lane) :
    s 450 + 2 * toll l .final ≤ charge l 1.6 ∧
    charge l 1.59 ≤ charge l 1.6 - toll l .final ∧
    0 < firstF l ∧ firstF l ≤ charge l 1.59 := by
  cases l
  all_goals
    simp only [toll,cost,inputWidth,charge,firstF,Lane.startWt]
    exact ⟨by eprice [],by eprice [],by eprice [],by eprice []⟩

omit [Board.Theory] [Fleet] [Cap] [Ridge] [Loop] in
theorem quiet_ready [Forecast.Ready] (P : Pattern) :
    quiet .base P.lane = mon (P.quiet .final) ∧ P.quiet .final < charge P.lane 1.59 := by
  obtain ⟨l,u,m,q,n⟩ := P
  cases l
  all_goals
    simp only [Pattern.quiet,Pattern.Main,reduceCtorEq,ite_true,ite_false]
    exact ⟨rfl,by simp only [charge,firstF,Lane.startWt]; eprice []⟩

/-! ## Running with a finalization -/

def Post.start (p : Post l) (g : Hy MetricR) (y : Hy ℝ) : Setup l :=
  ⟨p.fill g y, .base, p.r.b, {p.r.m with pdag := K.of y}⟩

variable {g : Hy MetricR} {y : Hy ℝ}

omit [Board.Theory] [Fleet] [Cap] [Ridge] [Loop] [Forecast] [Request] [Design] [Block] in
theorem read_of_near [Zoom] {v q : K} {r t y : Hy ℝ}
    (a : Reads v r) (b : Reads q t) (h : Ev (|y - r| ≤ t)) :
    Reads (K.of y) y := by
  have m : Moderate (y - r) :=
    b.moderate.of_bound (.of_abs_le (h.mono fun i => i.trans (le_abs_self _)))
  have s := m.add a.moderate
  simp only [sub_add_cancel] at s
  exact s.reads

structure Heating (p : Post l) (g : Hy MetricR) (y : Hy ℝ) : Prop
    extends Prepared p where
  final : FinalSpec l g
  center : Ev (Binnacle.Centered (p.proto g) y)

namespace Heating

local notation "U" => p.r.u
local notation "S" => Post.start p g y

variable [Belt.Geometry]

theorem setup (h : Heating p g y) : (S).Set U 1 := by
  have belt : (S).a.Link (S).x.a := lane_link l
  have b := (belt.pow ((U).P.quiet .final)).div (.ofNat 8) (by norm_num)
  have j := (belt.pow ((U).P.quiet .final)).ev_pos (mon_pos _)
  have f : Ev ((S).x.fixed U) := by
    filter_upwards [h.center,j] with i hy q
    change y = (S).x.m.p₀ ∨ |y - (S).x.m.p₀| ≤ (S).x.quiet U / 100 at hy
    have pos : 0 < (S).x.quiet U := q
    change |y - (S).x.m.p₀| ≤ (S).x.quiet U / 8
    rcases hy with e|e
    · rw [e,sub_self,abs_zero]; positivity
    · exact e.trans (by linarith only [pos])
  have a : Reads (S).m.p₀ (S).x.m.p₀ := Reads.rep _
  exact {
    valid := core_valid
    belt := belt
    boost := repBoost_link _
    mark := ⟨a,read_of_near a b f,.rep _,.rep _⟩
    fixed := f
    slip := by rw [one_mul]; exact h.cal.slip
    raw := by rw [one_mul]; exact h.final.raw.mono (h.patch_big _)
    sym := sym_restrict h.final.symmetries (h.patch_big _)
  }

variable [Forecast.Ready]

omit [Belt.Geometry] in
theorem change_metric (h : Heating p g y) : Change U .final (charge l 1.6) (S).g p.r.g where
  enough := (charges _).1
  price x hx := by
    have v := h.final.close (h.patch_big _ hx)
    rw [h.boat] at v
    exact v

variable [TransferTheory] [ArcTheory] [GenericTheory] [AxK.Theory]

omit [Forecast.Ready] [GenericTheory] [AxK.Theory] in
theorem wharf (h : Heating p g y) : Wharf U .final (S).g where
  sym := h.setup.sym
  cartesian := by
    have v := h.setup.cart.toAdapted
    rw [one_mul] at v
    exact v
  weld := by
    have v := h.setup.cuts.adapted
    rw [one_mul] at v
    exact v

theorem booked (h : Heating p g y) : Booked U .final (S).b (S).g (S).x.sheet where
  toTender := h.sailed.change h.cal h.change_metric h.wharf
  head := by
    have v := h.setup.header h.cal
    rw [one_mul] at v
    exact v

theorem audit (h : Heating p g y) : Ev ((S).x.ticket U) :=
  h.setup.audit h.cal (h.booked.rich h.cal)

local notation "E" => Setup.engine U S

variable [FilterTheory]

theorem fly (h : Heating p g y) :
    Flying U .final (S).b (S).g (S).x.sheet ∧ Zones l (U).h (E).roll (S).m.p₀ :=
  h.sailed.carry h.booked h.cal h.change_metric h.sailed.zones

omit [FilterTheory] in
theorem sturdy (h : Heating p g y) : (E).Sturdy (U).P (K.real p.H) := by
  have m := h.change_metric.move h.cal h.sailed.toWharf h.wharf
  have i : (E).patch (U).P ⊆ patch (S).a (U).big := patch_mono h.cal.sub_hull
  apply Guard.sturdy
  · exact h.coal.guard.change fun x hx => m x (i hx)
  · exact fun _ hx => h.cal.slip.inv_bound h.wharf.sym h.coal.shield
      (fun _ => h.booked.silk.close) (i hx)

variable [Motor.Theory]

theorem awake (h : Heating p g y) :
    Ev ((S).x.Bounds p.H) := by
  have z := h.fly.2.amid
  have run : (E).Runs (U).P 1 .final (S).m := h.fly.1.runs h.cal z
  have b {v : K} {r : Hy ℝ} (t : Reads v r) (e : |v| ≤ 1) : Ev (|r| < 2) :=
    t.abs.ev_lt (.ofNat _) (e.trans_lt (by norm_num))
  have k := h.setup.boost
  have m := h.setup.mark
  filter_upwards [b k.ut run.ut,b k.uz run.uz,b k.vz run.vz,b m.R h.right,
    b m.L h.left,m.p₀.abs.ev_lt (.real _) h.coal.pitch]
    with i a b c d e f
  exact ⟨a.le,b.le,c.le,d.le,e.le,f.le⟩

theorem armed [IntegrationTheory] (h : Heating p g y) {δ : ℝ} (hp : 0 < δ) :
    Ev ((S).x.Armed U δ p.H p.d) := by
  have a := h.fly
  have lit := a.1.lit h.cal h.coal.toShineOn a.2.amid
  have t := a.1.thrust h.cal h.coal.toShineOn (m := (S).m) h.marks a.2
  have v := h.works.passes h.coal.one rfl (h.setup.fueled h.cal h.audit)
    (h.setup.paper h.cal) lit t h.sturdy
  have q : Shadows (mon εVal) 0 := ((Price.mon _).high (by price [])).shadows
  have b := (h.setup.belt.pow εVal).ev_lt (.real δ) (q.lt (.real _) hp)
  filter_upwards [h.awake,h.setup.fixed,b,h.audit,v]
    with _ i f d r w
  exact ⟨i,f,d.le,r,w⟩

theorem compare (h : Heating p g y) :
    Engine.Comparison (U).P ((S).ann U).toSpine (Fleet.naked l).spine (charge l 1.59) := by
  rw [Naked.spine,h.boat]
  obtain ⟨_,i,v,z⟩ := charges l
  exact h.sailed.compare h.fly.1 h.cal h.change_metric (m := p.r.m) (m' := (S).m)
    h.sailed.zones.amid h.fly.2.amid (v.trans_le z) i

theorem related (h : Heating p g y) :
    Related l ((S).ann U) (Fleet.naked l).spot where
  p₀ := by rw [h.boat]; rfl
  offR := by rw [h.boat]; rfl
  offL := by rw [h.boat]; rfl
  spot := rfl
  compare := h.compare.toCompare
  close := h.final.close
  boost := by rw [Naked.spine,h.boat]; rfl

theorem oracle (h : Heating p g y) :
    Oracle (S).a ((S).ann U) ((S).x.write U) (1 * annWidth l) := by
  intro _ _ _ _ _ X q
  let n := ((S).ann U).toSpine
  let b := (Fleet.naked l).spine
  apply h.final.vacuum
  change |b.pitch X - b.p₀| < 2 * quiet .base (U).P.lane
  rw [(quiet_ready (U).P).1]
  have t := ((h.compare.pitch X).high (quiet_ready (U).P).2).abs_lt (ExactPrice.mon _).low
  rw [abs_of_pos (mon_pos _), abs_sub_comm] at t
  have e : b.p₀ = n.p₀ := h.related.p₀.symm
  rw [e,two_mul]
  exact (abs_sub_le _ (n.pitch X) _).trans_lt (add_lt_add t q)

variable [Slope.Theory]

theorem recertify (h : Heating p g y) :
    Slope.Cert ((S).ann U).toSpine (Fleet.naked l).spot firstMenu (firstF l) := by
  have b : (Fleet.naked l).spine.Wide (Fleet.naked l).spot.pJ := by
    unfold Spine.Wide Naked.spine
    apply ((h.high.mono l.startWt_pos.le).shadows.abs).lt
      (show Shadows (Fleet.naked l).ann.wide (U).W by rw [h.boat]; exact .real _)
    rw [abs_zero]; exact h.cal.pos
  have v : ((S).ann U).toSpine.Wide (Fleet.naked l).spot.pJ := by
    unfold Spine.Wide
    rw [h.related.p₀,h.compare.wide]
    exact b
  obtain ⟨_,_,i,j⟩ := charges l
  obtain ⟨x,z,t⟩ := h.compare.freq v b
  exact Slope.Theory.stable i h.toLaunches.cert (x.mono j) (z.mono j) (t.mono j)

variable [IntegrationTheory]

theorem warm (h : Heating p g y) :
    Binnacle.Warm l (Binnacle.set (p.proto g) y) := by
  have c := h.solution h.setup (h.armed zero_lt_one) h.oracle
  rw [one_mul] at c
  change Binnacle.Warm l ((S).x.write U)
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals rw [c.shadow]
  · exact c.toEchoed
  · exact c.bow
  · exact c.chart
  · exact c.sound
  · exact h.related
  · exact h.recertify
  · rw [h.related.p₀]; exact h.high

omit [Slope.Theory] in
theorem tested (h : Heating p g y) {δ : ℝ} (hp : 0 < δ) :
    Ev (fun [i : UIdx] => p.test δ i (Binnacle.set (p.proto g) y)) :=
  (h.armed hp).mono fun b => ⟨rfl,b⟩

end Heating

end Skiff

/-! ## Eventual equality in specification of the annulus -/

section
variable [Zoom]

section
variable {R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  {A : Type} [Reps A R]
  {f g : Hy (R → S)} {U : Set A} {u v : ℝ}

theorem transport_rate (h : RateZ f U u v) (e : Ev (f = g)) : RateZ g U u v := by
  intro a ha x hx n
  obtain ⟨c,t⟩ := h ha hx n
  refine ⟨?_,.trans (.of_abs_le ?_) t⟩
  · filter_upwards [e,c] with _ h _; rwa [← h]
  · filter_upwards [e] with _ h; rw [h]

theorem transport_tame (h : TameZ f U) (e : Ev (f = g)) : TameZ g U := by
  intro a ha x hx n
  obtain ⟨c,t⟩ := h ha hx n
  refine ⟨?_,t.congr ?_⟩
  · filter_upwards [e,c] with _ h _; rwa [← h]
  · filter_upwards [e] with _ h; rw [h]

end

theorem Spine.Link.transport {b : Spine K} {r s : Hy (Spine ℝ)}
    (h : b.Link r) (e : Ev (r = s)) : b.Link s := by
  refine {
    p₀ := h.p₀.congr ?_
    wide := h.wide.congr ?_
    near := h.near.congr ?_
    quiet := h.quiet.congr ?_
    orient := h.orient.congr ?_
    a := h.a.congr ?_
    len := h.len.congr ?_
    red := h.red.congr ?_
    ut := h.ut.congr ?_
    uz := h.uz.congr ?_
    vz := h.vz.congr ?_
    gCart := h.gCart.congr_raw ?_
    chart := h.chart.congr_raw ?_
    pitch := h.pitch.congr_raw ?_
    ℓ := h.ℓ.congr_raw ?_
    τ := h.τ.congr_raw ?_
    dz := h.dz.congr_raw ?_
    Φ := h.Φ.congr_raw ?_
    Ω := h.Ω.congr_raw ?_
    unchart := h.unchart.congr_raw ?_
    k := h.k.congr_raw ?_
    gauss := h.gauss.congr_raw ?_
    ungauss := h.ungauss.congr_raw ?_
    A := h.A.congr_raw ?_
    B := h.B.congr_raw ?_
    C := h.C.congr_raw ?_
    ρ := h.ρ.congr_raw ?_
    ξ := h.ξ.congr_raw ?_ }
  all_goals exact e.mono (by intro i p; rw [p])

variable {b : Ann K} {r s : Hy (Ann ℝ)} {w : ℝ}

theorem Ann.Link.transport (h : b.Link r) (e : Ev (r = s)) : b.Link s where
  toLink := h.toLink.transport (e.mono (congrArg Ann.toSpine))
  pdag := h.pdag.congr (e.mono (congrArg Ann.pdag))
  offR := h.offR.congr (e.mono (congrArg Ann.offR))
  offL := h.offL.congr (e.mono (congrArg Ann.offL))
  door := h.door.congr (e.mono (congrArg Ann.door))

theorem transport_pitch (h : b.toSpine.PitchRaw w r.pitch)
    (e : Ev (r = s)) : b.toSpine.PitchRaw w s.pitch where
  plain := by filter_upwards [e,h.plain] with _ h _; rwa [← h]
  model := h.model.congr_raw (e.mono (by intro i p; rw [p]))
  rate := transport_rate h.rate (e.mono (by intro i p; rw [p]))

variable [Request] [Design] [Block] [Forecast] [Loop] [Ridge] [Cap] {a : Belt}

theorem Echoed.transport (h : Echoed a b r w) (e : Ev (r = s)) : Echoed a b s w :=
  { h with
    link := h.link.transport e
    pitch_raw := transport_pitch h.pitch_raw e
    metric_raw := transport_rate h.metric_raw (e.mono (by intro i p; rw [p])) }

end

namespace Skiff

variable [Request] [Design] [Block] [Forecast] [Loop] [Ridge]
  [Board.Theory] [Fleet] [Cap]

/-! ## Running in a late scenario -/

open Stage.Scenario

section
variable [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

omit [Board.Theory] [Fleet] in
theorem oracle {r : Hy (Ann ℝ)} {b : Ann K} (e : Ev (r = point.env.ann)) (k : Kicked) :
    Oracle belt b r 0 := by
  rintro t reg link pitch pad
  have v : ann = b := (Ann.shadow_congr e).symm.trans t
  rw [← v] at reg link pitch pad ⊢
  exact k.vacuum reg (link.transport e) (transport_pitch pitch e) pad

def Post.restart (p : Post lane) : Setup lane :=
  let x : Hy Handle := p.raw world point.env.ann.gCart point.env.ann.pdag
  ⟨x,mag,⟨K.of x.b.ut,K.of x.b.uz,K.of x.b.vz⟩,
    ⟨K.of x.m.p₀,K.of x.m.pdag,K.of x.m.Rmark,K.of x.m.Lmark⟩⟩

variable [Belt.Geometry]
local notation "δ" => Belt.Geometry.small.choose

theorem reset {p : Post lane} (a : Prepared p)
    (m : Ev (p.restart.x.Armed p.r.u δ p.H p.d)) (k : Kicked) (h : Desk.Late) :
    p.restart.Set p.r.u 0 := by
  have v := mag_valid
  rw [magWt, ite_eq_left h] at v
  have l : belt.Link p.restart.x.a := mag_link lane
  have t : belt.mag.ε ≤ K.real δ :=
    (l.pow εVal).le (.real _) (m.mono (·.small))
  have r := Belt.Geometry.small.choose_spec.2 belt 0 v t
  have fixed : Ev (p.restart.x.fixed p.r.u) := m.mono (·.fixed)
  have j : Reads p.restart.m.p₀ p.restart.x.m.p₀ :=
    (mod_bounded (m.mono (·.pitch))).reads
  have q := (l.pow (p.r.u.P.quiet .final)).div (.ofNat 8) (by norm_num)
  exact {
    valid := v
    belt := l
    boost := {
      ut := (mod_bounded (m.mono (·.ut))).reads
      uz := (mod_bounded (m.mono (·.uz))).reads
      vz := (mod_bounded (m.mono (·.vz))).reads }
    mark := ⟨j, read_of_near j q fixed,
      (mod_bounded (m.mono (·.right))).reads,
      (mod_bounded (m.mono (·.left))).reads⟩
    fixed := fixed
    slip := ⟨r,a.cal.hull_box _⟩
    raw := by rw [zero_mul, neg_zero]; exact k.raw.mono (a.patch_big _)
    sym := sym_restrict k.symmetries (a.patch_big _)
  }

theorem boot [ArcTheory] [TransferTheory] [GenericTheory] [AxK.Theory]
    {p : Post lane} (a : Prepared p)
    (h : Desk.Late) (k : Kicked) (t : Ev (p.test δ world point.env.ann)) :
    Binnacle.Clear belt point.env.ann 0 := by
  have e : Ev (p.restart.x.write p.r.u = point.env.ann) := t.mono (·.1.symm)
  have m : Ev (p.restart.x.Armed p.r.u δ p.H p.d) := t.mono (·.2)
  have t := a.solution (reset a m k h) m
  rw [zero_mul] at t
  have c := t (oracle e k)
  constructor
  all_goals rw [← Ann.shadow_congr e,c.shadow]
  · exact c.toEchoed.transport e
  · exact c.bow
  · exact transport_tame c.chart (e.mono (by intro i h; rw [h]))
  · exact c.sound

end

@[instance_reducible] def makeBinnacle [Dock] [Forecast.Ready] [Motor.Theory] [Slope.Theory]
    [Belt.Geometry] [ArcTheory] [TransferTheory] [GenericTheory] [AxK.Theory]
    [FilterTheory] [IntegrationTheory] : Binnacle where
  proto l := (Dock.post l).choose.proto
  test l := (Dock.post l).choose.test Belt.Geometry.small.choose
  metric _ _ := rfl
  warm {l g} y spec center := by
    have h : Heating (Dock.post l).choose g y := ⟨(Dock.post l).choose_spec,spec,center⟩
    exact ⟨h.warm,h.tested Belt.Geometry.small.choose_spec.1⟩
  boot h := boot (Dock.post _).choose_spec h

omit [Forecast] [Ridge] [Board.Theory] [Fleet] [Cap] in
theorem cruise [Permit] : Cruise where
  permit := Permit.order.le.trans (by price [])

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Glide.Skiff.makeBinnacle
  SmoothBranching.ADS.Ext.T.Glide.Skiff.cruise

end Skiff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
