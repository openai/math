module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Shade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.SignalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.BowAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Cable

A wire packet connection, on or off, with integral slip.
All potential routes for this timing (reception time and lot included
in the cable). Scheduling the crossings and preparing them for the
kernel, setting the readouts for accurate ink when needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false

-- Throughout this and subsequent files we keep blocks of prerequisites
-- together even when not used in every single lemma.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.LocalTools

section
open scoped Ultra.Grow
open Ultra Param Pass Geo Code Stab Cal Ch

local notation "ly" => Budget.level YY

structure Cable where
  g : Gate
  i : ℤ
  t : Terminal
  j : ℤ
  N : ℕ

namespace Cable
variable [Built] [Device] [Annual] [Ribbons] [UIdx] (c : Cable)

abbrev start := cal.time c.i
abbrev stop := cal.time c.j
abbrev src : Hb.Socket := .arm (.away c.g)
abbrev dst : Hb.Socket := .arm (.into c.t)
abbrev left := outFace c.g c.i
abbrev right := inFace c.t.gate c.j c.t.slot

abbrev τ := actual (cal.label c.i)
abbrev bank := c.g.outBank
abbrev h := c.τ.wave c.bank
abbrev Q := c.τ.Q c.bank
abbrev year (y : ℕ) := c.g.nextY y

def echo (r : ℕ) := c.i + r * (c.N : ℤ)
abbrev spark (p : Route) := Geo.stop p c.i c.N

def paths := layout.paths.filter fun p =>
  p.wire.src = c.g ∧ p.wire.dst = c.t ∧ c.j = c.echo (layout.len p.wire)

def mark (p : Route) (r : ℕ) : MarkPlan :=
  ⟨layout.span p r,c.echo r,c.echo (r+1),c.start,c.stop⟩

def leg [Rain] (p : Route) (r : ℕ) : Passlet where
  node := (layout.span p r).node layout.toCircuit
  left := Ribbons.cut (layout.span p r).src (c.echo r)
  right := Ribbons.cut (layout.span p r).dst (c.echo (r+1))
  bow := Rain.bow c.τ (layout.span p r) (c.echo r)
  δ := 0

variable [Ruler]

abbrev ii := Ruler.index c.src c.i
abbrev jj := Ruler.index c.dst c.j

/-- Index of cut at start of passage (or end). -/
def cut (p : Route) (r : ℕ) : ℕ :=
  ((if r ≤ tip p then Ruler.index (layout.span p r).src (c.echo r)
    else c.jj) - c.ii).toNat

end Cable

variable [Built] [Device] [Annual] [Scale]

structure Strung (c : Hy Cable) : Prop where
  emits : StampOn .logic c.g c.i
  slip : Ev (c.τ.N c.bank = c.N)
  paths : Ev c.paths.Nonempty

def Along (c : Hy Cable) (p : Hy Route) : Prop := Ev (p ∈ c.paths)

namespace Along

variable {c : Hy Cable} {p : Hy Route} {r : Hy ℕ} (a : Along c p)
include a

theorem road : Road p := filter_all _ => (Finset.mem_filter.mp ¡a).1

theorem src : Ev (p.wire.src = c.g) := filter_all _ => (Finset.mem_filter.mp ¡a).2.1

theorem dst : Ev (p.wire.dst = c.t) := filter_all _ => (Finset.mem_filter.mp ¡a).2.2.1

theorem time : Ev (c.j = c.echo (layout.len p.wire)) :=
  filter_all _ => (Finset.mem_filter.mp ¡a).2.2.2

theorem start : Ev ((layout.span p 0).src = c.src ∧ c.echo 0 = c.i) :=
  filter_all _ => ⟨congrArg (fun g => Hb.Socket.arm (.away g)) ¡a.src, by simp [Cable.echo]⟩

theorem finish :
    Ev ((layout.span p (tip p)).dst = c.dst ∧ c.echo (tip p + 1) = c.j) := by
  filter_upwards [a.dst,a.time] with _ d t
  unfold tip
  rw [layout.span_dst_last,d, Nat.sub_add_cancel (layout.len_pos _)]
  exact ⟨rfl,t.symm⟩

variable [BuiltOK]

theorem ok (hr : Ev (r ≤ tip p)) : Ev ((layout.span p r).Ok circuit) :=
  filter_all _ => (¡BuiltOK.valid).span_ok ¡a.road ¡(tip_iff.mp hr)

theorem island (r : Hy ℕ) : Ev ((layout.span p r).island = c.bank) := by
  filter_upwards [a.src,a.road.wire,BuiltOK.valid] with _ s w v
  rw [Span.island,circuit,layout.span_node,v.node_bank w,← v.bank w,s]

theorem bank (r : Hy ℕ) : Ev ((layout.link p r).src.bank = c.bank) := by
  filter_upwards [a.island r] with _ h
  rwa [Span.island,circuit,layout.span_node] at h

variable [Rain] [Ribbons]

theorem left : Ev ((c.leg p 0).left = c.left) :=
  a.start.mono fun s => by dsimp only [Cable.leg]; rw [s.1,s.2]; rfl

theorem right : Ev ((c.leg p (tip p)).right = c.right) :=
  a.finish.mono fun s => by dsimp only [Cable.leg]; rw [s.1,s.2]; rfl

omit a [Rain] [Ribbons] in
theorem spark_echo (c : Hy Cable) (p : Hy Route) (r : Hy ℕ) :
    Ev ((c.spark p r).echo = c.echo (r+1)) :=
  .of_forall (by intro; simp [Cable.spark,stop,Cable.echo])

omit a in
theorem at_spark (c : Hy Cable) (hr : Ev (r < tip p)) :
    Ev (farFace (c.spark p r) = (c.leg p r).right ∧
      (c.spark p r).face = (c.leg p (r+1)).left) := by
  filter_upwards [spark_echo c p r,tip_iff.mp hr] with _ e hr
  dsimp only [Cable.leg]
  rw [layout.span_dst p r hr,← e]
  exact ⟨rfl,rfl⟩

end Along

variable [DeviceOK] [BuiltOK] [Cal.Program] [AnnualOK]

namespace Strung
variable {c : Hy Cable} (h : Strung c)
include h

theorem route : ∃ p : Hy Route, Along c p := ev_exists.mp h.paths

theorem std : Std YY c.paths :=
  (BuiltOK.std_layout.map (fun l => (l.paths.powerset : Finset (Finset Route)))).of_mem_fs
    (.of_forall (Finset.mem_powerset.mpr (Finset.filter_subset ..)))

theorem live : Trial.Live c.τ := h.emits.alive.live

theorem wave : Wave c.h := ⟨h.live.wave_pos _,h.live.wave _⟩

theorem air : Airing c.τ c.start where
  alive := AliveYear.alive (h.emits.alive.congr (.of_forall (cal.year_time _).symm))
  ticket := .of_forall (by intro; rw [Cable.start,Calendar.cycle_time])

theorem order_echo :
    Ev (StrictMono c.echo ∧ c.echo 0 = c.i) := by
  filter_upwards [h.slip,h.live.pos c.bank] with _ n pos
  rw [n] at pos
  exact ⟨fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr h) (by exact_mod_cast pos)) _,by simp [Cable.echo]⟩

theorem order : Ev (c.i < c.j) := by
  obtain ⟨p,a⟩ := h.route
  filter_upwards [h.order_echo,a.time] with _ o t
  rw [← o.2,t]
  exact o.1 (layout.len_pos _)

theorem gap : (c.j:ℝ) - c.i ≲[ly] L := by
  obtain ⟨p,a⟩ := h.route
  have s := (BuiltOK.std_layout.map₂ a.road.std (fun l p => (l.len p.wire : ℝ))).level_bound
  have e : Ev ((c.j:ℝ) - c.i = layout.len p.wire * c.τ.N c.bank) := by
    filter_upwards [h.slip,a.time] with _ n t
    rw [n,t,Cable.echo]
    push_cast
    exact add_sub_cancel_left ..
  ugrow [s,h.live.N c.bank,e]

theorem near : NearTime c.start c.stop := by
  have e : Ev (c.stop - c.start = ((c.j:ℝ) - c.i) * cal.P) := .of_forall (sub_mul ..).symm
  unfold NearTime
  ugrow [h.gap,e,std_cal_P.level_bound]

variable {i : Hy ℤ}

theorem shift (hi : Ev (i ∈ Set.Icc c.i c.j)) :
    (i:ℝ) - c.i ≲[powb] 1 := by
  refine .trans (.of_le ?_ ?_) ((h.gap.mono level_le_powb).trans
    (h.live.ok.L_sub.1.mono sub_le_powb))
  · exact hi.mono fun h => sub_nonneg.mpr (by exact_mod_cast h.1)
  · exact hi.mono fun h => sub_le_sub (by exact_mod_cast h.2) le_rfl

theorem shift' (hi : Ev (i ∈ Set.Icc c.i c.j)) :
    (c.i:ℝ) - i ≲[powb] 1 :=
  .trans (.of_abs_le (.of_forall (abs_sub_comm ..).le)) (h.shift hi)

theorem cycle (hi : Ev (i ∈ Set.Icc c.i c.j)) : AliveCycle i :=
  h.emits.alive.shift (h.shift hi)

theorem end_mem : Ev (c.j ∈ Set.Icc c.i c.j) := h.order.mono fun o => ⟨o.le,le_rfl⟩

theorem receives : Stamp c.t.gate c.j where
  mem := by
    obtain ⟨p,a⟩ := h.route
    exact filter_all _ => (¡a.dst) ▸ layout.mem_terms.mp ¡a.road.dst
  alive := h.cycle h.end_mem

theorem bank : Ev (c.t.gate.bank = c.bank) := by
  obtain ⟨p,a⟩ := h.route
  exact filter_all _ => by
    rw [Cable.bank,← ¡a.src,← ¡a.dst]
    exact ((¡BuiltOK.valid).bank ¡a.road.wire).symm

variable {p : Hy Route} {r : Hy ℕ}

theorem echo (a : Along c p) (hr : Ev (r ≤ layout.len p.wire)) :
    Ev (c.echo r ∈ Set.Icc c.i c.j) := by
  filter_upwards [h.order_echo,a.time,hr] with _ o t r
  rw [← o.2,t]
  exact ⟨o.1.monotone (Nat.zero_le _),o.1.monotone r⟩

theorem echo_left (a : Along c p) (hr : Ev (r ≤ tip p)) :
    Ev (c.echo r ∈ Set.Icc c.i c.j) :=
  h.echo a ((tip_iff.mp hr).mono fun r => r.le)

theorem echo_right (a : Along c p) (hr : Ev (r ≤ tip p)) :
    Ev (c.echo (r+1) ∈ Set.Icc c.i c.j) :=
  h.echo a (tip_iff.mp hr)

theorem echo_spark (a : Along c p) (hr : Ev (r < tip p)) :
    Ev ((c.spark p r).echo ∈ Set.Icc c.i c.j) :=
  filter_all _ => by rw [¡(Along.spark_echo c p r)]; exact ¡(h.echo_left a hr)

theorem schedule (a : Along c p) (r : Hy ℕ) :
    Ev ((c.echo r : ℝ) + c.τ.N (layout.span p r).island = c.echo (r+1)) := by
  filter_upwards [h.slip,a.island r] with _ n e
  rw [e,n,Cable.echo,Cable.echo]
  push_cast
  rw [add_mul,one_mul,add_assoc]

end Strung

/-! ## Scheduling -/

section
variable [Schedule] [WriterMap] [ScheduleOK]
    {c : Hy Cable} {y : Hy ℕ}

theorem emit_slip {g : Hy Gate} {i : Hy ℤ} (e : Emit g i y) :
    Ev ((actual (cal.label i)).N g.outBank = cal.slip (g.nextY y)) := by
  have a := AliveCycle.on e.alive (e.powered (j := i) (by simp; ugrow [])).right
  exact filter_all _ => by rw [¡e.outBank]; exact ¡a.N

theorem scheduled (e : Ev (emit c.g c.i = some y))
    (n : Ev (c.N = cal.slip (c.year y))) :
    Ev (c.paths = routes c.g c.i c.t c.j y) := by
  filter_upwards [e,n,ScheduleOK.recv_iff] with _ e n law
  refine Finset.filter_congr fun p hp => and_congr_right fun s => and_congr_right fun _ => ?_
  rw [law _ (layout.mem_paths.mp hp),arrive,s,Cable.echo,n,e]
  exact (and_iff_right rfl).symm

theorem route_emit {g : Hy Gate} {t : Hy Terminal} {i j : Hy ℤ}
    (ne : Ev ((routes g i t j y).Nonempty)) : Ev (emit g i = some y) := by
  filter_upwards [ne,ScheduleOK.recv_iff] with _ ne law
  obtain ⟨p,a⟩ := ne
  obtain ⟨r,s,_,e⟩ := Finset.mem_filter.mp a
  rw [← s]
  exact ((law _ (layout.mem_paths.mp r) _ _ _).mp e).1

theorem strung_of_routes {g : Hy Gate} {t : Hy Terminal} {i j : Hy ℤ}
    (e : StampOn .logic g i) (ne : Ev ((routes g i t j y).Nonempty)) :
    Strung ⟨g,i,t,j,cal.slip (g.nextY y)⟩ := by
  have m := route_emit ne
  exact ⟨e,emit_slip ⟨e.alive,m⟩,filter_all _ => by
    rw [¡(scheduled (c := ⟨g,i,t,j,cal.slip (g.nextY y)⟩) m (.of_forall rfl))]
    exact ¡ne⟩

namespace Strung
variable (h : Strung c) (e : Ev (emit c.g c.i = some y))
include h e

theorem supply : Emit c.g c.i y := ⟨h.emits.alive,e⟩

theorem on : Trial.On c.τ (c.year y) :=
  h.emits.alive.on ((h.supply e).powered (j := c.i) (by simp; ugrow [])).right

theorem N : Ev (c.N = cal.slip (c.year y)) :=
  filter_all _ => Nat.cast_injective ((¡h.slip).symm.trans ¡(emit_slip (h.supply e)))

theorem paths_eq : Ev (c.paths = routes c.g c.i c.t c.j y) :=
  scheduled e (h.N e)

theorem h_eq : Ev (c.h = cal.h (c.year y)) :=
  filter_all _ => by rw [Cable.h,Cable.bank,¡(h.supply e).outBank]; exact ¡(h.on e).wave

theorem Q : Ev (c.Q = 0) :=
  filter_all _ => by rw [Cable.Q,Cable.bank,¡(h.supply e).outBank]; exact ¡(h.on e).Q

theorem gate_wave : Ev (gateH c.t.gate c.j = c.h) := by
  have e' := h.supply e
  have g := h.receives.alive.gateH_eq (e'.powered (h.shift h.end_mem)).right
    (filter_all _ => (¡h.bank).trans ¡e'.outBank)
  exact filter_all _ => (¡g).trans (¡(h.h_eq e)).symm

variable {p : Hy Route}

theorem journey_wave (a : Along c p) :
    Ev (c.h = cal.h (p.wire.src.nextY y)) :=
  filter_all _ => by rw [¡a.src]; exact ¡(h.h_eq e)

theorem inputs (a : Along c p) (r : Hy ℕ) :
    Ev (inputCycle p c.i y r = c.echo r) :=
  filter_all _ => by rw [inputCycle,¡a.src,Cable.echo,¡(h.N e)]

theorem arrival (a : Along c p) :
    Ev (arrive p.wire c.i y = c.j) :=
  filter_all _ => (¡(h.inputs e a (layout.len p.wire))).trans (¡a.time).symm

theorem reader (a : Along c p) :
    Ev (routeReader p c.i y = wireRead c.h c.start c.stop) :=
  filter_all _ => by rw [routeReader,¡(h.journey_wave e a),¡(h.arrival e a)]

end Strung
end

/-! ## Socket marks -/

open Ribbons

variable [Bench] [Stock] [Colors] [Ribbons] [RibbonsOK]

structure Cue (x : Hy Hb.Socket) (i : Hy ℤ) : Prop where
  cycle : AliveCycle i
  mem : Ev (x ∈ circuit.sockets)

namespace Cue

theorem left {g : Hy Gate} {i : Hy ℤ} (e : StampOn .logic g i) :
    Cue (.arm (.away g)) i := by
  refine ⟨e.alive,?_⟩
  filter_upwards [e.mem,e.shelf] with _ m s
  rw [circuit.arm_mem_sockets,circuit.away_mem_arms,circuit.mem_emitters]
  exact ⟨m,fun w => by simp [Gate.shelf,w] at s⟩

theorem right {t : Hy Terminal} {j : Hy ℤ} (e : Stamp t.gate j) :
    Cue (.arm (.into t)) j :=
  ⟨e.alive,filter_all _ => by
    rw [circuit.arm_mem_sockets,circuit.into_mem_arms,circuit.mem_terms]
    exact ¡e.mem⟩

theorem phase {a : Hy Hb.Arm} {i : Hy ℤ} (h : Cue (.arm a) i) :
    Ev ((cut (.arm a) i).phase (cut (.arm a) i).center = 0) :=
  filter_all _ => (¡(RibbonsOK.sharp h.cycle).phase_arm) a (circuit.arm_mem_sockets.mp ¡h.mem)

theorem mark_eq {a : Hy Hb.Arm} {i : Hy ℤ} (h : Cue (.arm a) i) :
    Ev ((cut (.arm a) i).center = mark a.gate i) :=
  filter_all _ => (¡RibbonsOK.timing.center_arm) a (circuit.arm_mem_sockets.mp ¡h.mem) i

variable {x : Hy Hb.Socket} {i : Hy ℤ} (h : Cue x i)
include h

theorem soft : SoftFace (cut x i) := RibbonsOK.soft h.cycle h.mem

theorem timing : Ev (cal.time i < (cut x i).center 0 ∧
    (cut x i).center 0 < cal.time (i+1)) :=
  filter_all _ => (¡RibbonsOK.timing.time_face) x ¡h.mem i

theorem near : NearTime (cal.time i) ((cut x i).center 0) := by
  refine .of_lim h.cycle.ok ?_
  unfold Lim
  uswap cycle_delay ((cut x i).center 0)
  exact h.timing.mono fun t => by rw [cal.cycle_eq_iff.mpr ⟨t.1.le,t.2⟩]

theorem alive : Alive ((cut x i).center 0) :=
  h.near.alive (AliveYear.alive (h.cycle.congr (.of_forall (cal.year_time _).symm)))

theorem location : InCh ((cut x i).center) :=
  ⟨h.alive, 0.130,.const _, filter_all _ => ⟨by norm_num [Rcpu],
    ((¡RibbonsOK.timing.rad_face) _ ¡h.mem _).le⟩⟩

variable [Ruler] [RulerColors]

theorem located : Ev (Ruler.Located x i ((cut x i).center 0)) :=
  filter_all _ => by
    rw [¡RibbonsOK.clean_center]
    exact (¡(RulerColors.located h.cycle.live.tiny)) x ¡h.mem i

theorem tick : Ev (|(cut x i).center 0 - Ruler.tick (Ruler.index x i)| ≤ Ruler.size/10) :=
  h.located.mono fun t => by
    have e := (abs_nonneg _).trans t.near
    linarith only [e,t.near]

end Cue

namespace Strung
variable {c : Hy Cable} (h : Strung c) {p : Hy Route} {r : Hy ℕ}
include h

theorem left : Cue c.src c.i := .left h.emits
theorem right : Cue c.dst c.j := .right h.receives

theorem order_centers : Ev (c.left.center 0 < c.right.center 0) :=
  filter_all _ => (¡h.left.timing).2.trans ((cal.time_strictMono.monotone
    (Int.add_one_le_iff.mpr ¡h.order)).trans_lt (¡h.right.timing).1)

theorem centers_near : NearTime (c.left.center 0) (c.right.center 0) :=
  h.left.near.symm.trans (h.near.trans h.right.near)

theorem cue_left (a : Along c p) (hr : Ev (r ≤ tip p)) :
    Cue (layout.span p r).src (c.echo r) :=
  ⟨h.cycle (h.echo_left a hr),(a.ok hr).mono fun w => w.src⟩

theorem cue_right (a : Along c p) (hr : Ev (r ≤ tip p)) :
    Cue (layout.span p r).dst (c.echo (r+1)) :=
  ⟨h.cycle (h.echo_right a hr),(a.ok hr).mono fun w => w.dst⟩

theorem site (a : Along c p) (hr : Ev (r < tip p)) :
    Site (c.spark p r) := by
  have cue : Cue (.link (c.spark p r).link .stable) (c.spark p r).echo :=
    ⟨h.cycle (h.echo_spark a hr),(h.cue_left a hr).mem⟩
  exact ⟨a.road.link hr,cue.alive⟩

theorem close (a : Along c p) (hr : Ev (r < tip p)) :
    Trial.Close (issue (c.spark p r)) c.τ := by
  have m := h.echo_spark a hr
  exact (h.cycle m).plate.close h.emits.alive.plate ((h.cycle m).adj (h.shift' m))

theorem passage_left [Rain] (a : Along c p) (hr : Ev (r ≤ tip p)) :
    max 0 (c.start - (c.leg p r).l) ≲[ly] 1 := by
  apply Budget.Bound.of_le (.of_forall (le_max_left ..))
  filter_upwards [(h.cue_left a hr).timing,h.echo_left a hr] with _ t m
  exact max_le zero_le_one ((sub_nonpos.mpr
    ((cal.time_strictMono.monotone m.1).trans t.1.le)).trans zero_le_one)

theorem passage_right [Rain] (a : Along c p) (hr : Ev (r ≤ tip p)) :
    max 0 ((c.leg p r).r - c.stop) ≲[ly] 1 := by
  refine .trans (.of_le (.of_forall (le_max_left ..)) ?_)
    std_cal_P.level_bound
  filter_upwards [(h.cue_right a hr).timing,h.echo_right a hr] with _ t m
  rw [cal.time_add_one] at t
  exact max_le cal.P_pos.le (sub_le_iff_le_add'.mpr (t.2.le.trans
    (add_le_add (cal.time_strictMono.monotone m.2) le_rfl)))

end Strung

/-! ## Wire frame -/

variable [Ruler] [Gait]

structure Taut [UIdx] (c : Cable) (G : Ch.Grid) : Prop extends Frame G c.ii c.jj where
  left : G.start = c.left.center 0
  right : G.stop = c.right.center 0

namespace Taut

variable [UIdx]

private theorem before (law : Ruler.Law) (x y : Hb.Socket) {i j : ℤ} (h : i < j) :
    Ruler.index x i < Ruler.index y j :=
  (lt_add_of_pos_right _ (by decide : (0:ℤ) < 2)).trans_le (law.order x y h)

private structure Here (c : Cable) (G : Ch.Grid) (x : Hb.Socket) (i : ℤ) (a : ℕ) : Prop where
  lo : c.ii ≤ Ruler.index x i
  hi : Ruler.index x i ≤ c.jj
  idx : a = (Ruler.index x i - c.ii).toNat
  time : (cut x i).center 0 = G.time a

variable {c : Cable} {G : Ch.Grid} (t : Taut c G) (p : Route)
include t

theorem first (s : (layout.span p 0).src = c.src ∧ c.echo 0 = c.i) :
    c.cut p 0 = G.lo := by
  rw [Cable.cut,ite_eq_left (Nat.zero_le _),s.1,s.2]
  exact t.toFrame.first

theorem last : c.cut p (tip p + 1) = G.hi := by
  rw [Cable.cut,ite_eq_right (Nat.lt_succ_self _).not_ge]
  exact t.toFrame.last

variable (law : Ruler.Law)
include law

private theorem inner {e : Link} {d : Hb.End} {i : ℤ} {a : ℕ}
    (lo : c.i < i) (hi : i < c.j)
    (loc : Ruler.Located (.link e d) i ((cut (.link e d) i).center 0))
    (idx : a = (Ruler.index (.link e d) i - c.ii).toNat) :
    Here c G (.link e d) i a := by
  have l := before law c.src (.link e d) lo
  have r := before law (.link e d) c.dst hi
  exact ⟨l.le,r.le,idx,by rw [idx,(t.toFrame.inner l r).2,loc.link rfl]⟩

private theorem slot [Rain] (order : c.i < c.j) (mono : StrictMono c.echo)
    (s : (layout.span p 0).src = c.src ∧ c.echo 0 = c.i)
    (e : (layout.span p (tip p)).dst = c.dst ∧ c.echo (tip p + 1) = c.j)
    {r : ℕ} (hr : r ≤ tip p)
    (l : Ruler.Located (layout.span p r).src (c.echo r)
      ((cut (layout.span p r).src (c.echo r)).center 0))
    (d : Ruler.Located (layout.span p r).dst (c.echo (r+1))
      ((cut (layout.span p r).dst (c.echo (r+1))).center 0)) :
    (G.Piece (c.cut p r) (c.cut p (r+1)) ∧
     (c.leg p r).l = G.time (c.cut p r) ∧ (c.leg p r).r = G.time (c.cut p (r+1))) ∧
    Ruler.Fits (G.sub (c.cut p r) (c.cut p (r+1)))
      (Ruler.index (layout.span p r).src (c.echo r))
      (Ruler.index (layout.span p r).dst (c.echo (r+1))) ∧
    (c.cut p r == G.lo) = (r==0) := by
  have o : c.ii < c.jj := before law _ _ order
  have atL : Here c G (layout.span p r).src (c.echo r) (c.cut p r) := by
    cases r with
    | zero =>
      rw [t.first p s,s.1,s.2]
      exact ⟨le_rfl,o.le,t.toFrame.first.symm,t.left.symm⟩
    | succ r =>
      rw [Cable.cut, ite_eq_left hr]
      rw [layout.span_src_succ] at l ⊢
      exact t.inner law (s.2 ▸ mono (Nat.succ_pos _))
        (e.2 ▸ mono (Nat.lt_succ_of_le hr)) l rfl
  have atR : Here c G (layout.span p r).dst (c.echo (r+1)) (c.cut p (r+1)) := by
    rcases hr.eq_or_lt with rfl|lt
    · rw [t.last,e.1,e.2]
      exact ⟨o.le,le_rfl,t.toFrame.last.symm,t.right.symm⟩
    · have sp := layout.span_dst p r (by unfold tip at lt; omega)
      change r+1 ≤ tip p at lt
      rw [sp] at d ⊢
      exact t.inner law (s.2 ▸ mono (Nat.succ_pos _)) (e.2 ▸ mono (by omega)) d
        (by rw [Cable.cut, ite_eq_left lt,layout.span_src_succ,law.link _ _ .unstable])
  have lt := before law (layout.span p r).src (layout.span p r).dst
    (mono (Nat.lt_succ_self r))
  refine ⟨⟨by rw [atL.idx,atR.idx]; exact t.toFrame.piece atL.lo lt atR.hi,
    atL.time,atR.time⟩,
    by rw [atL.idx,atR.idx]; exact t.toFrame.sub atL.lo lt atR.hi, ?_⟩
  rcases (Nat.zero_le r).eq_or_lt with q|q
  · rw [← q,t.first p s,BEq.rfl,BEq.rfl]
  · have l : c.ii < Ruler.index (layout.span p r).src (c.echo r) :=
      before law _ _ (s.2 ▸ mono q)
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,t.zero,atL.idx]
    omega

end Taut

/-! ## Set -/

/-- Shot parameters for scheduling a cable. -/
structure SetUp where
  n : Fld
  l : ℝ
  r : ℝ
  k : ℝ
  K : ℝ
  F : Sym
  G : Ch.Grid

namespace SetUp
variable [UIdx] (S : SetUp)

def rig (c : Cable) : Rig := ⟨S.l,S.r,S.n,S.F,S.G,1,c.start,c.τ,c.h,S.k⟩

def inkMode (c : Cable) : Prop := c.Q = 0 ∧ S.K = c.h⁻¹

abbrev plan [Rain] (c : Cable) (p : Route) (r : ℕ) :=
  (S.rig c).plan (c.leg p r)

abbrev scan [Rain] (c : Cable) (p : Route) (r : ℕ) :=
  (S.rig c).scan (c.leg p r) (c.cut p r) (c.cut p (r+1)) S.K

abbrev via [Rain] (c : Cable) (p : Route) (r : ℕ) :=
  (S.rig c).via (c.leg p r) (c.cut p r) (c.cut p (r+1)) S.K

end SetUp

variable [Graphite]

structure Staged (c : Hy Cable) (S : Hy SetUp) : Prop extends Strung c where
  sketch : Sketch S.n S.l S.r 0.129 0.130 S.F
  pitch : Pitch S.k S.K
  high : Ev (0.995 ≤ S.k)
  mesh : Mesh S.G (stage S.l S.r)
  taut : Ev (Taut c S.G)

variable [Master] [Drum] [SketchAPI] [RulerOK] [RulerColors] [Tempo]

theorem Strung.stage {c : Hy Cable} (h : Strung c)
    {n : Hy Fld} {l r k K : Hy ℝ} (showing : Showing n l r)
    (room : Ev (l+0.5 ≤ c.left.center 0 ∧ c.right.center 0 ≤ r-0.5))
    (pitch : Pitch k K) (high : Ev (0.995 ≤ k)) :
    ∃ (F : Hy Sym) (G : Hy Ch.Grid), Staged c ⟨n,l,r,k,K,F,G⟩ := by
  have ij : Ev (c.ii < c.jj) := filter_all _ => Taut.before ¡RulerOK.law _ _ ¡h.order
  obtain ⟨G,m,f⟩ := frame_grid ij room h.left.tick h.right.tick
  obtain ⟨F,s⟩ := exists_sketch showing (show Border 0.129 0.130 from
    ⟨.const _,.const _,.of_forall (by intro; norm_num [Rcpu])⟩)
  exact ⟨F,G,h,s,pitch,high,m,f.mono fun g => ⟨g.1,g.2.1,g.2.2⟩⟩

namespace Staged
open scoped Ultra.UPar
variable {c : Hy Cable} {S : Hy SetUp} (h : Staged c S)
include h

theorem rigged : Rigged (S.rig c) where
  sketch := ⟨_,_,h.sketch⟩
  origin := h.left.near.trans (h.sketch.showing.near (.of_mem (by
    filter_upwards [h.taut,h.mesh.good.fits] with _ t f
    change c.left.center 0 ∈ _
    rw [← t.left]
    exact ⟨f.lo_le,f.start_le_stop.trans f.le_hi⟩))).symm
  ticket := h.air.ticket
  mesh := h.mesh
  masks := .one
  wave := h.wave

variable [Scope] [Rain] [BowAPI] {p : Hy Route} {r : Hy ℕ}
    (a : Along c p) (hr : Ev (r ≤ tip p))
include a hr

theorem slot :
    Ev ((S.G.Piece (c.cut p r) (c.cut p (r+1)) ∧
      (c.leg p r).l = S.G.time (c.cut p r) ∧ (c.leg p r).r = S.G.time (c.cut p (r+1))) ∧
      Ruler.Fits (S.G.sub (c.cut p r) (c.cut p (r+1)))
        (Ruler.index (layout.span p r).src (c.echo r))
        (Ruler.index (layout.span p r).dst (c.echo (r+1))) ∧
      (S.rig c).impulse (c.cut p r) = (r==0)) :=
  filter_all _ => (¡h.taut).slot _ ¡RulerOK.law ¡h.order (¡h.order_echo).1
    ¡a.start ¡a.finish ¡hr ¡(h.cue_left a hr).located ¡(h.cue_right a hr).located

theorem runway : Runway (S.rig c) (c.leg p r) (c.cut p r) (c.cut p (r+1)) S.K := by
  obtain ⟨b,f⟩ := BowAPI.bright h.live (a.ok hr) (h.schedule a r)
  have l := h.cue_left a hr
  have d := h.cue_right a hr
  have cost := h.live.ok.rpow_le (a := 300*A) (b := 3*A) (by upar)
  exact ⟨(h.slot a hr).left,h.pitch,b,l.soft,d.soft,
    ((RibbonsOK.near_cycle l.cycle (h.shift' (h.echo_left a hr)) l.mem).mono cost).congr
      (.of_forall rfl) (f.left.mono Eq.symm),
    ((RibbonsOK.near_cycle d.cycle (h.shift' (h.echo_right a hr)) d.mem).mono cost).congr
      (.of_forall rfl) (f.right.mono Eq.symm)⟩

theorem marked (m : Ev (S.inkMode c)) :
    Pass.Marked (S.plan c p r) (S.scan c p r) (c.mark p r) where
  slot := ⟨a.ok hr,h.live,filter_all _ => by
    change c.τ.Q (layout.span p r).island = 0
    rw [¡(a.island r)]
    exact (¡m).1⟩
  schedule := h.schedule a r
  node := .of_forall rfl
  h := (a.island r).mono fun b => congrArg c.τ.wave b.symm
  freq := m.mono fun m => m.2
  imp := (h.slot a hr).right.right.mono fun e => e.trans (by
    change (r==0) = Pass.impulse (layout.span p r)
    cases r <;> rfl)
  bow := .of_forall rfl
  delta := .of_forall rfl
  masks := .of_forall rfl
  sketch := h.sketch
  ruler := (h.slot a hr).right.left
  order := h.order.mono fun o => (cal.time_strictMono o).le
  u := .refl _
  v := h.near
  left := h.passage_left a hr
  right := h.passage_right a hr

omit a hr

private theorem inner_bow {n : Hy Node} {g : Hy Bichar.Met} {δ : Hy ℝ} {b : Hy Bow}
    (u : Bright n g δ b)
    {x : Hy (V 4)} (hx : Close .fine x b.dst.center) :
    Ev (rad (sp x) ≤ 0.12895) := by
  have ok := h.live.ok
  have gap : Ev (|b.r 0 - b.l 0 - t * L| ≤ t * L) := by
    ugrow [u.duration,ok.one_strict_L,ok.L_pos,
      (show Std YY (t⁻¹) by upar).level_bound, show Ev (0 < t) by upar]
  have order : Ev (b.l 0 ≤ b.r 0) := gap.mono fun g =>
    sub_nonneg.mp ((add_neg_cancel _).symm.trans_le
      (le_sub_iff_add_le'.mp (abs_le.mp g).1))
  obtain ⟨_,_,p,m⟩ := u.full
  have e := (m 0 (p.mono fun p => by rw [norm_zero]; exact p.le)).1.atRight
  obtain ⟨_,_,j⟩ := u.inner
  have near := (hx.trans (show Close .fine (b.dst.loc 0) _ from u.dst.shift_zero).symm).sp
  have sm : Ev (|rad (sp x) - rad (sp (b.dst.loc 0))| ≤ 0.00005) := by
    simpa only [Real.norm_eq_abs] using (show Ev (‖rad (sp x) - rad (sp (b.dst.loc 0))‖ ≤ 0.00005)
      from by ugrow [near.rad.tiny])
  filter_upwards [order,j,e,sm] with _ o j e sm
  have z : rad (sp (b.dst.loc 0)) ≤ 0.1289 := by
    rw [Face.loc,sp_tx]
    change rad (b.outPos 0) ≤ _
    rw [← e]
    exact j.2 0 (by rw [norm_zero]; exact j.1.le) _ ⟨o,le_rfl⟩
  linarith only [z,(abs_le.mp sm).2]

/-- Border room for a receiving packet, via the last bow. -/
theorem inside {x : Hy (V 4)} (hx : Close .fine x c.right.center) :
    ∃ d : Hy ℝ, Std YY d ∧ Ev (rad (sp x) ≤ d ∧ d < 0.129) := by
  obtain ⟨p,a⟩ := h.route
  have w := h.runway a (.of_forall le_rfl)
  refine ⟨0.12895,.const _, (h.inner_bow w.bright (hx.trans ?_)).mono fun e =>
    ⟨e, by norm_num⟩⟩
  have tiny : hh ^ (3*(A:ℝ)) ≺[sub] 1 := h.live.ok.strict_rpow (by upar) (by upar)
  have eq : Ev ((c.leg p (tip p)).right.center = c.right.center) :=
    a.right.mono fun e => by rw [e]
  refine (Close.of_eq (eq.mono Eq.symm)).trans ?_
  change ‖_ - _‖ ≺[ly] 1
  ugrow [w.dst.center,tiny,level_le_sub]

end Staged

end

/-! ## Preparing a manifest

All routes, with clearance for tracing rays at a common wavelength,
and common resolution for identifying sparks.
-/

open Ultra Param Pass Geo Code Stab Cal Ch
open scoped ContDiff

local notation "ly" => Budget.level YY

structure Slide where
  pair : Image × ℝ
  ext : V 3 → V 3
  deriving Inhabited

structure Manifest where
  resolution : ℝ
  slide : Route → ℕ → Slide

variable [Built] [Device] [Annual] [Ribbons] [Rain] [Ruler] [Gait]

def Manifest.rail [UIdx] (m : Manifest) (c : Cable) (S : SetUp) (p : Route) : Rail where
  p := p
  h := c.h
  k := S.k
  via r := S.via c p r (m.slide p r).pair
  cut := c.cut p
  foc r := shape (c.spark p r)
  ext r := (m.slide p r).ext

variable [Scale] [Drum]

/-- Reserve a band wide enough at the left stamp (unit charge). -/
def Broad (d : Hy Crossing) (ζ : Hy ℝ) : Prop :=
  ∃ M : Hy ℝ, Ev (0 < M ∧ Factor M ‖sp d.src.stamp.k‖ 1) ∧ Clearance d (2*M) ζ

variable [Ink]

@[mk_iff]
structure Ready (c : Hy Cable) (S : Hy SetUp)
    (ζ : Hy ℝ) (p : Hy Route) (r : Hy ℕ) (u : Hy Slide) : Prop where
  broad : Broad (S.via c p r u.pair) ζ
  port : Port (S.scan c p r).src u.pair.2 u.ext
  ink : Ev (S.inkMode c) → TrueColor ((c.mark p r).target (S.plan c p r)) u.pair.1

def Exclusive (ζ : Hy ℝ) : Prop :=
  Radius ζ ∧
    ∀ {s t : Hy ℝ} {f : Hy Track} {p q : Hy Spark},
      Alive s → Travels g₀ s t f →
      Ev (p.Valid ∧ q.Valid ∧ p.echo = q.echo ∧
        p.time ∈ Set.Icc s t ∧ q.time ∈ Set.Icc s t) →
      Ev (p.gap f ≤ ζ ∧ q.gap f ≤ ζ) → Ev (p = q)

variable [Graphite]

structure Booked (c : Hy Cable) (S : Hy SetUp) (m : Hy Manifest) : Prop
    extends Staged c S where
  exclusive : Exclusive m.resolution
  ready {p : Hy Route} {r : Hy ℕ} :
    Along c p → Ev (r ≤ tip p) → Ready c S m.resolution p r (m.slide p r)

variable {c : Hy Cable} {S : Hy SetUp}

variable [DeviceOK] [BuiltOK] [Cal.Program] [AnnualOK] [Master] [SketchAPI]
  [Bench] [Stock] [Scope] [Colors] [RibbonsOK] [RulerOK] [RulerColors] [Tempo] [BowAPI]

namespace Staged
open scoped Ultra.LocalTactic

variable [CartoonAPI] [CartoonCloseAPI] [PassTheory] [Soundstage]
    (h : Staged c S)
include h

theorem exists_ready {ζ : Hy ℝ} (z : Radius ζ) {p : Hy Route} {r : Hy ℕ}
    (a : Along c p) (hr : Ev (r ≤ tip p)) :
    ∃ u : Hy Slide, Ready c S ζ p r u := by
  have b := h.runway a hr
  have l : ‖sp (S.scan c p r).src.stamp.k‖ ≐[ly] 1 := (Slope.freq b.left.sharp).center.1
  obtain ⟨M,s,e⟩ : ∃ M : Hy ℝ, Std YY M ∧
      Ev (0 < M ∧ Factor M ‖sp (S.scan c p r).src.stamp.k‖ 1) := by
    obtain ⟨d,s,p,u⟩ := Budget.bound_level_iff.mp l.1
    obtain ⟨d',s',_,u'⟩ := Budget.bound_level_iff.mp l.2
    refine ⟨_,s.map₂ s' max,?_⟩
    filter_upwards [p,u,u'] with _ p u u'
    rw [abs_one, abs_norm] at u u'
    exact ⟨p.trans_le (le_max_left ..),
      u.trans (mul_le_mul_of_nonneg_right (le_max_left ..) zero_le_one),
      u'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩
  have R : Radius (2*M) := ⟨s.map (2*·),e.mono fun g => mul_pos zero_lt_two g.1⟩
  have x := h.rigged.exposed b
  by_cases m : Ev (S.inkMode c)
  · obtain ⟨i,cl,t⟩ := h.rigged.choose_image b (PassTheory.marked x (h.marked a hr m)) R z
    obtain ⟨v,port⟩ := cl.port
    exact ⟨⟨i,v⟩,⟨_,e,cl⟩,port,fun _ => t⟩
  obtain ⟨i,cl,_⟩ := h.rigged.choose_image (extra := fun _ => True) b (PassTheory.image x) R z
  obtain ⟨v,port⟩ := cl.port
  exact ⟨⟨i,v⟩,⟨_,e,cl⟩,port,fun n => (m n).elim⟩

theorem book [Badges] [SparkAPI] : ∃ m : Hy Manifest, Booked c S m := by
  obtain ⟨ζ,s,t,ex⟩ := SparkAPI.exclusive
  obtain ⟨u,f⟩ := Local.choose (k := YY)
    (fun (x : Hy (Route × ℕ)) => Ready c S ζ x.1 x.2)
    (by simp only [Local₂,ready_iff]; show_local)
  exact ⟨⟨ζ,fun p r => u (p,r)⟩,h,⟨⟨s,t⟩,ex⟩,fun a hr =>
    f _ (a.road.std.map₂ (a.road.end_std.of_le hr) Prod.mk) (h.exists_ready ⟨s,t⟩ a hr)⟩

end Staged

namespace Booked
variable {m : Hy Manifest} {p : Hy Route} {r : Hy ℕ} (h : Booked c S m) (a : Along c p)
include h a

local notation "rail" => m.rail c S p

theorem broad (hr : Ev (r ≤ tip p)) : Broad ((rail).via r) m.resolution :=
  (h.ready a hr).broad

theorem spool (hr : Ev (r ≤ tip p)) : SpoolOK ((rail).via r).image.B :=
  let ⟨_,_,cl⟩ := h.broad a hr; cl.spool

theorem price (hr : Ev (r ≤ tip p)) :
    Ev (((rail).via r).D = Pass.price (r==0) c.h S.K (layout.node p.wire r)) := by
  change Ev (Pass.price ((S.rig c).impulse (c.cut p r))
    c.h S.K ((layout.span p r).node layout.toCircuit) = _)
  exact (h.slot a hr).right.right.mono fun e => by rw [e,layout.span_node]

theorem tariff (hr : Ev (r ≤ tip p)) : Tariff S.k (tax p r) ((rail).via r) := by
  let : Fact Scale.Ok := ⟨h.live.ok⟩
  have t : Tariff S.k (drop ((layout.span p r).node layout.toCircuit)) ((rail).via r) :=
    (h.runway a hr).tariff h.wave _
  simpa only [Circuit.span_node] using t

theorem port (hr : Ev (r ≤ tip p)) :
    Port ((rail).via r).src ((rail).via r).η ((rail).ext r) :=
  (h.ready a hr).port

theorem junction (hr : Ev (r < tip p)) :
    Ev (farFace (c.spark p r) = ((rail).via r).dst ∧
      (c.spark p r).face = ((rail).via (r+1)).src) :=
  Along.at_spark c hr

theorem stripe (hr : Ev (r < tip p)) :
    Stripe ((rail).via r) ((rail).via (r+1)) c.h S.k (tax p (r+1))
      ((rail).foc r) ((rail).ext (r+1)) where
  wave := h.wave
  high := h.high
  δ := .of_forall rfl
  tariff := h.tariff a hr
  port := h.port a hr
  patch := (h.site a hr).patch (h.junction a hr).left (h.junction a hr).right
    (h.port a (hr.mono fun u => u.le)).toRadius

theorem train : Train rail where
  road := a.road
  wave := h.wave
  high := h.high
  spool := h.spool a
  pitch _ := h.pitch
  port := h.port a
  price hr := (h.price a hr).mono fun e => ⟨rfl,e⟩
  stripe := h.stripe a
  m hr := (h.site a hr).local_lens.mono fun e => e.m
  tail hr t := filter_all _ => by
    by_contra e
    exact site_tail ¡t ((¡(h.site a hr).local_lens).operation (not_and_or.mp e))

theorem defocus (hr : Ev (r < tip p)) : ((rail).foc r).defocus - c.Q ≺[powb] 1 := by
  let : Fact Scale.Ok := ⟨h.live.ok⟩
  uswap compare_defocus (h.site a hr).live (h.close a hr) (a.road.link hr)
  exact (a.bank r).mono fun e => by rw [e]; rfl

theorem src : Ev (((rail).via 0).src = c.left) := a.left

theorem dst : Ev (((rail).via (tip p)).dst = c.right) := a.right

theorem cut_zero : Ev ((rail).cut 0 = S.G.lo) :=
  filter_all _ => (¡h.taut).first _ ¡a.start

theorem cut_end : Ev ((rail).cut (tip p + 1) = S.G.hi) :=
  h.taut.mono fun t => t.last _

theorem powered (on : Ev (S.inkMode c)) : Powered rail where
  toTrain := h.train a
  band _ := on.mono fun m => m.2
  zero hr := by
    uswap h.defocus a hr
    exact on.mono fun m => by rw [m.1,sub_zero]

variable [Schedule] [WriterMap] [ScheduleOK]

theorem journey (on : Ev (S.inkMode c)) {y : Hy ℕ} (e : Ev (emit c.g c.i = some y)) :
    JourneyOK S.n c.i y p (rail).journey := by
  let : Fact Scale.Ok := ⟨h.live.ok⟩
  apply (h.powered a on).journey
  · exact filter_all _ => (¡(h.src a)).trans
      (congrArg (fun g => outFace g c.i) (¡a.src).symm)
  · exact h.journey_wave e a
  · intro r hr s d
    uswap (h.ready a hr).ink on s d
    filter_upwards [h.inputs e a r,h.reader e a] with _ i j
    rw [show (rail).p = p from rfl,i,j]; rfl
  · intro r hr
    obtain ⟨_,patch,mk⟩ := (h.stripe a hr).patch
    exact (compare_phase (h.site a hr).live h.live (h.close a hr) (a.road.link hr)
      (filter_all _ => by rw [¡(a.bank r)]; exact (¡on).1) h.wave patch.toRadius mk).2

end Booked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
