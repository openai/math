module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Tests
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondEncounter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSkyAPI

/-!
# Spacetime of taps

Lemmas on placement, openness, and repetition. In particular:

* central events can be chained chronologically with arbitrarily
  large gaps, and the ordering persists to perturbations;
* placement including its horizon-exit margin persists too;
* absence of unwanted contacts for an interaction is an open
  condition despite testing every lag;
* layout geometry tiles;
* the final tap row of a local plan, plus the paint condition,
  already globally qualifies as a lineup (`Base.defensible`).

For defensibility we need:
* the paint condition for record separation (for different
  nodes; a node's own echo records are automatically different);
* chronological ordering of nodes ⇒ no vertex links by the cone
  hypothesis, and a meeting of rays would have to be between vertex
  times (but there we've already avoided all contacts);
* achronality on exit – again by the cone geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false
set_option synthInstance.maxSize 512

public section
noncomputable section

open Set Filter Topology
open scoped Accelerate FastAdditive

open Cyl Kernel

variable {c : Source.Config} {s : Station c} {R : ℝ}

variable {x y : X 4} {p q : Tap}

lemma Tap.cv_port {r : ℋ Tap} (h : Cv r p) : Cv r.port p.port :=
  h.fst_nhds.prodMk_nhds h.snd_nhds.fst_nhds

lemma Tap.cv_time {r : ℋ Tap} (h : Cv r p) : Cv r.time p.time :=
  tendsto_pi_nhds.mp h.fst_nhds _

lemma Tap.port_shift (p : Tap) (a : ℝ) : (p.shift a).port = p.port.shift a := rfl

lemma Tap.shift_rad (p : Tap) (a : ℝ) : rad (p.shift a).1 = rad p.1 :=
  rad_echo .inner _ _

lemma Tap.shift_zero (p : Tap) : p.shift 0 = p :=
  Prod.ext (echo_zero .inner _) rfl

lemma Tap.shift_add (p : Tap) (a b : ℝ) : p.shift (a+b) = (p.shift b).shift a :=
  Prod.ext (echo_add .inner _ _ _) rfl

lemma cv_port_shift {r : ℋ Port} {p : Port} (h : Cv r p) (a : ℝ) :
    Cv (r.shift a) (p.shift a) :=
  (h.fst_nhds.add_const _).prodMk_nhds h.snd_nhds

private lemma step_zero (s : Station c) (x : X 4) : s.step 0 x = x := by
  simp [Station.step]

lemma Comparable.symm (h : Comparable s x y) : Comparable s y x := Or.symm h

lemma Comparable.ne_time (h : Comparable s x y) : x 0 ≠ y 0 :=
  Or.elim h (fun g => g.time.ne) (fun g => g.time.ne')

lemma Comparable.before (h : Comparable s x y) (lt : x 0 < y 0) : Before s x y :=
  Or.resolve_right h (fun g => lt.not_gt g.time)

lemma Placed.mem (hp : Placed s R p) : p.1 ∈ tube R := hp.ordinary.1.rad.le

lemma Placed.pos (hp : Placed s R p) : 0 < p.time := hp.start.time
lemma Placed.lt (hp : Placed s R p) : p.time < s.L := hp.stop.time

lemma tube_near (hx : rad x < R) : tube R ∈ 𝓝 x := by
  rw [← mem_interior_iff_mem_nhds, tube_interior]
  exact hx

namespace Base
open scoped EvRW
variable (hs : Base s R)
include hs

lemma pos : 0 < s.L := hs.good.bg.geometry.geo.pos

lemma late : Tendsto (fun n : ℕ => n * s.L) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const hs.pos

lemma small : R < 1 := hs.lobby.small.trans (by norm_num)

lemma center (t : ℝ) : X.cons t (0 : X 3) ∈ tube R := by
  rw [tube_mem, rad_cons, len_zero]
  exact hs.lobby.pos.le

lemma zero : (0 : X 4) ∈ tube R := X.cons_zero_zero ▸ hs.center 0

lemma mem_one (hx : x ∈ tube R) : x ∈ tube 1 :=
  (tube_mem.mp hx).trans hs.small.le

lemma near_one (hx : x ∈ tube R) : tube 1 ∈ 𝓝 x :=
  tube_near ((tube_mem.mp hx).trans_lt hs.small)

lemma continuous : ContinuousOn (s.G .inner) (tube 1) :=
  fun x hx => (hs.lobby.cone.good.good _ x hx).smooth.continuousAt.continuousWithinAt

/-! ### Chronology -/

lemma vertical {a b : ℝ} (hx : x ∈ tube R) (lt : a < b) :
    Before s (echo .inner a x) (echo .inner b x) := by
  have line := hs.lobby.cone.vertical (X.tail x) hx 1
  rw [echo, echo, ← X.cons_tail x, ← X.cons_add, ← X.cons_add, add_zero]
  exact hs.lobby.cone.ch_line line (add_lt_add_right lt _)

lemma central {a b : ℝ} (lt : a < b) : Before s (X.cons a 0) (X.cons b 0) := by
  simpa only [echo, zero_add] using hs.vertical hs.zero lt

lemma central_join {a b : ℝ} (le : a ≤ b)
    (h : Before s x (X.cons a 0)) (k : Before s (X.cons b 0) y) : Before s x y := by
  rcases le.lt_or_eq with lt | rfl
  · exact (h.trans (hs.central lt)).trans k
  · exact h.trans k

lemma eventually_ch (hx : x ∈ tube R) :
    ∀ᶠ t in atTop, ∀ y ∈ tube 1, y 0 = t → Before s x y :=
  hs.enhanced.central.eventually_ch hs.lobby.cone.toBiAttractor
    (hs.lobby.cone.pass x hx).inside

lemma before_persist {u v : ℋ (X 4)} (h : Before s x y)
    (hx : x ∈ tube R) (hy : y ∈ tube R) (hu : Cv u x) (hv : Cv v y) :
    Ev (Before s u v) := by
  obtain ⟨U, hU, V, hV, h⟩ := h.near hs.continuous
  rw [nhdsWithin_eq_nhds.mpr (hs.near_one hx)] at hU
  rw [nhdsWithin_eq_nhds.mpr (hs.near_one hy)] at hV
  exact ((hu.ev hU).and (hv.ev hV)).mono fun hc => h _ hc.1 _ hc.2

lemma comparable_persist {u v : ℋ (X 4)} (h : Comparable s x y)
    (hx : x ∈ tube R) (hy : y ∈ tube R) (hu : Cv u x) (hv : Cv v y) :
    Ev (Comparable s u v) := by
  rcases h with h | h
  · exact (hs.before_persist h hx hy hu hv).mono fun h => .inl h
  · exact (hs.before_persist h hy hx hv hu).mono fun h => .inr h

lemma before_shift (h : Before s x y) (n : ℤ) :
    Before s (s.step n x) (s.step n y) := by
  have one {a b : X 4} (hab : Step (s.G .inner) a b) :
      Step (s.G .inner) (s.step n a) (s.step n b) := by
    refine ⟨(echo_tube (s := .inner)).mpr hab.start,
      (echo_tube (s := .inner)).mpr hab.stop, ?_⟩
    intro t ht
    have he := (hs.good.bg.geometry.geo.periodic .inner).int_mul n
    rw [Station.step, Station.step, add_sub_add_right_eq_sub, add_right_comm, he]
    exact hab.time t ht
  induction h with
  | single h => exact Relation.TransGen.single (one h)
  | tail _ h ih => exact Relation.TransGen.tail ih (one h)

lemma shift_start (hp : Placed s R p) (n : ℤ) :
    Before s (X.cons (n*s.L) 0) (s.step n p.1) := by
  have h := hs.before_shift hp.start n
  rw [Station.step, zero_add] at h
  exact h

lemma shift_stop (hp : Placed s R p) (n : ℤ) :
    Before s (s.step n p.1) (X.cons ((n+1)*s.L) 0) := by
  have h := hs.before_shift hp.stop n
  rw [Station.step, Station.step, ← X.cons_add, zero_add] at h
  rw [add_mul, one_mul, add_comm]
  exact h

lemma between (hp : Placed s R p) (hq : Placed s R q) {m n : ℤ} (hlt : m < n) :
    Before s (s.step m p.1) (s.step n q.1) :=
  hs.central_join (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hs.pos.le)
    (hs.shift_stop hp m) (hs.shift_start hq n)

lemma before_later (hp : Placed s R p) (hq : Placed s R q)
    {n : ℕ} (hn : 0 < n) : Before s p.1 (q.shift (n*s.L)).1 := by
  have h := hs.between hp hq (show (0:ℤ) < n by exact_mod_cast hn)
  rw [step_zero, Station.step, Int.cast_natCast] at h
  exact h

variable [c.Ready] {r : Port}

/-! ### Axes -/

lemma glass_smooth (hx : x ∈ tube R) : TemporalAt ⊤ s.glass x :=
  hs.lobby.glass_temp (p := (x, 0)) hs.good hx

lemma axis_good (hp : Placed s R p) : (p.axis s).GoodAt s.glass p.time :=
  Axis.good_atPoint (Eventually.mono (tube_near hp.ordinary.1.rad)
    (fun _ hx => hs.glass_smooth hx))

lemma axis_pos (hp : Placed s R p) : (p.axis s).pos p.time = p.1 :=
  Axis.pos_atPoint ((hs.glass_smooth hp.mem).of_le le_top)

/-! ### Time of horizon crossing -/

lemma reach_gt (hr : r.1 ∈ tube R) (hne : r.2 ≠ 0) : r.time < s.reach r :=
  (hs.lobby.aim_pilot hs.good hr hne).time_gt hs.good

lemma reach_shift (hr : r.1 ∈ tube R) (hne : r.2 ≠ 0) (n : ℤ) :
    s.reach (r.shift (n*s.L)) = s.reach r + n*s.L := by
  rw [Station.reach, Station.Lobby.aim_shift hs.good]
  exact (hs.lobby.aim_pilot hs.good hr hne).time_echo hs.good n

/-! ### Persistence -/

lemma placed {v : ℋ Tap} (hp : Placed s R p) (hv : Cv v p) (hg : Ev v.2.Good) :
    Ev (Placed s R v) := by
  have ho := (Tap.cv_port hv).ev (hs.lobby.ordinary_near hs.good hp.ordinary)
  have ha := hs.before_persist hp.start hs.zero hp.mem cv_const hv.fst_nhds
  have hb := hs.before_persist hp.stop hp.mem (hs.center _) hv.fst_nhds cv_const
  have room : Ev (∀ d ∈ shell 3, s.reach (v.atDir d) < s.L) := by
    rw [Ev.forall_imp]
    intro d hd
    obtain ⟨b, hb, hd⟩ := exists_cv_mem (isCompact_shell _) hd
    have h : Cv (v.atDir d) (p.atDir b) := hv.fst_nhds.prodMk_nhds hd
    have hc := hs.lobby.reach_reg hs.good (p := p.atDir b) hp.mem (ne_zero_of_mem_shell hb)
    exact (h.post hc.continuousAt).ev (gt_mem_nhds (hp.room b hb))
  evt [hg, ho, ha, hb, room]
  exact ⟨hg, ho, ha, hb, room⟩

lemma clear_persist {r t : Port} {x y : ℋ Port}
    (hr : s.Ordinary R r) (ht : s.Ordinary R t)
    (h : ¬ s.Contact r t) (hx : Cv x r) (hy : Cv y t) :
    Ev (¬ s.Contact x y) :=
  Cv.ev (hx.prodMk_nhds hy)
    (hs.lobby.not_contact_near hs.good hr.1.rad.le hr.1.ne ht.1.rad.le ht.1.ne h)

lemma ordinary_shift (hp : s.Ordinary R r) (n : ℕ) :
    s.Ordinary R (r.shift (n*s.L)) := by
  simpa only [Int.cast_natCast] using (hs.lobby.ordinary_shift hs.good (n:ℤ)).2 hp

lemma clean {u v : ℋ Tap} {skip : Prop} (hp : Placed s R p) (hq : Placed s R q)
    (h : Clean s skip p q) (hu : Cv u p) (hv : Cv v q) :
    Ev (Clean s skip u v) := by
  have later : Ev (∀ n : ℕ, 0 < n → ¬ s.Contact v.port (u.port.shift (n*s.L))) := by
    rw [Ev.forall_imp]
    intro n hn
    rcases nat_cases n with ⟨m, hm⟩ | hn'
    · evrw [hm] at hn
      evrw [hm]
      exact hs.clear_persist hq.ordinary (hs.ordinary_shift hp.ordinary m)
        (h.later _ (Ev.const_iff.mp hn)) (Tap.cv_port hv)
        (cv_port_shift (Tap.cv_port hu) _)
    obtain ⟨N, hN⟩ := hs.lobby.remote hs.good hq.ordinary.2 hp.ordinary.1
    evt [Cv.ev ((Tap.cv_port hv).prodMk_nhds (Tap.cv_port hu)) hN,
      hn'.ev (eventually_ge_atTop N.toNat)] with h' hn'
    simpa only [Int.cast_natCast] using h' n (Int.toNat_le.mp hn')
  by_cases hs' : skip
  · evt [later]
    exact ⟨fun h => (h hs').elim, fun h => (h hs').elim, later⟩
  have h₁ := hs.comparable_persist (h.compare hs') hp.mem hq.mem hu.fst_nhds hv.fst_nhds
  have h₂ := hs.clear_persist hq.ordinary hp.ordinary (h.clear hs')
    (Tap.cv_port hv) (Tap.cv_port hu)
  evt [h₁, h₂, later]
  exact ⟨fun _ => h₁, fun _ => h₂, later⟩

end Base

variable {I J : Type}

lemma row_ev [Finite I] {u : ℋ (I → Tap)}
    (h : ∀ i, Ev (Placed s R (u i)))
    (d : ∀ i j, i ≠ j → Ev (Comparable s (u i).1 (u j).1)) :
    Ev (Row s R u) := by
  have d' : Ev (∀ i j, i ≠ j → Comparable s (u i).1 (u j).1) := by
    simp only [Ev.forall_finite, Ev.imp_iff, Ev.const_iff]
    exact d
  have h' : Ev (∀ i, Placed s R (u i)) := Ev.forall_finite.mpr h
  evt [h', d']
  exact ⟨h', fun {i j} => d' i j⟩

lemma Row.restrict {p : I → Tap} (h : Row s R p) (f : J → I)
    (hi : Function.Injective f) : Row s R (fun j => p (f j)) :=
  ⟨fun _ => h.placed _, fun h' => h.distinct (hi.ne h')⟩

namespace Base

variable [c.Ready] (hs : Base s R)
include hs

lemma row [Finite I] {p : I → Tap} {v : ℋ (I → Tap)}
    (hp : Row s R p) (hv : ∀ i, Cv (v i) (p i)) (hg : ∀ i, Ev (v i).2.Good) :
    Ev (Row s R v) :=
  row_ev
    (fun i => hs.placed (hp.placed i) (hv i) (hg i))
    (fun i j h => hs.comparable_persist (hp.distinct h) (hp.placed i).mem (hp.placed j).mem
      (hv i).fst_nhds (hv j).fst_nhds)

/-! ### Tiling -/

/-- Tile far enough to meet a requirement, retaining station control. -/
lemma tile_often {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
    ∃ n : ℕ, 0 < n ∧ Base (s.tile n) R ∧ p n := by
  obtain ⟨n, hc, hn, h⟩ := ((hs.good.tile_controlled hs.controlled).and_eventually
    ((eventually_gt_atTop 0).and hp)).exists
  exact ⟨n, hn, ⟨hs.good.tile hn, hs.good.tile_enhanced hn hs.enhanced, hc,
    hs.lobby.tile hs.good hn⟩, h⟩

end Base

/-- The tap in subperiod `i`. -/
@[expose] def copy (s : Station c) (i : ℕ) (p : Tap) : Tap :=
  p.shift (i*s.L)

@[expose] def rack (s : Station c) (m : ℕ) (p : I → Tap) (a : Fin m × I) : Tap :=
  copy s a.1 (p a.2)

lemma copy_time (s : Station c) (i : ℕ) (p : Tap) :
    (copy s i p).time = p.time + i*s.L := rfl

lemma copy_vertex (s : Station c) (i : ℕ) (p : Tap) :
    (copy s i p).1 = s.step i p.1 := by rw [Station.step, Int.cast_natCast]; rfl

lemma copy_zero (s : Station c) (p : Tap) : copy s 0 p = p := by
  rw [copy, Nat.cast_zero, zero_mul, Tap.shift_zero]

lemma copy_copy (s : Station c) (i j : ℕ) (p : Tap) :
    copy s i (copy s j p) = copy s (i+j) p := by
  rw [copy, copy, copy, Nat.cast_add, add_mul, Tap.shift_add]

lemma copy_long (s : Station c) (m k i : ℕ) (p : Tap) :
    copy (s.tile m) k (copy s i p) = copy s (m*k+i) p := by
  rw [← copy_copy]
  unfold copy
  change (_ : Tap).shift (k * (m*s.L)) = _
  rw [Nat.cast_mul, mul_comm (m:ℝ) (k:ℝ), mul_assoc]

namespace Base

variable {i j m : ℕ} (hs : Base s R)
include hs

lemma copy_gap (hp : Placed s R p) (hq : Placed s R q) (h : i < j) :
    Before s (copy s i p).1 (copy s j q).1 := by
  rw [copy_vertex, copy_vertex]
  exact hs.between hp hq (by exact_mod_cast h)

lemma copy_before (h : Before s p.1 q.1) (i : ℕ) :
    Before s (copy s i p).1 (copy s i q).1 := by
  rw [copy_vertex, copy_vertex]
  exact hs.before_shift h _

lemma copy_comparable (hp : Placed s R p) (hq : Placed s R q)
    (h : i = j → Comparable s p.1 q.1) :
    Comparable s (copy s i p).1 (copy s j q).1 := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact .inl (hs.copy_gap hp hq lt)
  · exact Or.imp (fun g => hs.copy_before g i) (fun g => hs.copy_before g i) (h rfl)
  · exact .inr (hs.copy_gap hq hp gt)

variable [c.Ready]

lemma copy_placed (hp : Placed s R p) (hi : i < m) :
    Placed (s.tile m) R (copy s i p) := by
  have bound : ((i:ℝ)+1)*s.L ≤ m*s.L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hs.pos.le
  refine ⟨hp.good, (hs.good.ordinary_tile m (Nat.zero_lt_of_lt hi)).mpr
    (hs.ordinary_shift hp.ordinary i), ?_, ?_, ?_⟩
  · show Before s 0 _
    rw [copy_vertex, ← X.cons_zero_zero]
    have h := hs.shift_start hp i
    rw [Int.cast_natCast] at h
    rcases (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hs.pos.le).lt_or_eq with lt | eq
    · exact (hs.central lt).trans h
    · rwa [eq]
  · show Before s _ (X.cons (m*s.L) 0)
    rw [copy_vertex]
    have h := hs.shift_stop hp i
    rw [Int.cast_natCast] at h
    rcases bound.lt_or_eq with lt | eq
    · exact h.trans (hs.central lt)
    · rwa [← eq]
  · intro d hd
    have h := hs.reach_shift (r := p.atDir d) hp.mem (ne_zero_of_mem_shell hd) i
    rw [Int.cast_natCast] at h
    show s.reach ((p.atDir d).shift (i*s.L)) < m*s.L
    rw [h, add_comm]
    rw [add_mul, one_mul] at bound
    exact (add_lt_add_right (hp.room d hd) _).trans_le bound

lemma copy_contact (hp : p.1 ∈ tube R) (hq : q.1 ∈ tube R) (i : ℕ) :
    s.Contact (copy s i q).port (copy s i p).port ↔ s.Contact q.port p.port := by
  simpa only [Int.cast_natCast] using!
    hs.lobby.contact_shift hs.good (p := q.port) (q := p.port) hq hp i

lemma contact_time {r t : Port} (hr : s.Ordinary R r) (ht : s.Ordinary R t)
    (hc : s.Contact r t) : r.time ≤ t.time := by
  obtain ⟨_, h, _⟩ := (hs.lobby.contact_iff hs.good hr.1.rad.le hr.1.ne ht.1.rad.le
    ht.1.ne).mp hc
  exact h.1.trans h.2

lemma no_back (hp : Placed s R p) (hq : Placed s R q) (lt : p.time < q.time) :
    ¬ s.Contact q.port p.port :=
  fun h => lt.not_ge (hs.contact_time hq.ordinary hp.ordinary h)

lemma copy_clear (hp : Placed s R p) (hq : Placed s R q) (h : Clean s False p q)
    (i j : ℕ) :
    ¬ s.Contact (copy s j q).port (copy s i p).port := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · intro hc
    exact (hs.copy_gap hp hq lt).time.not_ge
      (hs.contact_time (hs.ordinary_shift hq.ordinary j)
        (hs.ordinary_shift hp.ordinary i) hc)
  · rw [hs.copy_contact hp.mem hq.mem]
    exact h.clear not_false
  · have hr : (copy s (i-j) p).1 ∈ tube R :=
      (echo_tube (s := .inner)).mpr hp.mem
    rw [← Nat.add_sub_of_le gt.le, ← copy_copy, hs.copy_contact hr hq.mem]
    exact h.later (i-j) (by omega)

lemma copy_clean (hp : Placed s R p) (hq : Placed s R q) (h : Clean s False p q)
    (m i j : ℕ) :
    Clean (s.tile m) False (copy s i p) (copy s j q) := by
  refine ⟨fun hf => hs.copy_comparable hp hq (fun _ => h.compare hf),
    fun _ => hs.copy_clear hp hq h _ _, ?_⟩
  intro k _
  show ¬ s.Contact _ (copy (s.tile m) k (copy s i p)).port
  rw [copy_long]
  exact hs.copy_clear hp hq h _ _

lemma copy_triple {r : Tap} (hp : Placed s R p) (hq : Placed s R q) (hr : Placed s R r)
    (h : Triple s p q r) (m i : ℕ) :
    Triple (s.tile m) (copy s i p) (copy s i q) (copy s i r) :=
  ⟨hs.copy_before h.first i, hs.copy_before h.second i,
    (hs.copy_contact hq.mem hp.mem i).mpr h.ab,
    (hs.copy_contact hr.mem hq.mem i).mpr h.bc,
    mt (hs.copy_contact hr.mem hp.mem i).mp h.ac⟩

lemma rack_row {p : I → Tap} (hp : Row s R p) (m : ℕ) :
    Row (s.tile m) R (rack s m p) :=
  ⟨fun i => hs.copy_placed (hp.placed i.2) i.1.isLt,
    fun {i j} ne => hs.copy_comparable (hp.placed i.2) (hp.placed j.2)
      (fun h => hp.distinct (fun g => ne (Prod.ext (Fin.ext h) g)))⟩

lemma rack_layout {p : I → Tap} {q : J → Tap} (h : Layout s R p q) (m : ℕ) :
    Layout (s.tile m) R (rack s m p) (rack s m q) :=
  ⟨hs.rack_row h.receivers _, hs.rack_row h.senders _,
    fun i j => hs.copy_clean (h.receivers.placed i.2) (h.senders.placed j.2)
      (h.clean ..) _ _ _⟩

/-! Initial placements: for a point central and after the
initial seam, place in all sufficiently long tiles.
Also, given receiver before sender this way, there is no backward
contact, and eventually no contact from the sender even to
later periods' copies of the receiver. -/

omit [c.Ready] in
lemma precede_copy (hx : x ∈ tube R) (hp : p.1 ∈ tube R) :
    ∀ᶠ m in atTop, Before s x (copy s m p).1 := by
  have ht : Tendsto (fun m => (copy s m p).time) atTop atTop :=
    tendsto_atTop_add_const_left _ p.time hs.late
  exact (ht.eventually (hs.eventually_ch hx)).mono fun m h =>
    h _ (hs.mem_one ((echo_tube (s := .inner)).mpr hp)) rfl

lemma eventual_placed (hg : p.2.Good) (hp : s.Ordinary R p.port)
    (ha : Before s 0 p.1) : ∀ᶠ m in atTop, Placed (s.tile m) R p := by
  have ht : p.1 ∈ tube R := hp.1.rad.le
  have hcont : ContinuousOn (fun d => s.reach (p.atDir d)) (shell 3) := by
    intro d hd
    have hc := hs.lobby.reach_reg hs.good (p := p.atDir d) ht (ne_zero_of_mem_shell hd)
    exact (hc.continuousAt.comp (f := p.atDir)
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨b, hb⟩ := ((isCompact_shell _).image_of_continuousOn hcont).bddAbove
  filter_upwards [eventually_gt_atTop (0:ℕ),
    hs.late.eventually (eventually_gt_atTop b),
    hs.late.eventually (hs.eventually_ch ht)] with m hm hmb hm'
  exact ⟨hg, (hs.good.ordinary_tile _ hm).mpr hp, ha,
    hm' _ (hs.mem_one (hs.center _)) rfl,
    fun d hd => lt_of_le_of_lt (hb ⟨d, hd, rfl⟩) hmb⟩

lemma remote_copy (hp : s.Ordinary R p.port) (hq : s.Ordinary R q.port) :
    ∀ᶠ m in atTop, ∀ i k : ℕ, 0 < k →
      ¬ (s.tile m).Contact (copy s i q).port
        ((copy s i p).port.shift (k*(s.tile m).L)) := by
  obtain ⟨N, h⟩ := hs.lobby.remote hs.good hq.2 hp.1
  filter_upwards [eventually_ge_atTop N.toNat] with m hm i k hk
  show ¬ s.Contact _ (copy (s.tile m) k (copy s i p)).port
  have hmk : (copy s (m*k) p).1 ∈ tube R :=
    (echo_tube (s := .inner)).mpr hp.1.rad.le
  rw [copy_long, Nat.add_comm, ← copy_copy, hs.copy_contact hmk hq.1.rad.le]
  have h' : N ≤ ((m*k : ℕ) : ℤ) :=
    Int.toNat_le.mp (hm.trans (Nat.le_mul_of_pos_right _ hk))
  simpa only [Int.cast_natCast] using! h.self_of_nhds _ h'

lemma eventual_clean (hp : s.Ordinary R p.port) (hq : s.Ordinary R q.port)
    (hb : Before s p.1 q.1) :
    ∀ᶠ m in atTop, Clean (s.tile m) False p q := by
  filter_upwards [hs.remote_copy hp hq] with m hm
  refine ⟨fun _ => .inl hb, fun _ hc => hb.time.not_ge (hs.contact_time hq hp hc), ?_⟩
  simpa only [copy_zero] using hm 0

end Base

/-! ### Defensibility of local plans

* A future ray segment from a central event (segment in unit
  tube) has no point chronologically after that event by cone geometry
  (`achronal`). This gives two of our conditions:
  `protected_arc` for the apparatus and `no_link` between vertex events.
* `rays_apart`: given ordered pair of taps, the rays (through
  horizon exit) can't meet on the past legs or on the future legs,
  by cone geometry; thus a meeting would be a contact.
* Use the paint to avoid even meeting of past records.
-/

open Ray
namespace Base

variable [c.Ready] (hs : Base s R)
include hs

lemma phi (hx : x ∈ tube R) : s.orbit.phi x = x :=
  (hs.lobby.phi_germ hs.good hx).eq_of_nhds

variable {t : ℝ} {r : Port}

private lemma leg (hr : r.1 ∈ tube R) (hne : r.2 ≠ 0) (ht : t ≤ s.reach r) :
    s.orbit.phi (r.hit s.glass t) = r.hit (s.G .inner) t ∧
    t ≤ endTime s.G r.time (s.launch r) := by
  have hp := hs.lobby.aim_pilot hs.good hr hne
  have seg := (hp.segment hs.good ht).subset interior_subset
  rw [← hs.lobby.euler_aim hs.good hr]
  exact ⟨hs.lobby.phi_hit hs.good hr seg, (hp.segment_iff hs.good).mp seg⟩

lemma protect (hr : r.1 ∈ tube R) (hne : r.2 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (s.reach r), ¬ Before s (s.orbit.phi r.1)
      (s.orbit.phi (r.hit s.glass t)) := by
  have hp := hs.lobby.aim_pilot hs.good hr hne
  have seg := (hp.segment hs.good le_rfl).eventually isOpen_interior
  have ev : event r.time (s.launch r) = r.1 := Sky.event_phase ..
  have ht : Tendsto (fun t => (r.time, t, s.aim r)) (𝓝[>] (s.reach r))
      (𝓝 (r.time, s.reach r, s.aim r)) :=
    tendsto_const_nhds.prodMk_nhds
      ((tendsto_id'.mpr nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.eventually seg, self_mem_nhdsWithin] with t ht hu
  have h := ht.subset interior_subset
  have path := hs.good.euler_segment.mpr h
  rw [hs.lobby.euler_aim hs.good hr] at path
  rw [hs.phi hr, hs.lobby.phi_hit hs.good hr h, ← ev]
  exact hs.lobby.cone.achronal (by rwa [ev]) ((hp.time_gt hs.good).trans hu).le path

lemma pole (hp : Placed s R p) :
    s.airCross p.time (s.aim p.port) ∉ s.poles := by
  have h := hs.lobby.cross_eq hs.good (p := p.port) hp.mem
  exact fun hx => hp.ordinary.2.cross (h ▸ hx)

private lemma visible (hr : s.Ordinary R r) (hd : r.2 ∈ shell 3) : s.Sight r :=
  hs.lobby.sight hs.good hr.1 hd
    (ne_of_mem_of_not_mem hs.good.north_pole hr.2.cross).symm

lemma sight (hp : Placed s R p) : s.Sight p.port :=
  hs.visible hp.ordinary hp.good.d

variable {w : Port}

private lemma rays_apart (hr : s.Ordinary R r) (hw : s.Ordinary R w)
    (hb : Before s r.1 w.1) (hc : ¬ s.Contact r w)
    (ht : t ≤ s.reach r) (ht' : t ≤ s.reach w) :
    r.hit s.glass t ≠ w.hit s.glass t := by
  intro h
  have hxr := hr.1.rad.le
  have hxw := hw.1.rad.le
  have hnr := hr.1.ne
  have hnw := hw.1.ne
  obtain ⟨er, tr⟩ := hs.leg hxr hnr ht
  obtain ⟨ew, tw⟩ := hs.leg hxw hnw ht'
  have he := congrArg s.orbit.phi h
  rw [er, ew] at he
  rcases lt_or_ge t r.time with lt | ge
  · have hsep := hs.lobby.cone.separate (l := .past) hxr hxw hb
      (ang_mem hnr) (ang_mem hnw) lt.le (lt.trans hb.time).le
    exact hsep (congrArg X.tail he)
  rcases le_or_gt t w.time with le | gt
  · exact hc ((hs.lobby.contact_iff hs.good hxr hnr hxw hnw).mpr
      ⟨t, ⟨ge, le⟩, ht, h⟩)
  exact hs.lobby.cone.separate (l := .future) hxr hxw hb
    (ang_mem hnr) (ang_mem hnw) ⟨ge, tr⟩ ⟨gt.le, tw⟩ (congrArg X.tail he)

lemma arcs (hr : s.Ordinary R r) (hw : s.Ordinary R w)
    (hb : Before s r.1 w.1) (hc : ¬ s.Contact r w)
    (hx : x ∈ s.rimArc r) (hy : x ∈ s.rimArc w) : False := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨u, hu, h⟩ := hy
  have e : u = t := congrArg (fun p => p 0) h
  subst u
  exact hs.rays_apart hr hw hb hc ht hu h.symm

lemma arc_shift (hr : s.Ordinary R r) (hx : x ∈ s.rimArc r) (n : ℤ) :
    s.step n x ∈ s.rimArc (r.shift (n*s.L)) := by
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨t + n*s.L, ?_, ?_⟩
  · rw [hs.reach_shift hr.1.rad.le hr.1.ne]
    exact add_le_add_left (mem_Iic.mp ht) _
  · show event _ (flow s.glass 0 (r.time+n*s.L) _ (s.aim _)) =
      s.step n (event t (flow s.glass 0 r.time t (s.aim r)))
    rw [Station.Lobby.aim_shift hs.good, flow_periodic (hs.good.glass_periodic.int_mul n)]
    rw [Station.step, event, event, ← X.cons_add, add_zero]

lemma no_meet_later (hp : Placed s R p) (hq : Placed s R q)
    {skip : Prop} (h : Clean s skip p q) {n : ℤ} (hn : 0 < n)
    (hx : x ∈ s.rimArc p.port) (hy : s.step n x ∈ s.rimArc q.port) : False := by
  lift n to ℕ using hn.le
  have hn' : 0 < n := by exact_mod_cast hn
  have hx' := hs.arc_shift hp.ordinary hx (n : ℤ)
  rw [Int.cast_natCast] at hx'
  exact hs.arcs hq.ordinary (hs.ordinary_shift hp.ordinary n)
    (hs.before_later hq hp hn') (h.later _ hn') hy hx'

variable {N : ℕ} {p : Fin N → Tap}
  (row : Row s R p)
  (clean : ∀ i j, Clean s (i = j) (p i) (p j))
include row

private lemma distinct (hp : Paint s p) (i j : Fin N) (n : ℤ)
    (h : s.record ((p i).port.shift (n*s.L)) = s.record (p j).port) :
    i = j ∧ n = 0 := by
  have sj := hs.sight (row.placed j)
  by_cases he : j = i
  · subst i
    exact ⟨rfl, sj.record_unique hs.good n h⟩
  have hi := (hs.lobby.ordinary_shift hs.good n).mpr (row.placed i).ordinary
  have si := hs.visible hi (row.placed i).good.d
  exfalso
  refine hs.good.records_ne (si.view hs.good) (sj.view hs.good) si.tail sj.tail ?_ h
  dsimp only
  rw [hs.lobby.past_eq hs.good hi.1.rad.le]
  rw [hs.lobby.past_eq hs.good (p := (p j).port) (row.placed j).mem]
  exact (hp j i he n).symm

include clean in
private lemma miss (i j : Fin N) (n : ℤ) (x : X 4)
    (hx : x ∈ s.rimArc (p i).port)
    (hy : s.step n x ∈ s.rimArc (p j).port) :
    i = j ∧ n = 0 := by
  have hi := row.placed i
  have hj := row.placed j
  rcases lt_trichotomy n 0 with lt | rfl | gt
  · exfalso
    apply hs.no_meet_later hj hi (clean j i) (neg_pos.mpr lt) hy
    rwa [Station.step_neg]
  · rw [step_zero] at hy
    refine ⟨?_, rfl⟩
    by_contra ne
    rcases row.distinct ne with h | h
    · exact hs.arcs hi.ordinary hj.ordinary h ((clean j i).clear (Ne.symm ne)) hx hy
    · exact hs.arcs hj.ordinary hi.ordinary h ((clean i j).clear ne) hy hx
  · exact (hs.no_meet_later hi hj (clean i j) gt hx hy).elim

omit [c.Ready] in
/-- Absolute chronological ordering of nominal taps. -/
lemma ordered (i j : Fin N) (n : ℤ) (lt : (p i).time < s.step n (p j).1 0) :
    Before s (p i).1 (s.step n (p j).1) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have rev := hs.between (row.placed j) (row.placed i) hn
    rw [step_zero] at rev
    exact (lt.not_gt rev.time).elim
  · rw [step_zero] at lt ⊢
    have ne : i ≠ j := fun e => lt.ne (congrArg (fun a => (p a).time) e)
    exact (row.distinct ne).before lt
  · have h := hs.between (row.placed i) (row.placed j) hn
    rwa [step_zero] at h

include clean in
theorem defensible (hp : Paint s p) : s.Defensible (fun i => (p i).port) where
  sight i := hs.sight (row.placed i)
  miss := hs.miss row clean
  distinct := hs.distinct row hp
  start i := (row.placed i).pos
  stop i := (row.placed i).room _ (row.placed i).good.d
  times := fun _ _ e => Decidable.byContradiction (fun ne => (row.distinct ne).ne_time e)
  pole i := hs.pole (row.placed i)
  protected_arc i := hs.protect (row.placed i).mem (row.placed i).ordinary.1.ne
  no_link i j n t z hv lt h he := by
    rw [hs.phi (x := (p i).port.1) (row.placed i).mem] at hv
    rw [hs.phi (x := (p j).port.1) (row.placed j).mem] at he
    apply hs.lobby.cone.achronal (by rw [hv]; exact (row.placed i).mem) lt.le h
    rw [he, hv]
    exact hs.ordered row i j n (lt.trans_eq (congrArg (fun x => x 0) he))

end Base

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard
