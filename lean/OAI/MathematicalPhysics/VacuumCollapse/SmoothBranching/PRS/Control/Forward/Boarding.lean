module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Solver.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap.API

/-!
# Boarding the solver

Assembly for rough chamber theorem, PRS III.G and use of III.H.

* Use the cancellation estimates on leading lanes and the box
  geometry to supply the Travel wave requirements (`Run.ticket`).
* Error estimate for using the Travel forcing in place of interaction
  with odd potential (`Journey.forcing`).
* Close the Solver book, assuming a frequency gap consequence
  (`Audible`). In particular the certificates after Travel:
  missing low frequencies (odd term); positioning the cutoff
  and setting up the frequency gap (even).
* Prove the gap consequence. Need to miss low frequencies after
  replay (solution for reference operator) and interaction with the
  song (harmonic part of toll). Choose a window; in this window
  split into Gap tests. We can afford this because the song
  is exactly harmonic **and** has demodulated jet estimates
  throughout the window.
* Invoke payment on the cylinder (Roll).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Course
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow
open Ultra Stab.Laser Stab.Laser.Focus WJ Filter Set EAlg Travel
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section
variable (c : Course)

abbrev coeff : Hy (X → Ten ℝ) := c.play.coeff c.pat.Φ

def boat (i : Hy UnitID) (s : Hy ℝ) (w : Hy (X → Ten ℝ)) : Mission where
  th := c.toTheater
  b := c.b
  i := i
  P := c.pat
  map := c.radars
  s := s
  rim := c.r
  t0 := -(2 * c.site.period)
  H := c.odd
  coeff := c.coeff
  w := w

variable {c} {i : Hy UnitID} {s : Hy ℝ} {x y : Hy X} {w : Hy (X → Ten ℝ)}

/-! ## Cancellation on board -/

variable {r : Hy ℝ} {σ : Hy (X → X)} {φ : Hy (X → ℝ)} {A : Hy (X → Bundle)}

section
variable (c)

abbrev Solo : Hy (Room → Ten ℝ) := solo c.K c.pat.Φ c.pat.A

abbrev beat₁ : Hy (X → Ten ℝ) := Travel.beat c.scale c.pat.Φ c.pat.A

abbrev hit : Hy (X → Ten ℝ) := pulse c.scale c.pat.Φ c.pat.A

abbrev icon₁ : Hy (X → Jet2 (Ten ℝ)) := icon c.scale c.pat.Φ c.pat.A

abbrev beatJet : Hy (X → Jet2 (Ten ℝ)) := fun x => scaleJ c.K⁻¹ (j2 c.beat₁ x)

variable [UIdx]

lemma beat_eq : freeze (spin c.Solo) 0 = c.beat₁ := by
  funext x
  simp only [freeze, Solo, spin_solo, zero_add]
  rfl

lemma jet_eq (x : X) : readJet c.K (spin c.Solo) (x, 0) = c.beatJet x := by
  rw [readJet, c.beat_eq]

lemma icon_eq (x : X) :
    leaned (grad c.pat.Φ x) (spin c.Solo) (x, 0) = c.icon₁ x := by
  simpa only [zero_add] using! leaned_spin c.K c.pat.Φ c.pat.A (x, 0)

lemma pulse_eq (x : X) : c.Solo (x, 0) = c.hit x := by
  dsimp only [Solo, solo]
  rw [zero_add]; rfl

end

namespace Leading
variable (l : c.Leading x r σ)
include l

lemma panned : l.seat.obi.Pan 0 r⁻¹ c.Solo :=
  l.seat.bright.flash.main 0

lemma cost : ‖c.beatJet x‖ ≲[c.pay] r⁻¹ :=
  (Budget.Bound.norm_ev_eq (.of_forall (c.jet_eq x).symm)).trans
    l.panned.d_theta.jet_cost.value

lemma slow : ‖c.beatJet x - c.icon₁ x‖ ≲[c.pay] 1 / (c.K * r ^ 2) := by
  have e : ‖readJet c.K (spin c.Solo) (x, 0) -
      leaned (grad c.pat.Φ x) (spin c.Solo) (x, 0)‖ ≲[c.pay] r⁻¹ * (c.K * r)⁻¹ :=
    l.panned.d_theta.geometric.value
  simp only [jet_eq, icon_eq] at e
  ugrow [e]

lemma wind : Wind c.scale r c.pat.Φ c.pat.A x where
  cd := by
    filter_upwards [l.panned.d_theta.unfreeze.sm] with _ h
    change ContDiffAt _ _ (freeze (spin c.Solo) 0) x at h
    rw [beat_eq] at h
    exact h.of_le (by decide)
  val := by
    refine via_bound ?_ (l.cost.trans (by ugrow []))
    refine (Budget.Bound.of_ev_eq (.of_forall (norm_sub_rev ..))).trans ?_
    exact l.slow.trans (by ugrow [l.seat.normal])
  pulse :=
    (Budget.Bound.norm_ev_eq (.of_forall (c.pulse_eq x).symm)).trans
      (l.panned.value.trans (by ugrow []))
  slow := l.slow

lemma boat (s : c.Sampled x) : Boat c.scale r c.ref c.odd c.pat.Φ c.pat.A x := by
  have p : symb (c.pat.g x) (grad c.pat.Φ x) ≲[c.pay] (c.K * r)⁻¹ :=
    l.chief.eik.trans (by
      change c.a ^ 2 * (c.K * r)⁻¹ ≲[c.pay] _
      ugrow [c.cool])
  obtain ⟨h, k⟩ := l.seat.bright.cancel (θ := 0) p s
  constructor
  · change ‖(scaleLC c.K⁻¹ (c.play.slow x)).resid (readJet c.K (spin c.Solo) (x, 0))‖
      ≲[c.pay] (c.K * r)⁻¹ * ((c.K * r)⁻¹ + c.a ^ 2) / r at k
    simp only [(fun [UIdx] => l.seat.start.slow), jet_eq, beatJet, scale_resid, norm_smul] at k
    change ‖_‖ * ‖wc c.ref c.beat₁ x‖ ≲[c.pay] _ at k
    change ‖wc c.ref c.beat₁ x‖ ≲[c.pay] c.K / r ^ 2 * (c.a ^ 2 + 1 / (c.K * r))
    simp only [one_div, add_comm] at k ⊢
    ugrow [k, c.Kpos]
  · simp only [zero_add] at h
    simp only [one_div]
    refine h.trans ?_
    change ((c.K * r)⁻¹ + c.a ^ 2) / r ^ 2 ≲[c.pay] (c.a ^ 2 + (c.K * r)⁻¹) / r ^ 2
    simp only [add_comm]
    exact .rfl

end Leading

lemma Seat.odd (u : c.Seat x r σ φ A) :
    ‖c.odd x‖ ≲[c.pay] r⁻¹ :=
  (u.bright.odd 0).value

lemma Run.cruise (g : c.Run) (b : c.OpenWater i x) (s : Hy ℝ) (w : Hy (X → Ten ℝ)) :
    (c.boat i s w).Sea x where
  boat h := (g.sea b).boat (g.sample h b.lane)
  wind _ := (g.sea b).wind
  cost := (g.sea b).seat.odd.trans (by ugrow [])
  coeff := origin_shift (g.sea b).seat.lamp.coeff

lemma Station.current (m : c.Station i) (b : Box y) (f : Fine c.scale s)
    (w : Hy (X → Ten ℝ)) : (c.boat i s w).Current y := by
  obtain ⟨_, _, u, o⟩ := m.watch b.small
  refine ⟨?_, fun i j => (o.rotate u.bright.odd 0 i j).trans ?_⟩
  · filter_upwards [(u.bright.odd 0).unfreeze.sm, o.smooth] with _ a k
    exact (a.comp y k).of_le (by decide)
  · change (c.width y)⁻¹ ≲[c.pay] 1 / (s ^ 2 * c.width y)
    ugrow [f.1, f.2.1]

lemma high_of {c : Course}
    (h : Ev (Real.log c.K ^ 4 ≤ c.K * radius y)) : c.High y := by
  filter_upwards [h, c.scale.huge.log.one_lt] with _ h p
  exact (pow_le_pow_right₀ p.le (by decide : 3 ≤ 4)).trans h

lemma Run.dock (g : c.Run) (m : c.Station i) (b : Box y) (f : Fine c.scale s)
    (w : Hy (X → Ten ℝ)) : (c.boat i s w).Bay y where
  cost := by
    obtain ⟨_, _, u, -⟩ := m.watch b.small
    refine u.odd.trans ?_
    change (c.width y)⁻¹ ≲[c.pay] 1 / c.width y
    ugrow []
  current _ := m.current b f w
  glow h :=
    let k := ev_and.mp h
    let l := m.lead b.small (high_of k.1) (Lane.hit k.2)
    ⟨l.boat (g.box_sample m b), l.wind, l.seat.lamp.coeff⟩

lemma Run.ticket (g : c.Run) (a : c.Agent i) (f : Fine c.scale s)
    (w : Hy (X → Ten ℝ)) : (c.boat i s w).Ticket where
  online := g.online
  canon := g.canon
  all := g.radar
  has := a.has
  time := a.time
  price := f
  rim := g.rim.mono fun k => ⟨le_trans (by norm_num) k.1, k.2.trans (by norm_num)⟩
  sea _ h := g.cruise h _ _
  bay _ h := g.dock (g.station (a.has.and (h.mono And.left))) (h.mono And.right) f _

/-! ## Comparing the forcing -/

def err (c : Course) (r : Hy ℝ) : Hy ℝ := (c.K * r)⁻¹ + c.a ^ 2
def feeAt (c : Course) (x : Hy X) : Hy ℝ := c.err (c.R x) / c.R x

namespace Seat
variable (u : c.Seat x r σ φ A)
include u

lemma err : c.err r ≲[c.pay] c.err (c.R x) := by
  unfold Course.err
  ugrow [u.pays, c.Kpos, c.Rpos x]

lemma reciprocal : r⁻¹ ≲[c.pay] (c.R x)⁻¹ := by ugrow [u.pays, c.Rpos x]

lemma loss : c.err r / r ≲[c.pay] c.feeAt x := by
  unfold feeAt
  ugrow [u.err, u.reciprocal]

lemma defect :
    ‖(c.odd x).c - (c.play.response φ A (x, 0)).c‖ ≲[c.pay] c.feeAt x :=
  (show u.obi.Pan 0 (c.err r / r)
    (fun z => (c.play.odd z).c - (c.play.response φ A z).c)
    from (u.bright.odd_response 0).snd.snd).value.trans u.loss

lemma zero (a : Ev (A x = 0)) :
    ‖(c.odd x).c‖ ≲[c.pay] c.feeAt x := by
  refine (Budget.Bound.norm_ev_eq ?_).trans u.defect
  filter_upwards [a] with _ e
  rw [c.play.response_zero φ A e]
  exact (sub_zero _).symm

end Seat

abbrev Fresh (c : Course) (x : Hy X) := c.K⁻¹ ≺[c.pay] c.R x

lemma Station.distinct (m : c.Station i) (b : Small y)
    (e : Ev (c.χ i y = x)) (f : c.Fresh x) :
    c.High y ∧ Ev (Far c.K ((c.radars i).back y)) := by
  have l : Real.log c.K ≲[c.pay] 1 := c.scale.huge.log_subpow
  have a : c.K⁻¹ ≺[c.pay] c.width y :=
    (f.trans_bound (.of_ev_eq (e.mono fun e => congrArg c.R e.symm))).trans_bound (m.distance b).1
  have t : c.K⁻¹ ≺[c.pay] radius y := by
    unfold width K at *
    ugrow [a, rr_size c.scale y]
  have n : Ev (0 ≤ radius y) := .of_forall (radius_nonneg _)
  have r := m.kit.mono fun k => (k.pair.back.ratio y).1
  constructor
  · unfold High FarY
    ugrow [l, t, c.Kpos, n]
  · unfold Far
    ugrow [l, t, c.Kpos, n, r]

/-- We can read the table, using the actual profile on lanes and
with no leading contribution off active regions. -/
def SetSail (c : Course) (x : Hy X) : Prop :=
  ∃ r σ φ A, c.Seat x r σ φ A ∧
    (c.Hit x → Eq (α := Hy _) @φ c.pat.Φ ∧ Eq (α := Hy _) @A c.pat.A) ∧
    (Ev (¬Active c.site c.b x) → Ev (A x = 0))

lemma Station.setSail (m : c.Station i) (b : Small y)
    (e : Ev (c.χ i y = x)) (f : c.Fresh x) : c.SetSail x := by
  obtain ⟨w, k⟩ := m.distinct b e f
  by_cases a : c.Hit (c.χ i y)
  · refine ⟨_, _, _, _, (m.lead b w a).seat.recenter e, fun _ => ⟨rfl, rfl⟩, fun n => ?_⟩
    have t : Ev (‖(c.radars i).back y‖ ≤ Way.L) := by
      filter_upwards [m.kit, b] with _ k b
      exact (BoxKit.close_bound k.pair.back y).trans
        ((mul_le_mul_of_nonneg_left b (by norm_num)).trans (by norm_num [Way.L]))
    have d := ((m.start.canon.core i m.node).at_z _ t).far k
    have n' : Ev (¬Active c.site c.b (c.χ i y)) :=
      (e.and n).mono fun k => k.1.symm ▸ k.2
    exact ((d.quiet n').and e).mono fun z =>
      (congrArg c.pat.A z.2.symm).trans z.1.self_of_nhds
  · exact ⟨_, _, _, _, (m.dark b (fun z => a z.2)).recenter e,
      fun h => (a ((e.and h).mono fun k => by dsimp only; rw [k.1]; exact k.2)).elim,
      fun _ => .of_forall rfl⟩

lemma Start.setSail (g : c.Start) (hx : Field x) (f : c.Fresh x) : c.SetSail x := by
  by_cases t : Ev (ThinBox c.site c.b x)
  · obtain ⟨i, d⟩ := ev_exists.mp (t.mono ThinBox.range)
    have m := g.station (d.mono fun d => ⟨d.1, d.2.1⟩)
    have w : Ev (‖c.κ i x‖ ≤ Way.L / 6 ∧ c.χ i (c.κ i x) = x) := by
      filter_upwards [m.kit, d] with _ k t
      have e := k.into t (by norm_num [Way.L])
      exact ⟨e.1.le.trans (by norm_num [Way.L]), e.2⟩
    exact m.setSail (w.mono And.left) (w.mono And.right) f
  have e := ev_not.mpr t
  by_cases a : c.Hit x
  · exact ⟨_, _, _, _, (g.lead (hx.and e) a).seat, fun _ => ⟨rfl, rfl⟩, fun n =>
      (((g.canon.edge _ hx).outer e).quiet n).mono fun z => z.1.self_of_nhds⟩
  · exact ⟨1, (x + ·), 0, 0,
      ⟨.one hx, g, (g.outside (hx.and e)).miss (ev_not.mpr a)⟩,
      fun k => (a k).elim, fun _ => .of_forall rfl⟩

lemma Start.away (g : c.Start) (hx : Field x) (f : c.Fresh x) (k : ¬c.Lane i x) :
    ‖c.issue i x‖ ≲[c.pay] c.feeAt x := by
  by_cases h : c.Striped i x
  · obtain ⟨_, _, _, _, u, -, z⟩ := g.setSail hx f
    refine (Budget.Bound.norm_ev_eq (h.mono fun t => note_on t)).trans (u.zero (z ?_))
    filter_upwards [h, g.good, ev_not.mpr k] with _ h g k
    rintro ⟨j, p, w, a, b⟩
    have e := h.on_unique g w
    subst j
    exact k ⟨p, w, a.trans (by norm_num), b.trans (lt_add_of_pos_right _ one_pos)⟩
  · have z : Ev (c.issue i x = 0) := (ev_not.mpr h).mono fun t => note_off t
    vgrow [z]

lemma Start.error (g : c.Start) (hx : Field x) (f : c.Fresh x)
    (i : Hy UnitID) (s : Hy ℝ) (w : Hy (X → Ten ℝ)) :
    ∃ E : Hy (Square SymIx), ‖E‖ ≲[c.pay] c.feeAt x ∧
      Ev ((c.a * c.K) • (c.issue i x *ᵥ w x) - (c.boat i s w).forcing x =
        (c.a * c.K) • (E *ᵥ w x)) := by
  by_cases k : c.Lane i x
  · obtain ⟨_, _, φ, A, u, b, -⟩ := g.setSail hx f
    obtain ⟨ef, ea⟩ := b k.hit
    subst φ
    subst A
    refine ⟨_, u.defect, ?_⟩
    filter_upwards [u.lamp.toBase.regular, k, g.lane_note k] with _ r k n
    have t : (c.boat i s w).Lane x := k
    have p : c.issue i x = (c.odd x).c := n 0
    rw [Mission.forcing, ite_eq_left t, Matrix.sub_mulVec,
      c.play.response_c c.pat.Φ c.pat.A (x := x) r, zero_add, smul_sub, p, smul_smul]
    rfl
  · refine ⟨_, g.away hx f k, ?_⟩
    filter_upwards [ev_not.mpr k] with _ k
    have t : ¬ (c.boat i s w).Lane x := k
    rw [Mission.forcing, ite_eq_right t, sub_zero]

/-! ## With goods -/

/-- Putting a moderately smooth field on board. In particular
this lets us assume we're away from the core where this field
is active. -/
structure Journey (c : Course) (i : Hy UnitID) (s : Hy ℝ) (w : Hy (X → Ten ℝ)) : Prop where
  run : c.Run
  agent : c.Agent i
  fine : Fine c.scale s
  goods : (c.boat i s w).Goods

/-- Size for the badge (event cutoff). -/
abbrev seam (c : Course) (s : Hy ℝ) : Hy ℝ := c.a ^ 2 / s

lemma seam_length (h : Fine c.scale s) : c.Length (c.seam s) := by
  constructor
  · filter_upwards [c.a_pos, h.1] with _ a s; unfold seam; positivity
  · unfold seam a K pay
    ugrow [h.info]
  · unfold seam a pay
    ugrow [h.info]

namespace Journey
variable (p : c.Journey i s w)
include p

lemma rim (t : Ev (x ∈ tsupport w)) : c.Rim x :=
  (p.goods.supp.and t).mono fun h => (h.1 _ h.2).1

lemma fresh (t : Ev (x ∈ tsupport w)) : c.Fresh x := by
  have k : Ev (h c.scale * s ≤ c.R x) :=
    (p.goods.supp.and t).mono fun h => (h.1 _ h.2).2.2
  unfold Fresh K pay
  ugrow [k, p.fine.info]

lemma forcing (x : Hy X) :
    ‖(c.a * c.K) • (c.issue i x *ᵥ w x) - (c.boat i s w).forcing x‖
      ≲[c.pay] c.a * c.K * (c.feeAt x * ‖w x‖) := by
  by_cases t : Ev (x ∈ tsupport w)
  · obtain ⟨E, k, e⟩ := p.run.error (p.run.field (p.rim t)) (p.fresh t) i s w
    refine (Budget.Bound.norm_ev_eq e).trans ?_
    change ‖_ • FCalc.mulVec E (w x)‖ ≲[c.pay] _
    vgrow [k]
  · have z : Ev ((c.a * c.K) • (c.issue i x *ᵥ w x) - (c.boat i s w).forcing x = 0) := by
      filter_upwards [ev_not.mpr t] with _ h
      have u : w x = 0 := image_eq_zero_of_notMem_tsupport h
      have v : (c.boat i s w).w x = 0 := u
      simp [Mission.forcing, v, u]
    vgrow [z]

lemma cloud : c.Cloud i (fun z => w z.1) := by
  obtain ⟨_, m, b⟩ := p.goods.crude
  exact .of_magnify i m b

end Journey

lemma Start.size (g : c.Start) (a : c.Agent i) (k : c.Striped i x) : ‖x‖ ≲[c.pay] 1 := by
  have u := Pool.time g.climate k a.time
  have b : Ev (‖x‖ ≤ |x 0| + 1) := by
    filter_upwards [k, g.good] with _ k g
    calc
      _ = max |x 0| ‖sp x‖ := by simpa using norm_tx (x 0) (sp x)
      _ ≤ _ := max_le (by simp) ((norm_le_rad _).trans ((le_of_lt (k.field g)).trans
        ((show (0.138 : ℝ) ≤ 1 by norm_num).trans (le_add_of_nonneg_left (abs_nonneg _)))))
  ugrow [b, u]

/-- With diffraction output. -/
structure Landing (c : Course) (i : Hy UnitID) (s : Hy ℝ) (w : Hy (X → Ten ℝ))
    (v : Hy (X → Bundle)) : Prop extends c.Journey i s w where
  out : (c.boat i s w).Output v

variable {v : Hy (X → Bundle)}

namespace Landing
variable (p : c.Landing i s w v)
include p

lemma past : Ev (∀ x ∈ tsupport v, -2 * c.site.period - 0.1 ≤ x 0) :=
  p.out.supp.mono fun h x t => by rw [neg_mul]; exact (h x t).2.1

lemma tuck : Ev (∀ x ∈ tsupport v, c.Tuck i x) :=
  p.out.supp.mono fun h x t => (h x t).2.2

lemma track (t : Ev (x ∈ tsupport v)) : c.Track i x := by
  refine ⟨p.run.inside ((p.out.supp.and t).mono fun h => (h.1 _ h.2).1), ?_⟩
  filter_upwards [p.run.plan, p.agent.has, p.tuck, t] with _ g a k t
  exact g.strip a (k x t)

lemma size (t : Ev (x ∈ tsupport v)) : ‖x‖ ≲[c.pay] 1 :=
  p.run.size p.agent (p.track t).2

lemma sound : c.Sound i (actor v) := by
  obtain ⟨m, k⟩ := p.out.lift
  refine ⟨⟨m, k.poly, fun x t => ?_, fun j y b => ?_⟩, actor_cache (fun _ => p.track)⟩
  · exact Veil.of_turn (k.sea x t)
  · exact Veil.of_turn (k.bay y ((j.node.mono And.right).and b))

lemma misses : c.Misses (freeze (c.clash i w v) 0) :=
  p.run.clash_misses p.sound p.cloud (fun _ h => p.run.inside (p.rim h))

lemma event : c.Event i (c.sealedGong (c.seam s) i v) :=
  p.run.event (seam_length p.fine) p.sound p.past

end Landing

/-! ## Preparing the book -/

open Solver

variable {S : Hy (Finset UnitID)}

section
variable (c S)

def book : Book where
  w := c.toTheater
  b := c.b
  pattern := c.pat
  radar := c.radars
  rim := c.r
  P := c.P
  Q := c.Q
  Q₀ := c.Q₀
  E := c.even
  H := c.odd
  bend := c.bend
  song := c.song
  issue := c.issue
  packets := S

lemma table_eq [UIdx] (x : X) : c.even x + c.odd x = c.play.table (x, 0) :=
  split_half _ _

lemma tax : Ev ((c.book S).tax x = (c.Δ x).c) := by
  filter_upwards [c.Kpos, c.a_pos] with _ k a
  change (c.a * c.K) • (c.even x + c.odd x).c = _
  rw [table_eq]
  exact (c.play.change_c _ k a).symm

lemma toll_eq : Ev ((c.book S).toll x = c.play.toll (x, 0)) :=
  (c.tax S).mono fun e => congrArg (· - flux c.bend x) e

lemma principal_part :
    Ev ((c.a / c.K) • (c.even x + c.odd x) = scaleLC c.K⁻¹ (c.Δ x)) := by
  filter_upwards [c.Kpos, c.a_pos] with _ k a
  rw [table_eq]
  change _ • (c.K / c.a) • scaleLC c.K⁻¹ (c.Δ x) = _
  rw [smul_smul, show c.a / c.K * (c.K / c.a) = 1 by field_simp, one_smul]

end

private lemma tiny_scale (b : Budget) {n : Hy ℝ} (h : n ≲[b] 1)
    {l : Hy (LC SymIx ℝ)} (k : ‖l‖ ≺[b] 1) : ‖scaleLC n l‖ ≺[b] 1 := by
  change ‖(l.1, n • l.2.1, n ^ 2 • l.2.2)‖ ≺[b] 1
  vgrow [h, k]

private lemma tiny_pair (b : Budget)
    {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : Hy E} {v : Hy F} (h : ‖u‖ ≺[b] 1) (k : ‖v‖ ≺[b] 1) : ‖(u, v)‖ ≺[b] 1 := by
  vgrow [h, k]

namespace Run
variable (g : c.Run)
include g

lemma first (hx : Field x) (S : Hy (Finset UnitID)) :
    ‖((c.P x).2 - (c.Q x).2) - (c.bend x, (c.book S).tax x)‖ ≺[c.scale.poly] 1 :=
  (Budget.Bound.norm_ev_eq ((c.tax S).mono fun e =>
    congrArg (fun t => ((c.P x).2 - (c.Q x).2) - (c.bend x, t)) e)).trans_strict
      (tiny_pair _ (g.bend hx) (g.potential hx))

lemma second (hx : Field x) :
    ‖scaleLC c.K⁻¹ (c.P x - c.ref x) - (c.a / c.K) • (c.even x + c.odd x)‖ ≺[c.scale.poly] 1 := by
  have t : c.K⁻¹ ≲[c.scale.poly] 1 := by unfold K; ugrow [c.scale.K_poly]
  refine (Budget.Bound.norm_ev_eq ?_).trans_strict (tiny_scale _ t (g.pricing hx))
  filter_upwards [c.principal_part (x := x)] with _ e
  rw [e, ← scaleLC_sub]

end Run

lemma Run.point (g : c.Run) (l : c.ListOK S) (hx : c.Rim x) :
    (c.book S).Point x := by
  have h := g.field hx
  obtain ⟨r, _, _, _, u⟩ := g.observe h
  have E := u.bright.even 0
  have B := u.bright.bend.pan 0
  refine ⟨E.unfreeze.sm, (u.bright.odd 0).unfreeze.sm, B.unfreeze.sm,
    (u.bright.song 0).unfreeze.sm, g.eq_ref hx, .of_forall rfl, g.first h S, g.second h,
    ?_, ?_, ?_, ?_, ?_, ?_,
    (l.account.and h).mono fun t => t.1 x t.2⟩
  · refine E.value.trans ?_
    change c.a / r ≲[c.pay] c.a / c.R x
    ugrow [u.reciprocal]
  · refine (u.bright.even_c 0).value.trans ?_
    change c.a * c.err r / r ≲[c.pay] c.a * c.err (c.R x) / c.R x
    ugrow [u.err, u.reciprocal]
  · refine u.odd.trans ?_
    change r⁻¹ ≲[c.pay] 1 / c.R x
    ugrow [u.reciprocal]
  · refine B.value.trans ?_
    change c.a / r ≲[c.pay] c.a / c.R x
    ugrow [u.reciprocal]
  · refine (u.bright.bend.gradient.pan 0).value.trans ?_
    change c.a / r * c.K ≲[c.pay] c.a * c.K / c.R x
    ugrow [u.reciprocal]
  · refine (Budget.Bound.norm_ev_eq ((c.toll_eq S).mono fun e => congrArg (· - c.song x) e)).trans
      ((u.bright.toll.tune_gap 0).trans ?_)
    change c.a * c.K / r * (c.a + (c.K * r)⁻¹) ≲[c.pay] (c.a + (c.K * c.R x)⁻¹) * (c.a * c.K / c.R x)
    ugrow [u.reciprocal, c.Kpos, c.a_pos, c.Rpos x]

lemma Run.smooth_issue (g : c.Run) (i : Hy UnitID) (hx : c.Rim x) :
    Ev (ContDiffAt ℝ ∞ (c.issue i) x) := by
  obtain ⟨_, _, _, _, u⟩ := g.observe (g.field hx)
  exact (u.pan_note i 0).unfreeze.sm

/-! ## Angular kit -/

lemma Station.frame (m : c.Station i) (b : Box (c.κ i x))
    (e : Ev (c.χ i (c.κ i x) = x)) :
    Angular.Frame c.channel (c.χ i) (c.κ i) x := by
  have u := m.view b.small.tile
  have d := m.distance b.small
  have d' : c.width (c.κ i x) ≐[c.pay] c.R x := by
    exact ⟨d.2.trans (.of_ev_eq (e.mono fun e => congrArg c.R e)),
      (Budget.Bound.of_ev_eq (e.mono fun e => congrArg c.R e.symm)).trans d.1⟩
  refine ⟨?_, d', u.grad_χ.value, ?_, u.hess_χ.value.trans ?_⟩
  · filter_upwards [m.kit, b, e] with _ k b e
    have z := b.trans_lt (by norm_num [Way.L] : Way.L / 12 < 0.15)
    refine ⟨e, k.left_germ z, (k.cd z.le).of_le (by decide), ?_⟩
    rw [← e]
    exact (k.inv_cd z.le).of_le (by decide)
  · exact (Budget.Bound.norm_ev_eq (e.mono fun e =>
      congrArg (grad (c.κ i)) e.symm)).trans u.grad_κ.value
  · change 1 + c.a ^ 2 / c.width (c.κ i x) ≲[c.pay] 1 / c.R x
    ugrow [d', c.pay.of_bound (c.Rbound x), c.Rpos x, c.cool]

abbrev tag (c : Course) (s : Hy ℝ) (i : Hy UnitID) : Hy (X → ℝ) :=
  c.badge (c.seam s) i

lemma Run.tile (g : c.Run) (a : c.Agent i) (f : Fine c.scale s)
    (t : Focus.Active (c.tag s i) x) (S : Hy (Finset UnitID)) :
    (c.book S).Tile i s x := by
  have j := (g.plot (seam_length f)).and t
  have u : Ev (Strip c.site c.b i x ∧ c.Post i ∧ c.NearBox i (c.κ i x) ∧
      radius (c.κ i x) ≤ c.seam s / 2 ∧ c.χ i (c.κ i x) = x) := by
    filter_upwards [j] with _ h
    have k := h.1.supported h.2
    obtain ⟨l, e⟩ := h.1.into k
    exact ⟨.inr (h.1.range k), k.1, ⟨k.1.2, (h.1.size.norm l).trans (by norm_num [Badge.pad, Way.L])⟩,
      l.2, e⟩
  have m := g.station (u.mono fun h => h.2.1)
  refine ⟨g.size a (u.mono And.left), ?_, u.mono (fun h => ⟨h.2.2.1, h.2.2.2.1⟩),
    m.frame (u.mono fun h => h.2.2.1.2) (u.mono fun h => h.2.2.2.2)⟩
  exact (u.and g.good).mono fun h => (le_of_lt (h.1.1.field h.2)).trans (by norm_num)

/-- Low frequency consequence we need from gap analysis. -/
def Audible (c : Course) : Prop :=
  ∀ (i : Hy UnitID) (f : Hy (Room → Ten ℝ)), c.Event i f →
    ∀ {u v : Force} {φ : Hy (X → ℝ)} {g : Force} {a : Hy (ℤ → ℝ)},
    c.channel.Replay (freeze f 0) u v φ g a →
    c.Misses (fun x => c.song x *ᵥ (φ x • v x))

section
variable (c S i v w)

lemma odd_source :
    Eq (α := Force) ((c.book S).oddSource i w (field v)) (freeze (c.clash i w v) 0) := by
  funext _ x
  exact (c.clash_zero i w v x).symm

lemma sealed_source (s : Hy ℝ) :
    Eq (α := Force)
      (fun [UIdx] => c.tag s i • (c.book S).interact (c.book S).H (field v))
      (freeze (c.sealedGong (c.seam s) i v) 0) := by
  funext _ x
  exact (c.gong_zero v (c.tag s i) x).symm

end

lemma field_active (t : Focus.Active (field v) x) : Focus.Active v x := by
  filter_upwards [t] with _ t
  refine closure_minimal ?_ (isClosed_tsupport _) t
  intro z h
  exact subset_tsupport _ fun e => h (congrArg Prod.fst e)

namespace Landing
variable (p : c.Landing i s w v)
include p

lemma plot : Ev (c.Plot (c.seam s)) := p.run.plot (seam_length p.fine)

lemma echo (k : c.Audible) (S : Hy (Finset UnitID)) :
    (c.book S).Echo (c.tag s i • (c.book S).interact (c.book S).H (field v)) := by
  rw [sealed_source]
  exact ⟨fun x => p.event.sound.poly p.run.toStart x 0, k i _ p.event⟩

lemma all_time (vibrates : Ev (freeze (c.sealedGong (c.seam s) i v) 0 ≠ 0)) :
    Ev (∀ x ∈ tsupport (c.tag s i), -(5 * c.site.period) ≤ x 0) := by
  filter_upwards [p.plot, p.past, vibrates] with _ g t vibr x h
  obtain ⟨z, n⟩ := Function.ne_iff.mp vibr
  change c.gong v (c.tag s i) (z, 0) ≠ 0 at n
  obtain ⟨u, a⟩ := gong_location n
  rw [← neg_mul]
  exact g.time (g.supported u) (t _ a) (g.supported h)

lemma cover (a : Focus.Active (field v) x) (k : Ev (c.Shelter (c.seam s) i x)) :
    Ev (c.tag s i x = 1) := by
  filter_upwards [p.plot, p.agent.has, p.tuck, field_active a, k] with _ g h t a k
  exact g.one h (t x a) k

lemma round (a : Focus.Active (c.tag s i) x) :
    Ev (∀ j k, rot j k (c.tag s i ∘ c.χ i) (c.κ i x) = 0) := by
  filter_upwards [p.plot, a] with _ g a
  have t := g.supported a
  exact g.rotation t.1 (g.size.disk (g.into t).1)

lemma proofread (k : c.Audible) (S : Hy (Finset UnitID)) :
    (c.book S).Proofread i s w (field v) where
  small x a := p.size (field_active a)
  odd := by rw [odd_source]; exact p.misses
  sealedWith := by
    refine ⟨c.tag s i,
      p.plot.mono (fun g => ⟨g.cd i, g.compact i⟩), ?_,
      fun _ a => p.run.tile p.agent p.fine a S,
      fun _ => p.round, fun _ => p.cover,
      ?_, p.echo k S⟩
    · intro x
      refine .of_abs_le (.of_forall fun [UIdx] => ?_)
      have b : c.tag s i x ∈ Icc 0 1 := c.badge_bound _ _ _
      rw [abs_of_nonneg b.1, abs_one]
      exact b.2
    · intro h
      apply p.all_time
      filter_upwards [h] with n h
      exact fun e => h ((congrArg (fun f : Force => @f n)
        (c.sealed_source i v S s)).trans e)

end Landing

lemma Run.travel (g : c.Run) (k : c.Audible) (a : c.Agent i) (f : Fine c.scale s)
    (S : Hy (Finset UnitID)) :
    (c.book S).TravelPlan i s c.coeff where
  ticket w := g.ticket a f w
  play {w} _ h := by
    have p : c.Journey i s w := ⟨g, a, f, h.toGoods⟩
    refine ⟨fun x _ => (p.forcing x).trans ?_, fun _ o => Landing.proofread ⟨p, o⟩ k S⟩
    change c.a * c.K * (c.err (c.R x) / c.R x * ‖w x‖) ≲[c.pay]
      ‖w x‖ * (c.a * c.K / c.R x) * c.err (c.R x)
    ugrow []

lemma Run.criterion [Solver.API] [Boiler.PipeAPI] [Boiler.PlateAPI]
    (g : c.Run) (k : c.Audible) : c.channel.Criterion := by
  obtain ⟨S, l⟩ := g.list
  exact Solver.API.solve (c.book S) ⟨g.mild, fun _ => g.point l, l.card,
    fun i _ _ => g.smooth_issue i,
    fun i hi _ f => ⟨_, g.travel k (l.agent i hi) f S⟩⟩

end

open Solver

variable {c : Course} {i : Hy UnitID} {x y : Hy X}

/-! ## The harmonic test after replay

We will use the gap result with real, scalar tests. First a little algebra
allowing us to reassemble the result we need by finite linear combinations.
-/

open MeasureTheory

structure Lull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (v : Hy (X → E)) : Prop where
  int : Ev (Integrable v volume)
  tiny : ‖∫ x, v x‖ ≺[b] 1

namespace Lull

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {b : Budget} {v w : Hy (X → E)}

lemma congr (h : Lull b v) (e : Ev (∀ x, w x = v x)) : Lull b w :=
  ⟨(e.and h.int).mono (fun k => (funext k.1).symm ▸ k.2),
   (Budget.Bound.norm_ev_eq (e.mono fun t => by rw [funext t])).trans_strict h.tiny⟩

lemma add (h : Lull b v) (k : Lull b w) : Lull b (fun x => v x + w x) :=
  ⟨(h.int.and k.int).mono (fun t => t.1.add t.2),
   (Budget.Bound.norm_ev_eq ((h.int.and k.int).mono fun t => integral_add t.1 t.2)).trans_strict
    (by vgrow [h.tiny, k.tiny])⟩

lemma zero : Lull b (fun _ => (0 : E)) :=
  ⟨.of_forall (integrable_zero ..), by simp; ugrow []⟩

lemma sum {ι : Type} {f : Hy (ι → X → E)} (S : Finset ι) (h : ∀ i, Lull b (f i)) :
    Lull b (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | @insert i S n k =>
    simp only [Finset.sum_insert n]
    exact (h i).add k

lemma map [CompleteSpace E] [CompleteSpace F]
    (h : Lull b v) (L : E →L[ℝ] F) : Lull b (L ∘ v) :=
  ⟨h.int.mono (fun t => L.integrable_comp t),
   (Budget.Bound.norm_ev_eq (h.int.mono fun t => L.integral_comp_comm t)).trans_strict
    (by vgrow [h.tiny])⟩

lemma expand [FiniteDimensional ℝ E] [CompleteSpace F] [CompleteSpace G]
    {u : Hy (X → F)} (M : E →L[ℝ] F →L[ℝ] G)
    (h : ∀ L : E →L[ℝ] ℝ, Lull b (fun x => L (v x) • u x)) :
    Lull b (fun x => M (v x) (u x)) := by
  let e := Module.finBasis ℝ E
  have t (i) : Lull b (fun x => M (e.repr (v x) i • e i) (u x)) := by
    refine ((h ((e.coord i).toContinuousLinearMap)).map (M (e i))).congr
      (.of_forall fun [UIdx] x => ?_)
    rw [map_smul, smul_apply, Function.comp_apply, map_smul]
    rfl
  refine (sum Finset.univ t).congr (.of_forall fun [UIdx] x => ?_)
  rw [← sum_apply, ← map_sum, e.sum_repr]

end Lull

variable {d p m : Hy ℝ} {w ψ : Hy (X → ℝ)} {v : Force}

abbrev Key := Square SymIx →L[ℝ] ℝ

section
variable (c) [UIdx] (w ψ : X → ℝ)

def hum (θ : ℝ) (y : X) :=
  w y • c.play.song (y, θ - c.K * ψ y)

def cue (θ : ℝ) (L : Key) : X → ℝ :=
  L ∘ (c.hum w ψ θ)

lemma cue_support (θ : ℝ) (L : Key) : tsupport (c.cue w ψ θ L) ⊆ tsupport w :=
  closure_minimal (fun _ n => subset_tsupport _ fun e => n (by simp [cue, hum, e]))
    (isClosed_tsupport _)

lemma hum_flip (y : X) (H : ∀ θ δ, c.play.song (y, θ + δ) =
    wavelet (c.play.song (y, θ), c.play.song (y, θ + π / 2)) δ) :
    w y • c.song y =
      Real.cos (c.K * ψ y) • c.hum w ψ 0 y +
      Real.sin (c.K * ψ y) • c.hum w ψ (π / 2) y := by
  have h := H (0 - c.K * ψ y) (c.K * ψ y)
  rw [sub_add_cancel, sub_add_eq_add_sub, zero_add] at h
  change c.song y = _ at h
  rw [h, wavelet, smul_add, smul_comm (w y), smul_comm (w y) (Real.sin _)]
  rfl

end

lemma Test.compact (t : c.Test d x w) : Ev (IsCompact (tsupport w)) := by
  filter_upwards [t.supp] with _ h
  exact (isCompact_closedBall x (2 * d)).of_isClosed_subset (isClosed_tsupport _)
    (fun _ u => by simpa [dist_eq_norm] using h _ u)

/-- Setup for testing after replay. `w` incorporates both the low
frequency test and the replay window. -/
structure Listen (c : Course) (d : Hy ℝ) (x : Hy X) (w : Hy (X → ℝ)) : Prop
    extends c.Test d x w where
  start : c.Start
  inside : Inside x
  time : Ev (∀ y ∈ tsupport w, y 0 ≤ 2 * c.site.period)

namespace Listen
variable (t : c.Listen d x w)
include t

lemma field (h : Ev (y ∈ tsupport w)) : Field y :=
  (t.near h).field t.inside

lemma flip (ψ : Hy (X → ℝ)) : Ev (∀ y,
    w y • c.song y = Real.cos (c.K * ψ y) • c.hum w ψ 0 y +
      Real.sin (c.K * ψ y) • c.hum w ψ (π / 2) y) := by
  refine ev_forall.mpr fun y => ?_
  by_cases h : Ev (y ∈ tsupport w)
  · exact (t.start.harmonic (t.field h)).mono fun h => c.hum_flip w ψ y h
  · filter_upwards [ev_not.mpr h] with _ n
    simp [image_eq_zero_of_notMem_tsupport n, hum]

variable (r : ∀ y : Hy X, c.Near y x → Ev (ContDiffAt ℝ ∞ ψ y))
include r

lemma cue_regular (θ : Hy ℝ) (L : Key) : Ev (ContDiff ℝ ∞ (c.cue w ψ θ L)) := by
  simp only [contDiff_iff_contDiffAt]
  refine ev_forall.mpr fun y => ?_
  by_cases h : Ev (y ∈ tsupport w)
  · obtain ⟨_, _, _, _, u⟩ := t.start.observe (t.field h)
    filter_upwards [r y (t.near h), t.smooth, (u.bright.song (θ - c.K * ψ y)).cd] with _ v w' s
    exact L.contDiff.comp_contDiffAt y (w'.contDiffAt.smul (s.comp y (by fun_prop)))
  · filter_upwards [ev_not.mpr h] with _ n
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
      (fun k => n (c.cue_support _ _ _ _ k)))

lemma integrable
    (cv : Ev (ContDiff ℝ ∞ v)) (θ η : Hy ℝ) (L : Key) :
    Ev (Integrable
      (fun y => (c.cue w ψ θ L y * Real.cos (c.K * ψ y + η)) • v y) volume) := by
  have reg : Ev (∀ y ∈ tsupport w, ContDiffAt ℝ ∞ ψ y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun h => r y (t.near h)
  filter_upwards [cv, t.cue_regular r θ L, t.compact, reg] with _ cv cw k g
  have e (y) (n : y ∉ tsupport w) :
      (c.cue w ψ θ L y * Real.cos (c.K * ψ y + η)) • v y = 0 := by
    simp [cue, hum, image_eq_zero_of_notMem_tsupport n]
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun y => ?_)
    (.of_support_subset_isCompact k (fun y h => of_not_not fun n => h (e y n)))
  by_cases h : y ∈ tsupport w
  · have a := (g y h).continuousAt
    exact (cw.continuous.continuousAt.mul (by fun_prop)).smul cv.continuous.continuousAt
  · exact continuousAt_const.congr
      (((isClosed_tsupport w).isOpen_compl.eventually_mem h).mono fun z n => (e z n).symm)

lemma tiny
    (cv : Ev (ContDiff ℝ ∞ v))
    (quiet : ∀ (θ : Hy ℝ) (L : Key) (η : Hy ℝ),
      ‖∫ y, (c.cue w ψ θ L y * Real.cos (c.K * ψ y + η)) • v y‖ ≺[c.scale.poly] 1) :
    ‖∫ y, w y • (c.song y *ᵥ v y)‖ ≺[c.scale.poly] 1 := by
  have a (θ η : Hy ℝ) : Lull c.scale.poly
      (fun y => (Real.cos (c.K * ψ y + η) • c.hum w ψ θ y) *ᵥ v y) := by
    refine Lull.expand (G := Ten ℝ) (v := fun y => Real.cos (c.K * ψ y + η) • c.hum w ψ θ y)
      (u := v) FCalc.mulVec fun L => ?_
    refine Lull.congr ⟨t.integrable r cv θ η L, quiet θ L η⟩ (.of_forall fun [UIdx] y => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  refine (((a 0 0).add (a (π / 2) (-(π / 2)))).congr ?_).tiny
  filter_upwards [t.flip ψ] with _ f y
  rw [add_zero, ← sub_eq_add_neg, Real.cos_sub_pi_div_two,
    ← Matrix.smul_mulVec, f y, Matrix.add_mulVec]

end Listen

/-! ## Magnifying cues -/

abbrev tick (c : Course) (i : Hy UnitID) : Hy (X → ℝ) := fun x => c.κ i x 0

lemma Via.cd (u : c.Via i x) (y : Hy X) (n : c.Near y x) :
    Ev (ContDiffAt ℝ ∞ c.pat.Φ y) :=
  (u.passage y n).seat.obi.ok.phase

lemma Harbor.cd (u : c.Harbor i x) (y : Hy X) (n : c.Near y x) :
    Ev (ContDiffAt ℝ ∞ (c.tick i) y) := by
  obtain ⟨b, e⟩ := u.into n
  filter_upwards [u.station.kit, b.small.tile, e] with _ k t e
  rw [← e]
  exact (contDiff_apply ℝ ℝ (0 : Fin 4)).comp_contDiffAt _ (k.inv_cd t)

lemma Harbor.here (u : c.Harbor i x) (t : Tile y) (n : c.Near (c.χ i y) x) :
    Box y := by
  filter_upwards [(u.into n).1, u.station.kit, t] with _ a k t
  have e : c.κ i (c.χ i y) = y := k.left t
  rwa [e] at a

namespace Test
variable (t : c.Test d x w) (k : c.Pace d p)
include t k

lemma shrink (y : Hy X) : Magnify c.pay p p y 1 w :=
  (t.mag y).shrink t.ne t.ne k.less k.less

variable (s : c.Swell i m c.play.song)
include s

lemma via (u : c.Via i x) (n : c.Near y x) (θ : Hy ℝ) (L : Key) :
    Magnify c.pay p p y m (c.cue w c.pat.Φ θ L) :=
  (((t.shrink k y).smul ((s.exterior (u.water n) θ).shrink c.h_length.ne c.h_length.ne
    k.short k.short)).map L).mono (by ugrow [])

lemma harbor (u : c.Harbor i x) (a : Tile y) (n : c.Near (c.χ i y) x)
    (θ : Hy ℝ) (L : Key) :
    Magnify c.pay p 0 y m (c.cue w (c.tick i) θ L ∘ c.χ i) := by
  have b := u.here a n
  have v : Magnify c.pay p c.fleck y m
      (fun z => c.play.song (c.χ i z, θ - c.K * c.tick i (c.χ i z))) := by
    refine ((s.radar u.station b θ).shrink c.h_length.ne c.fleck_ne k.short .rfl).local_eq ?_
    filter_upwards [u.station.kit, b] with _ k b
    refine (k.left_germ (b.trans_lt (by norm_num [Way.L]))).mono fun z e => ?_
    have j : c.tick i (c.χ i z) = z 0 := congrFun e 0
    simp only [j]
  have h := u.station.pull k.toLength a (t.shrink k _)
  exact Magnify.shrink (((h.smul v).map L).mono (by ugrow []))
    k.ne c.fleck_ne .rfl (by ugrow [])

end Test

lemma cue_x {θ : Hy ℝ} {L : Key} (k : Focus.Active (c.cue w ψ θ L) y) :
    Focus.Active w y :=
  k.mono fun t => c.cue_support _ _ _ _ t

lemma Listen.support (t : c.Listen d x w) (θ : Hy ℝ) (L : Key) :
    Ev (HasCompactSupport (c.cue w ψ θ L)) :=
  t.compact.mono fun k => k.of_isClosed_subset (isClosed_tsupport _) (c.cue_support _ _ _ _)

/-! ## Replay to the gap setting -/

/-- Context with a replay. The source is given by a lift to an
angle variable. -/
structure Review (c : Course) (f : Hy (Room → Ten ℝ))
    (u v : Force) (φ : Hy (X → ℝ)) (g : Force) (a : Hy (ℤ → ℝ)) : Prop
    extends c.channel.Replay (freeze f 0) u v φ g a where
  run : c.Run

variable {f : Hy (Room → Ten ℝ)} {u g : Force} {φ : Hy (X → ℝ)} {a : Hy (ℤ → ℝ)}

namespace Review
variable (r : c.Review f u v φ g a)
include r

lemma contained (h : Focus.Active v x) : c.Rim x :=
  (r.rim.and h).mono fun t => t.1 _ t.2

lemma listen (k : Inside x) (t : c.Test d x w) :
    c.Listen d x (w * φ) where
  toLength := t.toLength
  smooth := by
    have s : Ev (ContDiff ℝ ∞ φ) := by
      simp only [contDiff_iff_contDiffAt]
      exact ev_forall.mpr fun y => (r.window y).sm
    exact (t.smooth.and s).mono fun k => k.1.mul k.2
  supp := t.supp.mono fun e y h => e y (tsupport_mul_subset_left h)
  mag y :=
    ((t.mag y).mul (Magnify.of_sj (r.window y) t.small.bound t.small.bound)).mono (by ugrow [])
  start := r.run.toStart
  inside := k
  time := by
    filter_upwards [r.cut, r.run.rates.time] with _ e p y h
    refine ((abs_le.mp (e y (tsupport_mul_subset_right h))).2).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans p)

lemma track (n : Ev (c.song x *ᵥ (φ x • v x) ≠ 0)) :
    ∃ i : Hy UnitID, c.Track i x := by
  have h := r.run.inside (r.contained (x := x) (n.mono fun t =>
    subset_tsupport _ fun e => t (by simp [e])))
  have s : c.Seen x := by
    by_contra k
    apply ev_not.mp n
    filter_upwards [r.run.silent h.field k] with _ s
    have z : c.song x = 0 := (s.self_of_nhds 0).2
    rw [z, Matrix.zero_mulVec]
  obtain ⟨i, e⟩ := ev_exists.mp s
  exact ⟨i, h, e⟩

lemma misses
    (tiny : ∀ (i : Hy UnitID) (x : Hy X), c.Track i x →
      ∀ (d : Hy ℝ) (w : Hy (X → ℝ)), c.Listen d x w →
        ‖∫ y, w y • (c.song y *ᵥ v y)‖ ≺[c.scale.poly] 1) :
    c.Misses (fun x => c.song x *ᵥ (φ x • v x)) := by
  refine .of fun d x w t n => ?_
  obtain ⟨i, h⟩ := r.track n
  simp only [Matrix.mulVec_smul, smul_smul]
  exact tiny i x h d _ (r.listen h.1 t)

lemma switch (x : Hy X) : Ev (wc c.ref v x = wc c.Q₀ v x) := by
  by_cases h : Focus.Active v x
  · exact (r.run.eq_ref (r.contained h)).mono fun e => by rw [wc, wc, e]
  · filter_upwards [ev_not.mpr h] with _ n
    rw [wc, wc, j2_congr (notMem_tsupport_iff_eventuallyEq.mp n), j2_zero]
    change FCalc.resid (c.ref x) 0 = FCalc.resid (c.Q₀ x) 0
    rw [map_zero, map_zero]

lemma equation (x : Hy X) :
    Ev (wc c.ref v x = g x + c.peal f a (x, 0)) :=
  ((r.switch x).and r.eqn).mono fun e => e.1.trans (e.2 x)

lemma inflate (k : m ≲[c.scale.poly] 1) :
    ∃ M : Hy ℝ, M ≲[c.scale.poly] 1 ∧
      m ≲[c.pay] M ∧ 1 ≲[c.pay] M ∧
      ∀ x : Hy X, Ev (x 0 ≤ 3 * c.site.period) →
        ‖v x‖ ≲[c.pay] M ∧ ‖grad v x‖ ≲[c.pay] M := by
  obtain ⟨n, p, _, t⟩ := c.scale.poly.uniform (fun x => x 0 ≤ 3 * c.site.period)
    (fun x => ‖j1 v x‖) (fun _ => 1) r.poly
  refine ⟨1 + |m| + |n|, by ugrow [k, p], by ugrow [], by ugrow [], fun x h => ?_⟩
  have e : Ev (‖(v x, grad v x)‖ ≤ n) :=
    (t.and h).mono fun w => by simpa only [abs_norm, abs_one, mul_one] using! w.1 x w.2
  vgrow [e]

end Review

private lemma boxed {s : Site} {b : Bool} {i : UnitID} {d r : ℝ} {x : X}
    (t : NodeRange s b i d x) (k : d ≤ r) :
    Gap.boxed s b i r x := by
  obtain ⟨a, b, z, p, e⟩ := t
  exact ⟨⟨a, b⟩, z, p.le.trans k, e⟩

lemma Review.plays (r : c.Review f u v φ g a) (e : c.Event i f) :
    ∃ M, Gap.Plays c.toLoc c.b c.pat c.radars v g (c.peal f a) M := by
  obtain ⟨m, s⟩ := e.sound.1
  obtain ⟨M, b, cost, one, vv⟩ := r.inflate s.cost
  refine ⟨M, b, r.smooth, ?_, fun x h => vv x (h.mono And.right), ?_,
    fun x h => (r.slow x (h.mono And.right)).mono one,
    e.localized.mono (fun k _ _ => k.peal_pi _ _), ?_, ?_⟩
  · filter_upwards [r.rim, r.run.rim] with _ h k x t
    exact image_eq_zero_of_notMem_tsupport (fun n => t.not_ge ((h x n).trans k.2))
  · exact ev_forall.mpr fun x => ev_imp.mpr fun _ => r.equation x
  · filter_upwards [e.localized, r.run.plan] with _ k p x _ θ t
    obtain ⟨i, h⟩ := k.peal_where p _ t
    exact ⟨i, boxed h (by norm_num [Way.L])⟩
  · intro i y θ h
    apply Magnify.shrink _ c.h_length.ne c.fleck_ne .rfl (by ugrow [])
    exact (s.peal r.run.toStart e.localized (r.coeff _) (h.mono And.left)
      (h.mono fun t => t.2.1.trans_lt (by norm_num [Way.L]))
      (h.mono fun t => t.2.2.2) θ).mono cost

private lemma passing {s : Site} {b j : Bool} {i : UnitID} {x : X}
    (t : Strait s b i 9 1 j x) : Gap.passing s b i j x := by
  obtain ⟨l, h, k, a⟩ := t.along
  exact ⟨⟨l, h, k.le⟩, t.flag, a.le, fun b z e => le_of_not_gt fun n =>
    t.clear ⟨h.has, b, z, n.trans (by norm_num [Way.L]), e⟩⟩

namespace Listen

section
variable (t : c.Listen d x w) (k : c.Pace d p) (s : c.Swell i m c.play.song)
include t k s

lemma test (r : ∀ y : Hy X, c.Near y x → Ev (ContDiffAt ℝ ∞ ψ y))
    (θ : Hy ℝ) (L : Key) : Gap.Test c.toLoc p m (c.cue w ψ θ L) where
  rates := ⟨k.pos, k.waves, k.small, s.cost⟩
  smooth := t.cue_regular r θ L
  compact := t.support θ L
  early := t.time.mono fun h y e => h y (c.cue_support _ _ _ _ e)

lemma box (h : c.Harbor i x) (θ : Hy ℝ) (L : Key) :
    Gap.BoxTest c.toLoc c.b c.radars p m (c.cue w (c.tick i) θ L) i where
  toTest := t.test k s h.cd θ L
  zone := ev_forall.mpr fun y => ev_imp.mpr fun e =>
    (h.all y (t.near (cue_x e))).mono fun u => boxed u (by norm_num [Way.L])
  jet _ e := t.harbor k s h (e.mono fun e => e.1.trans (by norm_num [Way.L]))
    (t.near (cue_x (e.mono And.right))) θ L

lemma pass (h : c.Via i x) (θ : Hy ℝ) (L : Key) :
    ∃ j, Gap.PassTest c.toLoc c.b p m (c.cue w c.pat.Φ θ L) i j := by
  obtain ⟨j, ej⟩ : ∃ j, Ev (incoming c.site c.b x = j) :=
    std_zero_iff.mp (Std.of_mem_finite (.const Set.univ) (.of_forall finite_univ) (.of_forall trivial))
  refine ⟨j, t.test k s h.cd θ L, ?_, fun _ e => t.via k s h (t.near (cue_x e)) θ L⟩
  exact ev_forall.mpr fun y => ev_imp.mpr fun e =>
    ((h.all y (t.near (cue_x e))).and ej).mono fun u => u.2 ▸ passing u.1

end

lemma inaudible (t : c.Listen d x w)
    (k : c.Track i x) (cv : Ev (ContDiff ℝ ∞ v))
    (q : Gap.Quiet c.toLoc c.b c.pat c.radars v) :
    ‖∫ y, w y • (c.song y *ᵥ v y)‖ ≺[c.scale.poly] 1 := by
  obtain ⟨m, s⟩ := t.start.song_cloud (i := i)
  obtain ⟨_, p⟩ := t.pace
  rcases t.start.window k.1 k.2 with h|h
  · exact t.tiny h.cd cv fun θ L => q.box (t.box p s h θ L)
  · exact t.tiny h.cd cv fun θ L => q.passing (t.pass p s h θ L).choose_spec

end Listen

lemma Run.audible [Gap.API] (r : c.Run) (k : c.Shadow) : c.Audible := by
  intro i f e u v φ g a replay
  have h : c.Review f u v φ g a := ⟨replay, r⟩
  obtain ⟨_, p⟩ := h.plays e
  have q := Gap.API.gap r.online k r.canon r.radar p
  exact h.misses fun _ _ t _ _ l => l.inaudible t replay.smooth q

end Course
end

section
open House EAlg

lemma finalAPI
    [Solver.API] [Roll.API]
    [Canonical] [RadarTheory] [Envelopes] [Radii]
    [Reduced.ReducedAPI] [WeatherAPI] [CovAPI] [Boiler.PipeAPI] [Boiler.PlateAPI]
    [Gap.API] :
    API where
  rough w on shadow _ _ gust _ vac basket per e b _ _ std rim h cost := by
    obtain ⟨_, _, _, g⟩ := Course.run on (Radii.ok _ on) gust vac basket per e b std rim
      (Canonical.canon w on b) (RadarTheory.exists_radar w on b)
    exact Roll.API.rough (g.link h cost) (g.criterion (g.audible shadow))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Forward.finalAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
