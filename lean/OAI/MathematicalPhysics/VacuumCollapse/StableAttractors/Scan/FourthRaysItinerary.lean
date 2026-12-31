module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.RayPair
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysPrelude
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysCoarseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitChosen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

/-!
# Following coarse itineraries

Forward free travel from a knot is bounded (all directions escape). Thus knots
linked by a free path are either the same, or linked by one flight. This pins
down the itinerary of any reachable path between lenses, and bounds the travel
time. It also bounds the log-frequency change: we compare pairing with the nominal
pose and credit label changes, paying attention to arbitrarily many repeated turns
at one lens.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Dominance Epoch EvRW Price VDom

open Ep Kit
open Real (exp log)

open Ray in
lemma dil_velocity (g : Mat 4) {a : ℝ} (ha : 0 < a) (q : X 3) :
    clock g 0 (a • q) • vel g 0 (a • q) = clock g 0 q • vel g 0 q := by
  rw [clock_dil_null g ha.le, vel_dil_null g ha.le,
    smul_smul, mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]

local notation "scene" => (Region.interior.scene)

epoch_bundle AtlasDay where
  stage := Stage.usually
  chosen := tx_choice
  prep := txPrep
  plan := designed
  seat := seated
attribute [scoped instance] AtlasDay.stage AtlasDay.prep AtlasDay.plan AtlasDay.seat

namespace AtlasDay

variable [Epoch]

lemma lensOf {b : ℋ Bend} (hb : Ev (b ∈ bends)) :
    ∃ l : ℋ Lens, Ev l.Ok ∧ Ev (l.bend = b) := by
  change Ev (∃ l : Lens, _) at hb
  simpa only [Ev.exists_iff, Ev.and_iff] using hb

end AtlasDay

/-! ## Short free paths -/

variable {x y : ℋ Node}

lemma pjump_pt (hx : Ev x.ok) {p : ℋ (X 4)} (h : ¬ K.Lo 0 (x.pt - p)) :
    PJump x (.mk p x.p) := by
  have b : Ev (x.gap (.mk p x.p) = dist x.pt p) := by
    evt []
    rw [Node.gap_max, Node.pt_mk]
    change max _ (max (dist x.dir x.dir) |x.lf - x.lf|) = _
    simp
  exact pjump_iff.mpr ⟨hx, hx, by vdom [h, b]⟩

lemma close_tail {u v : ℋ (X 4)} (d : ¬ K.Lo 0 (u - v)) :
    ¬ K.Lo 0 (X.tail u - X.tail v) := by
  simp_rw [← X.tail_sub]
  have t : Ev (‖X.tail (u - v)‖ ≤ ‖u - v‖) := Ev.all (X.norm_tail_le _)
  vdom! [d, t]

lemma unit_scale (ok : Ev x.ok) :
    ∃ s : ℋ ℝ, Ev (0 < s) ∧ Ev ((x.dil s).freq = 1) := by
  have hp : Ev (0 < x.freq⁻¹) := ok.mono fun h => inv_pos.mpr h.pos
  refine ⟨_, hp, ?_⟩
  evt [ok, hp]
  rw [x.freq_dil hp, inv_mul_cancel₀ ok.pos.ne']

/-- Incidence with a knot. -/
structure Meets [Epoch] (x : ℋ Node) (a : ℋ Knot) : Prop where
  ok : Ev a.Ok
  pt : ¬ K.Lo 0 (x.pt - a.pt)

lemma Meets.time [Epoch] {a : ℋ Knot} (h : Meets x a) :
    ¬ K.Lo 0 (x.t - a.t) := by
  change ¬ K.Lo 0 (x.pt 0 - a.pt 0)
  vdom [h.pt]

namespace AtlasDay
variable [Epoch] [Stage] {a b : ℋ Knot}

lemma shadow_zone (h : PFree scene x y) (hd : K.Lo 0 (y.t - x.t)) {t : ℋ ℝ}
    (ht : Ev (t ∈ Set.Icc x.t y.t)) (short : K.Mag 0 (exp (t - x.t))) :
    Ev ((flow (scene).g t x).pt ∈ Cyl.tube 0.4) := by
  obtain ⟨C, r⟩ := Stage.rim.point
  obtain ⟨p, pz, cl⟩ := h.stays (Stage.regular _) hd ht short
  have np : Ev (‖(flow (scene).g t x).pt - p‖ ≤ 0.01) := by vdom [cl]
  evt [r, pz, np] with r pz np
  have s := Cyl.tube_mem.mp ((r.work 100 ⟨by norm_num, le_rfl⟩).small pz)
  rw [Cyl.tube_mem]
  price only [s, np, Cyl.Fixed.rad_lip (flow (scene).g t x).pt p]

lemma escape_unit (h : PFree scene x y) (ha : Ev a.Ok)
    (exact_pt : Ev (x.pt = a.pt)) (unit : Ev (x.freq = 1)) :
    Ev (y.t < x.t + Δ / 4) := by
  by_contra hn
  have long : Ev (x.t + Δ / 4 ≤ y.t) := by vdom [hn]
  let t : ℋ ℝ := Cyl.endTime station.wide x.t x.z
  have cap : Ev (t ∈ Set.Icc x.t (x.t + Δ / 4) ∧ Cyl.rad (flow (scene).g t x).pt = 1) := by
    evt [Stage.atlas, Stage.room, Stage.period, ha, exact_pt, unit] with A R P o p u
    obtain ⟨ex, e⟩ := (A.knot o).escape (z := x.z) u (by rw [← p]; rfl)
    have xt : x.t = a.t := congrFun p 0
    rw [← xt] at ex e
    exact ⟨⟨ex.lt.le, e.trans (by price only [P, R.long.time, R.tube.time, R.tube.large])⟩, ex.rim⟩
  have dur : K.Lo 0 (y.t - x.t) := by vdom [long, one_le_Δ]
  have tc : Ev (t ∈ Set.Icc x.t y.t) :=
    (cap.and long).mono fun ⟨⟨⟨l, r⟩, _⟩, b⟩ => ⟨l, r.trans b⟩
  have short : ordinary.Dom (t - x.t) 1 := by
    vdom [cap]
  have zone := shadow_zone h dur tc (K.mag_exp_zero short)
  simp only [Cyl.tube_mem] at zone
  vdom [zone, cap]

lemma escape (h : PFree scene x y) (ha : Ev a.Ok) (exact_pt : Ev (x.pt = a.pt)) :
    Ev (y.t < x.t + Δ / 4) := by
  obtain ⟨_, hp, u⟩ := unit_scale h.left
  have e := escape_unit (h.dil (Stage.regular _) hp) ha exact_pt u
  exact e

lemma exit (h : PFree scene x y) (hx : Meets x a) : ordinary.Dom (y.t - x.t) 1 := by
  have e := escape (((pjump_pt h.left hx.pt).symm.free).trans h)
    hx.ok (Ev.all (Node.pt_mk ..))
  change Ev (y.t < a.t + Δ / 4) at e
  vdom [e, hx.time, h.forward]

lemma flight_cost (h : PFree scene x y) (hx : Meets x a) :
    ordinary.Dom (y.lf - x.lf) 1 :=
  h.finite_freq (Stage.regular _) (exit h hx)

/-- Classify free flights by Wiring. -/
lemma flight_exact (h : PFree scene x y) (ha : Ev a.Ok) (hb : Ev b.Ok)
    (hx : Ev (x.pt = a.pt)) (hy : Ev (y.pt = b.pt)) (ne : Ev (a ≠ b)) :
    ∃ r : ℋ Link, Ev (r.Ok ∧ a = r.src ∧ b = r.dst) ∧
      (¬ K.Lo 0 (x.dir - r.left.z.2)) ∧ ¬ K.Lo 0 (y.dir - r.right.z.2) := by
  have reg : Regular scene := Stage.regular _
  have tx : Ev (x.t = a.t) := hx.mono fun e => congrFun e 0
  have ty : Ev (y.t = b.t) := hy.mono fun e => congrFun e 0
  have f : Ev (x.t ≤ y.t) := by
    by_contra nf
    have j := h.stationary reg (by vdom [nf, h.forward])
    have e := Stage.kit.wiring.knot ha hb (by vdom [hx, hy, j.pt])
    obtain ⟨_, e, n⟩ := (e.and ne).exists
    exact n e
  have d : Ev (a.t ≤ b.t ∧ b.t ≤ a.t + Δ / 2) := by
    vdom [tx, ty, f, escape h ha hx, Δ_pos]
  let z : ℋ (Ray.Phase 3) := Ray.dir x.z
  have zf : Ev (Ray.freq z = 1 ∧ z.1 = X.tail a.pt) := by
    evt [h.left, hx] with o hx
    exact ⟨Ray.freq_dir (Node.ok_iff.mp o), by rw [← hx]; rfl⟩
  let w : ℋ Node := flow (scene).g y.t x
  have j : PJump w y := h.shadow reg (K.mag_exp_zero (by vdom [d, tx, ty]))
  have e : Ev (Ray.dflow stationI a.t b.t z = Ray.dir w.z) := by
    obtain ⟨_, r⟩ := reg
    evt [tx, ty, h.left, r] with tx ty o r
    have p := inv_pos.mpr o.pos
    rw [← tx, ← ty]
    change Ray.dir (flow (scene).g y.t (x.dil x.freq⁻¹)).z = _
    rw [flow_dil r o p]
    exact Ray.dir_dil p _
  have step : Close (Ray.dflow stationI a.t b.t z).1 (X.tail b.pt) := by
    unfold Close
    evrw [e]
    change Close (X.tail w.pt) _
    have t := close_tail (u := w.pt) (v := b.pt) (by vdom [j.pt, hy])
    vdom [t]
  rcases Stage.kit.wiring.link ha hb d zf step with eq | ⟨r, ok, left, right⟩
  · obtain ⟨_, e, n⟩ := (eq.and ne).exists
    exact (n e).elim
  unfold Close at right
  evrw [e] at right
  refine ⟨r, ok, ?_, ?_⟩
  · change ¬ K.Lo 0 (z.2 - _)
    vdom [left]
  · apply close_trans j.symm.dir
    change ¬ K.Lo 0 ((Ray.dir w.z).2 - _)
    vdom [right]

lemma flight (h : PFree scene x y) (hx : Meets x a) (hy : Meets y b) (ne : Ev (a ≠ b)) :
    ∃ r : ℋ Link, Ev (r.Ok ∧ a = r.src ∧ b = r.dst) ∧
      (¬ K.Lo 0 (x.dir - r.left.z.2)) ∧ ¬ K.Lo 0 (y.dir - r.right.z.2) := by
  have p := ((pjump_pt h.left hx.pt).symm.free.trans h).trans (pjump_pt h.right hy.pt).free
  have h := flight_exact p hx.ok hy.ok (Ev.all (Node.pt_mk ..)) (Ev.all (Node.pt_mk ..)) ne
  exact h

end AtlasDay

/-! ## Pairing label near a fan -/

local notation "u1" => (1 : ℋ ℝ)

section
open Ray
variable {g : Mat 4} {p : X 3}

lemma clock_vel (hg : Temporal g) (hp : p ≠ 0) :
    clock g 0 p • vel g 0 p = X.cons 1 (speed g 0 p) := by
  conv_lhs => rw [← X.cons_tail (_ • _)]
  congr 1
  · change clock g 0 p * vel g 0 p 0 = 1
    rw [clock_eq hg, inv_mul_cancel₀ (vel_pos hg ((radicand_zero_pos hg).mpr hp)).ne']

lemma log_bound {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    |log a - log b| * min |a| |b| ≤ |a - b| := by
  have one_side (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
      (log x - log y) * |y| ≤ |x - y| := by
    have h := Real.log_le_sub_one_of_pos
      (div_pos (abs_pos.mpr hx) (abs_pos.mpr hy))
    rw [Real.log_div (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hy), Real.log_abs, Real.log_abs] at h
    price only [h, hy]
  price only [one_side a b ha hb, one_side b a hb ha]

lemma log_difference {P : Gauge} {a b : ℋ ℝ}
    (ha : P.Dom u1 a) (hb : P.Dom u1 b) :
    P.Dom (log a - log b) (a - b) := by
  have h : Ev (a ≠ 0 ∧ b ≠ 0) := Ev.and (by vdom [ha]) (by vdom [hb])
  have e : Ev (|log a - log b| * min |a| |b| ≤ |a - b|) :=
    h.mono fun ⟨ha, hb⟩ => log_bound ha hb
  dominance only [e, ha, hb]

lemma log_dom {P : Gauge} {a : ℋ ℝ}
    (h : P.Dom u1 a) (h' : P.Dom a 1) : P.Dom (log a) 1 := by
  have l := log_difference h (b := 1) (by dominance only)
  simp only [Real.log_one, sub_zero] at l
  dominance only [l, h']

lemma len_cmp {n : ℕ} {P : Gauge} {u : ℋ (X n)} :
    P.Dom (len u) ‖u‖ ∧ P.Dom u (len u) := by
  exact ⟨Kit.len_dom (by dominance only), by vdom! [Ev.all (norm_le_len u)]⟩

lemma unit_bounds {n : ℕ} {u : ℋ (X n)} (P : Gauge) (h : Ev (len u = 1)) :
    P.Dom u 1 ∧ P.Dom u1 ‖u‖ := by
  constructor <;> vdom! [len_cmp (P := P) (u := u), h]

lemma dot_bd {n : ℕ} (P : Gauge) (u v : ℋ (X n)) :
    P.Dom (u ⬝ᵥ v) (‖u‖ * ‖v‖) := by
  exact Kit.dot_dom (by dominance only) (by dominance only)

end

namespace Stage
open Ray

variable [Epoch] [Stage] {l : ℋ Lens}

def pair [Cur] (l : Lens) (p : X 3) : ℝ :=
  cov (stationI l.pt) 0 p ⬝ᵥ l.bend.vel

lemma reg_inside : Kit.Reg stationI := regular .interior

lemma adm (z : ℋ (X 4)) : ordinary.Adm (stationI z) := by
  obtain ⟨_, h, t⟩ := reg_inside.compact z
  have temporal := (regular .interior).choose_spec.mono fun r => (r z).1.temporal
  exact ⟨temporal, (h.post t.temporalSize_cont).dom⟩

lemma rule_unit (h : Ev l.Ok) : Ev (len l.z.2 = 1) :=
  (atlas.and h).mono fun ⟨a, o⟩ => (a.flight (c := .rule l) o).unit

lemma bend_vel (h : Ev l.Ok) :
    Ev (l.bend.vel = tangent stationI l.pt l.z.2) := by
  evt [(adm l.pt).temporal, rule_unit h] with hg u
  exact clock_vel hg (len_pos.mp (u.symm ▸ zero_lt_one))

lemma bend_finite (h : Ev l.Ok) :
    ordinary.Dom l.bend.vel 1 := by
  evrw [bend_vel h]
  exact reg_inside.tangent_bound _ (Aim.shell (rule_unit h))

/-- Unit direction in the power neighbourhood of the fan. -/
structure Fan (l : ℋ Lens) (p : ℋ (X 3)) : Prop where
  ok : Ev l.Ok
  unit : Ev (len p = 1)
  near : ∃ q : ℋ (X 3), Ev (q ∈ l.bend.fan) ∧ ¬ K.Lo 0 (p - q)

variable {p q : ℋ (X 3)}

lemma Fan.bounds (h : Fan l p) :
    ordinary.Dom (pair l p) 1 ∧ ordinary.Dom u1 (pair l p) := by
  obtain ⟨q, hq, cl⟩ := h.near
  have sep : Ev (mapBound⁻¹ ≤ dist l.z.2 q) := by
    evt [atlas, h.ok, hq] with a o qf
    obtain ⟨_, u, e⟩ := qf
    exact (a.lens o).sep u |>.trans (le_of_eq (congrArg _ e))
  constructor
  · exact (Kit.dot_dom (reg_inside.coat_bound _ (Aim.shell h.unit)) (bend_finite h.ok)).trans
      (by dominance only)
  · unfold pair
    evrw [bend_vel h.ok]
    apply reg_inside.transverse _ h.unit (rule_unit h.ok)
    vdom [sep, cl, show 0 < mapBound⁻¹ from inv_pos.mpr map_pos]

lemma Fan.pay (h : Fan l p) : ordinary.Dom (log (pair l p)) 1 :=
  log_dom h.bounds.2 h.bounds.1

lemma Fan.lip (hp : Fan l p) (hq : Fan l q) :
    ordinary.Dom (log (pair l p) - log (pair l q)) (dist p q) := by
  apply (log_difference hp.bounds.2 hq.bounds.2).trans
  unfold pair
  simp_rw [← sub_dotProduct]
  have dc : ordinary.Dom (coat stationI l.pt p - coat stationI l.pt q) (dist p q) :=
    reg_inside.coat_lip (Aim.shell hq.unit) (Aim.shell hp.unit) (by vdom []) (by vdom! [])
  exact (Kit.dot_dom dc (bend_finite hp.ok)).trans (by dominance only)

lemma Fan.label_lip (hx : Fan l x.dir) (hy : Fan l y.dir) :
    ordinary.Dom (label scene l.bend x - label scene l.bend y) (x.gap y) := by
  change ordinary.Dom (x.lf + log (pair l x.dir) - (y.lf + log (pair l y.dir))) _
  have d : Ev (dist x.dir y.dir ≤ x.gap y) := Ev.all Node.dist_dir_le_gap
  have ll : Ev (|x.lf - y.lf| ≤ x.gap y) := Ev.all Node.abs_lf_le_gap
  vdom [hx.lip hy, d, ll]

end Stage

/-! ## Nominal label -/

namespace AtlasDay
open scoped VPrice
open Ray
variable [Epoch]

/-- Nominal value of label along the whole model sweep. -/
def stamp [Cur] (l : Lens) := log ((l.leg.pole 0)⁻¹)
def pose [Cur] (l : Lens) (θ : ℝ) : Node := (l.t, l.leg.sweep stationI θ)
def value [Cur] (l : Lens) (x : Node) := label scene l.bend x - stamp l

omit [Epoch] in
lemma pole_ne {G : X 4 → Mat 4} {s : Leg} (h : s.Live G) : s.pole 0 ≠ 0 := by
  have p := vel_pos h.temporal ((radicand_zero_pos h.temporal).mpr h.ruling_ne)
  rw [h.ruling_vel, Pi.neg_apply, neg_pos] at p
  exact p.ne

lemma bend_vel_pole [Cur] {l : Lens} (h : l.leg.Live stationI) :
    l.bend.vel = (l.leg.pole 0)⁻¹ • l.leg.pole := by
  let q := l.leg.ruling stationI
  let a := (len q)⁻¹
  have p : 0 < a := inv_pos.mpr (len_pos.mpr h.ruling_ne)
  let g := stationI l.pt
  have v : vel g 0 q = -l.leg.pole := h.ruling_vel
  change clock g 0 (a • q) • vel g 0 (a • q) = _
  rw [dil_velocity g p]
  have t : Temporal g := h.temporal
  rw [clock_eq t, v, Pi.neg_apply, inv_neg, neg_smul, smul_neg, neg_neg]

lemma nominal [Cur] {l : Lens} (h : l.leg.Live stationI) (θ : ℝ) :
    (pose l θ).ok ∧ value l (pose l θ) = 0 := by
  let x := pose l θ
  have o : x.ok := Node.ok_iff.mpr (h.sweep_ne θ)
  let g := stationI l.pt
  have v : cov g 0 x.p = g.mv ((l.leg.frame θ).tp 0) := by
    rw [← h.sweep_vel θ]
    exact (mv_vel h.temporal ..).symm
  have u : cov g 0 x.p ⬝ᵥ l.leg.pole = 1 := by
    rw [v, dotProduct_comm, ← Leg.frame_pole _ θ]
    exact congrFun (congrFun (h.frame θ) 3) 0
  have eqn : x.freq * (cov g 0 x.dir ⬝ᵥ l.bend.vel) = (l.leg.pole 0)⁻¹ := by
    have c := cov_dil_null g o.pos.le x.dir
    rw [Node.freq_smul_dir o] at c
    rw [← smul_eq_mul, ← smul_dotProduct, ← c, bend_vel_pole h, dotProduct_smul, u,
      smul_eq_mul, mul_one]
  refine ⟨o, sub_eq_zero.mpr ?_⟩
  change log x.freq + log (cov g 0 x.dir ⬝ᵥ l.bend.vel) = log _
  rw [← eqn, Real.log_mul o.pos.ne']
  exact right_ne_zero_of_mul (eqn.symm ▸ inv_ne_zero (pole_ne h))

variable [AtlasDay] {l k : ℋ Lens}

lemma draft {p : ℋ Port} (h : Ev (board.IsWire p)) : TxDraft p (wire p) :=
  (TxPrep.restored h (chosen p h)).draft

lemma many {p : ℋ Port} (h : Ev (board.IsWire p)) : Ev (0 < (wire p).n) :=
  (draft h).many 1

lemma stamp_bd (ok : Ev l.Ok) : ordinary.Dom (stamp l) 1 := by
  obtain ⟨_, s, cv, o⟩ := (draft (p := l.track) (ok.mono fun h => h.1)).compact
    (i := l.index) (ok.mono fun h => h.2)
  have e : Cv (l.leg.pole 0) (s.pole 0) :=
    ((continuous_apply 3).tendsto _).comp (((continuous_apply 0).tendsto _).comp cv.F)
  have ne := pole_ne o.toOk.live
  let c := log ((s.pole 0)⁻¹)
  have g : Cv (stamp l) c := (e.inv₀ ne).log (inv_ne_zero ne)
  exact g.dom

lemma pose_info (ok : Ev l.Ok) (θ : ℝ) :
    Ev (pose l θ).ok ∧ Ev (value l (pose l θ) = 0) :=
  Ev.and_iff.mp <| (Stage.atlas.and ok).mono fun ⟨a, o⟩ =>
    nominal (a.lens o).leg.toOk.live _

open Scan.Stage Ep.Stage

lemma congr_value (ok : Ev l.Ok) {s : ℋ ℝ} (p : Ev (0 < s))
    (ox : Ev x.ok) {θ : ℝ} (u : θ ∈ Set.Icc 0 1) (j : PJump (x.dil s) (pose l θ)) :
    ¬ K.Lo 0 (log s + value l x) := by
  have f : Ev ((pose l θ).dir ∈ l.bend.fan) := Ev.all ⟨θ, u, rfl⟩
  have dx : Fan l (x.dil s).dir :=
    ⟨ok, j.left.mono fun h => Node.len_dir h, _, f, j.dir⟩
  have dl : Fan l (pose l θ).dir :=
    ⟨ok, j.right.mono fun h => Node.len_dir h, _, f, by vdom []⟩
  have e : Ev (label scene l.bend (x.dil s) - label scene l.bend (pose l θ) =
      log s + value l x) := by
    evt [p, ox, (pose_info ok θ).2] with p ox o
    unfold value at *
    rw [label_dil ox p]
    price only [o]
  vdom [e, j.gap, dx.label_lip dl]

/-- Later (or same) bend of the same wire. -/
structure Follows [Cur] (l k : Lens) : Prop where
  track : l.track = k.track
  epoch : l.epoch = k.epoch
  time : l.t ≤ k.t

omit [AtlasDay] in
lemma Follows.trans [Cur] {a b c : Lens} (h : Follows a b) (h' : Follows b c) :
    Follows a c :=
  ⟨h.track.trans h'.track, h.epoch.trans h'.epoch, h.time.trans h'.time⟩

section
variable [Cur] {C : ℝ} {r : Link}
omit [AtlasDay] in
lemma src_lens (j : r.Join C) {l : Lens} (e : Knot.bend l = r.src) :
    l = r.leftLens ∧ r.left = .fan l 1 ∧ r.start = (pose l 1).z := by
  rw [← j.src, Link.left] at e
  unfold Link.left Link.start
  split at e
  · contradiction
  rename_i h
  cases Knot.bend.inj e
  exact ⟨rfl, ite_eq_right h, ite_eq_right h⟩

omit [AtlasDay] in
lemma dst_lens (j : r.Join C) {l : Lens} (e : Knot.bend l = r.dst) :
    l = r.rightLens ∧ r.right = .fan l 0 ∧ r.stop = (pose l 0).z := by
  rw [← j.dst, Link.right] at e
  unfold Link.right Link.stop
  split at e
  · rename_i h
    cases Knot.bend.inj e
    exact ⟨rfl, ite_eq_left h, ite_eq_left h⟩
  · contradiction

end

lemma distinct (h : PFree scene x y) (hx : Meets x (.bend l)) (hy : Meets y (.bend k))
    (ne : Ev (l ≠ k)) :
    Ev (Follows l k) ∧
    Ev (mapBound⁻¹ ≤ k.t - l.t) ∧
    ¬ K.Lo 0 (value l x - value k y) := by
  obtain ⟨r, j, dl, _⟩ := flight h hx hy (ne.mono fun n e => n (Knot.bend.inj e))
  have fl : Ev (Follows l k ∧ mapBound⁻¹ ≤ k.t - l.t ∧
      Scan.flow (scene).g k.t (pose l 1) = pose k 0 ∧
      r.left.z.2 = (pose l 1).dir) := by
    evt [atlas, j] with a h
    obtain ⟨o, el, ek⟩ := h
    have j := a.link o
    obtain ⟨ll, left, st⟩ := src_lens j el
    obtain ⟨kk, _, sp⟩ := dst_lens j ek
    have step := j.step.1
    rw [← el, ← ek] at step
    refine ⟨⟨by rw [ll, kk]; rfl, by rw [ll, kk]; rfl,
      sub_nonneg.mp ((inv_pos.mpr map_pos).le.trans step)⟩, step, ?_, by rw [left]; rfl⟩
    have u := j.join
    rw [← el, ← ek, st, sp] at u
    exact Prod.ext rfl u
  simp only [Ev.and_iff] at fl
  obtain ⟨fol, gap, join, left⟩ := fl
  refine ⟨fol, gap, ?_⟩
  evrw [left] at dl
  have pt : ¬ K.Lo 0 (x.pt - (pose l 1).pt) := hx.pt
  obtain ⟨s, p, jx⟩ := match_jump h.left (pose_info hx.ok 1).1 pt dl
  have reg : Scan.Regular scene := Stage.regular _
  have jy : PJump (y.dil s) (pose k 0) := by
    have h' := jx.symm.free.trans (h.dil reg p)
    have jy := pjump_pt (p := k.pt) h'.right hy.pt
    have path := h'.trans jy.free
    have start : Meets (pose l 1) (.bend l) := by
      refine ⟨hx.ok, ?_⟩
      change ¬ K.Lo 0 (l.pt - l.pt)
      vdom []
    have q := jy.trans (path.shadow reg (K.mag_exp_zero (exit path start))).symm
    change PJump (y.dil s) (Scan.flow (scene).g k.t (pose l 1)) at q
    unfold PJump at q
    evrw [join] at q
    exact q
  have vx := congr_value hx.ok p h.left (by constructor <;> norm_num) jx
  have vy := congr_value hy.ok p h.right (by constructor <;> norm_num) jy
  vdom [vx, vy]

/-! ## Repeated-turn accounting

An instantaneous potential is `value` at either end of a turn:
log pairing with ruling minus log pairing in the nominal pose.
A turn spends at most its cost in change of potential. Free links at one lens pay
at most O(1) times the budgets, **including both endpoint tolerances**; the other
links connect two poses of potential zero, to power accuracy, and we use a small
portion of elapsed itinerary time to pay those errors.
-/

/-- State in the aperture of a bend. -/
def Hit [Cur] (e : ℝ) (x : Node) (l : Lens) : Prop :=
  l.Ok ∧ Turn scene e l.bend x x

local notation "L" => (log K.val)

def Paid [Cur] (e : ℝ) (x y : Node) (l k : Lens) : Prop :=
  Follows l k ∧ |value l x - value k y| ≤ L * e + (k.t - l.t) / L

def Account [Cur] (w : ℝ) (R : ℝ → Node → Node → Prop) : Prop :=
  ∀ (x y : Node) (e : ℝ), R e x y → e ≤ w →
    ∀ (l k : Lens) (a b : ℝ), Hit a x l → Hit b y k → a ≤ w → b ≤ w →
      Paid (3 * e + a + b) x y l k

omit [AtlasDay] in
lemma paid_trans [Cur] (hw : 1 ≤ L)
    {l m k : Lens} {x u v y : Node} {e f g d : ℝ}
    (p : Paid e x u l m) (t : Turn scene f m.bend u v) (q : Paid g v y m k)
    (le : e + f + g ≤ d) : Paid d x y l k := by
  refine ⟨p.1.trans q.1, ?_⟩
  have r : |value m u - value m v| ≤ f := by unfold value; price only [t.label]
  price only [hw, le, p.2, r, q.2]

omit [AtlasDay] in
lemma account_reach [Cur] (hL : 1 ≤ L)
    {w : ℝ} (free : Account w (Free scene)) : Account w (Reach scene) := by
  intro x y e h
  induction h with
  | free h => exact free _ _ _ h
  | @step e f g ε x u v y B _ t last le ih =>
    intro small l k a b xl yk al bl
    obtain ⟨m, o, rfl⟩ := t.mem
    have left : Hit f u m :=
      ⟨o, t.left, t.left, t.mem, t.left_pt, t.left_pt, t.left_fan, t.left_fan,
        by rw [sub_self, abs_zero]; exact t.nonneg⟩
    have right : Hit f v m := ⟨o, t.noop⟩
    have sub : e ≤ w ∧ f ≤ w ∧ g ≤ w := by
      rename_i path
      price only [path.nonneg, last.nonneg, t.nonneg, le, small]
    exact paid_trans hL
      (ih sub.1 _ _ _ _ xl left al sub.2.1) t
      (free _ _ _ last sub.2.2 _ _ _ _ right yk sub.2.1 bl)
      (by price only [le])

structure At (x : ℋ Node) (l : ℋ Lens) : Prop where
  hit : ∃ e : ℋ ℝ, ¬ K.Lo 0 e ∧ Ev (Hit e x l)

omit [AtlasDay] in
lemma At.pt (h : At x l) : Meets x (.bend l) ∧ Fan l x.dir := by
  obtain ⟨e, s, u⟩ := h.hit
  have o := u.mono fun h => h.1
  have p : PTurn scene l.bend x x := ⟨e, s, u.mono fun h => h.2⟩
  exact ⟨⟨o, p.left_pt⟩, o, p.left.mono (fun h => Node.len_dir h), p.left_fan⟩

lemma account {w : ℋ ℝ} (sw : ¬ K.Lo 0 w) :
    Ev (Account w (Reach scene)) := by
  suffices h : Ev (Account w (Free scene)) from
    ((K.large_log 1).and h).mono fun ⟨a, f⟩ => account_reach a f
  unfold Account
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro x y e h ew l k a b hx hy aw bw
  have ep := h.mono fun h => h.nonneg
  have ap := hx.mono fun h => h.2.nonneg
  have bp := hy.mono fun h => h.2.nonneg
  have se : ¬ K.Lo 0 e := by vdom [ew, ep, sw]
  have p : PFree scene x y := ⟨e, se, h⟩
  have X : At x l := ⟨a, by vdom [ap, aw, sw], hx⟩
  have Y : At y k := ⟨b, by vdom [bp, bw, sw], hy⟩
  unfold Paid
  rw [Ev.and_iff]
  by_cases ne : Ev (l ≠ k)
  · obtain ⟨fol, t, d⟩ := distinct p X.pt.1 Y.pt.1 ne
    have small : Ev (L * |value l x - value k y| ≤ mapBound⁻¹) := by
      dominance only [d, K.log_mag, map_pos]
    refine ⟨fol, ?_⟩
    evt [t, small, K.large_log 1, ap, bp, ep] with t sm p a' b' e'
    apply le_add_of_nonneg_of_le (by price only [p, a', b', e'])
    rw [le_div_iff₀ (by price only [p]), mul_comm]
    exact sm.trans t
  have eq : Ev (k = l) := by
    have e : Ev (l = k) := by simpa [Ne, Ev.not_iff] using ne
    exact e.mono fun e => e.symm
  evrw [eq] at hy
  evrw [eq]
  refine ⟨Ev.all ⟨rfl, rfl, le_rfl⟩, ?_⟩
  have Y : At y l := ⟨b, by vdom [bp, bw, sw], hy⟩
  have c := (X.pt.2.label_lip Y.pt.2).trans
    (gap_short (Stage.regular _) h se (exit p X.pt.1))
  obtain ⟨C, d⟩ := c
  evt [d, hx, hy, ep, K.large_log (max C 0)] with d xl yl e' big
  rw [sub_self, zero_div, add_zero]
  have t : |y.t - x.t| ≤ a + b := by
    have p := xl.2.left_pt
    have q := yl.2.left_pt
    change |y.pt 0 - x.pt 0| ≤ _
    vprice only [p, q]
  unfold value
  rw [sub_sub_sub_cancel_right]
  exact d.trans (by price only [t, e', big])

lemma remains (ok : Ev l.Ok) :
    Ev (0 < l.remaining ∧ l.remaining ≤ 2.06 * Ep.b * L) := by
  have w : Ev (board.IsWire l.track) := ok.mono fun h => h.1
  evt [atlas, ok, (draft w).ok, (draft w).start, wire_delay _ w, K.large_log 1] with a o wd ws d p
  refine ⟨(a.lens o).remaining, ?_⟩
  have hi := o.2
  have t := wd.cut_le (Nat.zero_le _) hi.le
  rw [ws, Wire.cut, ite_eq_left hi] at t
  have t' := t.trans (wd.ok _ hi).lt₁.le
  rw [Lens.remaining, mark_add]
  change _ - (((wire l.track).leg l.index).t + mark l.epoch) ≤ _
  unfold delay at d
  have r := (div_le_iff₀ (zero_lt_one.trans_le p)).mp d.2
  have s := (le_div_iff₀ (zero_lt_one.trans_le p)).mp d.1
  linarith only [r, s, p, t']

omit [AtlasDay] in
lemma Follows.end_time [Cur] {l k : Lens} (h : Follows l k) :
    l.t + l.remaining = k.t + k.remaining := by
  rw [Lens.remaining, Lens.remaining, h.track, h.epoch]
  abel

lemma At.value_lf (h : At x l) : ordinary.Dom (value l x - x.lf) 1 := by
  obtain ⟨_, f⟩ := h.pt
  change ordinary.Dom (x.lf + log (pair l x.dir) - stamp l - x.lf) 1
  vdom [f.pay, stamp_bd f.ok]

lemma trace_path (h : PReach scene x y) (hx : At x l) (hy : At y k) :
    Ev (Follows l k) ∧ ordinary.Dom (y.lf - x.lf) 1 := by
  obtain ⟨a, sa, xa⟩ := hx.hit
  obtain ⟨b, sb, yb⟩ := hy.hit
  obtain ⟨e, se, p⟩ := h
  have sw : ¬ K.Lo 0 (max e (max a b)) := by vdom [se, sa, sb]
  have d : Ev (Paid (3 * e + a + b) x y l k) := by
    evt [account sw, p, xa, yb] with acc p xa yb
    exact acc _ _ _ p (le_max_left ..) _ _ _ _ xa yb (by price only) (by price only)
  obtain ⟨f, c⟩ := Ev.and_iff.mp d
  have slack : Ev ((k.t - l.t) / L ≤ 2.06 * Ep.b) := by
    evt [f, remains hx.pt.2.ok, remains hy.pt.2.ok, K.large_log 1] with f r s p
    rw [div_le_iff₀ (zero_lt_one.trans_le p)]
    price only [r, s, f.end_time]
  have small : ¬ K.Lo 0 (L * (3 * e + a + b)) := by dominance only [se, sa, sb, K.log_mag]
  have bd : ordinary.Dom (value l x - value k y) 1 := by vdom [small, c, slack]
  exact ⟨f, by vdom [bd, hx.value_lf, hy.value_lf]⟩

omit [AtlasDay] in
lemma turn_at {b : ℋ Bend} (h : PTurn scene b x y) : ∃ l : ℋ Lens, At x l := by
  obtain ⟨l, ok, eqn⟩ := lensOf h.mem
  obtain ⟨a, sa, t⟩ := h.symm.noop
  evrw [← eqn] at t
  exact ⟨l, a, sa, ok.and t⟩

/-- Split a path into three portions, tracing an itinerary from first turn
through last turn. -/
lemma split (h : PReach scene x y) :
    PFree scene x y ∨
    ∃ (u v : ℋ Node) (l k : ℋ Lens), PFree scene x u ∧ PReach scene u v ∧
      PFree scene v y ∧ Meets u (.bend l) ∧ Meets v (.bend k) ∧
      Ev (Follows l k) ∧ ordinary.Dom (v.lf - u.lf) 1 := by
  rcases h.split with r | ⟨u, _, _, v, _, _, p, i, m, j, r⟩
  · exact Or.inl r
  right
  obtain ⟨l, first⟩ := turn_at i
  obtain ⟨k, last⟩ := turn_at j.symm
  have mid := (i.reach.trans m).trans j.reach
  exact ⟨u, v, l, k, p, mid, r, first.pt.1, last.pt.1, trace_path mid first last⟩

/-! ## Reading route information -/

lemma travel_freq {a : ℋ Knot} (h : PReach scene x y) (hx : Meets x a) :
    K.Mag 0 (y.freq / x.freq) := by
  rw [mag_freq_iff h.left h.right]
  apply K.mag_exp_zero
  rcases split h with r | ⟨_, _, _, _, p, _, q, _, hv, _, d⟩
  · exact flight_cost r hx
  vdom [flight_cost p hx, d, flight_cost q hv]

lemma hop (h : PFree scene x y) (hx : Meets x (.bend l)) (hy : Meets y (.bend k)) :
    Ev (Follows l k) := by
  by_cases eq : Ev (l = k)
  · evrw [eq]
    exact Ev.all ⟨rfl, rfl, le_rfl⟩
  · exact (distinct h hx hy (Ev.not_iff.mpr eq)).1

lemma follow (h : PReach scene x y) (hx : Meets x (.bend l)) (hy : Meets y (.bend k)) :
    Ev (Follows l k) := by
  rcases split h with r | ⟨_, _, _, _, p, _, q, hu, hv, f, _⟩
  · exact hop r hx hy
  evt [f, hop p hx hu, hop q hv hy] with f i j
  exact (i.trans f).trans j

variable {a b : ℋ Addr} {i j : ℋ ℤ}

omit [AtlasDay] in
lemma source_gate [Cur] {r : Link} {C : ℝ} (j : r.Join C)
    {a : Addr} {i : ℤ} (e : Knot.gate a i = r.src) (many : 0 < (wire r.track).n) :
    r.track.gate = a ∧ r.dst = .bend ⟨r.track, 0, i⟩ ∧ r.left = .stem r.track i := by
  rw [← j.src, Link.left] at e
  split at e
  · rename_i z
    obtain ⟨rfl, rfl⟩ := Knot.gate.inj e
    rw [Link.dst, z, knot, ite_eq_left many]
    exact ⟨rfl, rfl, ite_eq_left z⟩
  · contradiction

lemma enter {m : ℋ Knot} (h : PFree scene x y) (hx : Meets x (.gate a i)) (hy : Meets y m)
    (ne : Ev (Knot.gate a i ≠ m)) :
    ∃ p : ℋ Port, Ev (board.IsWire p ∧ p.gate = a ∧ m = .bend ⟨p, 0, i⟩) ∧
      ¬ K.Lo 0 (x.dir - (gateZ p).2) := by
  obtain ⟨r, j, d, _⟩ := flight h hx hy ne
  have hw : Ev (board.IsWire r.track) := j.mono fun h => h.1.1
  have e := ((atlas.and j).and (many hw)).mono fun ⟨⟨a, ⟨o, s, _⟩⟩, n⟩ =>
    source_gate (a.link o) s n
  simp only [Ev.and_iff] at e
  evrw [e.2.2] at d
  refine ⟨r.track, hw.and (e.1.and ?_), d⟩
  exact (j.and e.2.1).mono fun ⟨j, k⟩ => j.2.2.trans k

lemma no_gate (h : PFree scene x y) (hx : Meets x (.gate a i)) (hy : Meets y (.gate b j))
    (ne : Ev ((a, i) ≠ (b, j))) : False := by
  obtain ⟨_, e, _⟩ := enter h hx hy (ne.mono fun n e =>
    n (Prod.ext (Knot.gate.inj e).1 (Knot.gate.inj e).2))
  obtain ⟨_, _, _, e⟩ := e.exists
  contradiction

lemma start (h : PFree scene x y) (hx : Meets x (.gate a i)) (hy : Meets y (.bend l)) :
    Ev (l.track.gate = a ∧ l.epoch = i ∧ l.index = 0) ∧
      ¬ K.Lo 0 (x.dir - (gateZ l.track).2) := by
  obtain ⟨p, j, d⟩ := enter h hx hy (Ev.all (by intro _ _; contradiction))
  have e : Ev (l = ⟨p, 0, i⟩) := j.mono fun h => Knot.bend.inj h.2.2
  constructor
  · evrw [e]; exact j.mono fun h => ⟨h.2.1, rfl, rfl⟩
  · evrw [e]; exact d

omit [AtlasDay] in
lemma dest_gate [Cur] {r : Link} {C : ℝ} (j : r.Join C)
    {a : Addr} {i : ℤ} (e : Knot.gate a i = r.dst) :
    (board.dst r.track).gate = a ∧ r.epoch + board.shift r.track = i ∧
    r.right = .stem (board.dst r.track) i := by
  rw [← j.dst, Link.right] at e
  split at e
  · contradiction
  · rename_i n
    obtain ⟨rfl, rfl⟩ := Knot.gate.inj e
    exact ⟨rfl, rfl, ite_eq_right n⟩

lemma stop (h : PFree scene x y) (hx : Meets x (.bend l)) (hy : Meets y (.gate b j)) :
    Ev ((board.dst l.track).gate = b ∧ l.epoch + board.shift l.track = j) ∧
      ¬ K.Lo 0 (y.dir - (gateZ (board.dst l.track)).2) := by
  obtain ⟨r, e, _, d⟩ := flight h hx hy (Ev.all (by intro _ _; contradiction))
  have el : Ev (l = r.leftLens) :=
    (atlas.and e).mono fun ⟨a, e⟩ => (src_lens (a.link e.1) e.2.1).1
  have last := (atlas.and e).mono fun ⟨a, e⟩ => dest_gate (a.link e.1) e.2.2
  simp only [Ev.and_iff] at last
  evrw [last.2.2] at d
  constructor
  · evrw [el]; exact last.1.and last.2.1
  · evrw [el]; exact d

lemma enter_port {p : ℋ Port} (h : PFree scene x y) (hp : Ev (board.HasPort p))
    (hx : Meets x (.gate p.gate i)) (hy : Meets y (.bend l))
    (ang : ¬ K.Lo 0 (x.dir - (gateZ p).2)) :
    Ev (l.track = p ∧ l.epoch = i ∧ l.index = 0) := by
  obtain ⟨e, d⟩ := start h hx hy
  obtain ⟨g, f⟩ := Ev.and_iff.mp e
  have w : Ev (board.IsWire l.track) := hy.ok.mono fun (h : l.Ok) => h.1
  have q : Ev (board.HasPort l.track) := w.mono fun h => .inr h.out
  refine Ev.and ?_ f
  by_contra n
  exact (close_trans (close_symm d) ang) (Seated.angle q hp (Ev.not_iff.mpr n) g)

lemma launch {p : ℋ Port} (h : PReach scene x y) (hp : Ev (board.HasPort p)) (hl : Ev l.Ok)
    (hx : ¬ K.Lo 0 (x.pt - gatePt p.gate i)) (hy : ¬ K.Lo 0 (y.pt - l.pt))
    (ang : ¬ K.Lo 0 (x.dir - (gateZ p).2)) :
    Ev (board.IsWire p ∧ l.track = p ∧ l.epoch = i) := by
  have X : Meets x (.gate p.gate i) := ⟨hp.mono fun h => h.gate, hx⟩
  have Y : Meets y (.bend l) := ⟨hl, hy⟩
  suffices e : Ev (l.track = p ∧ l.epoch = i) by
    evt [e, hl] with e o
    exact ⟨e.1 ▸ o.1, e⟩
  rcases split h with r | ⟨_, _, _, _, r, _, q, hu, hv, f, _⟩
  · exact (enter_port r hp X Y ang).mono fun e => ⟨e.1, e.2.1⟩
  evt [enter_port r hp X hu ang, f, hop q hv Y] with e f j
  rw [← (f.trans j).track, ← (f.trans j).epoch]
  exact ⟨e.1, e.2.1⟩

lemma gates (h : PReach scene x y) (hx : Meets x (.gate a i)) (hy : Meets y (.gate b j))
    (ne : Ev ((a, i) ≠ (b, j))) :
    ∃ p : ℋ Port, Ev (board.IsWire p ∧ p.gate = a ∧
      (board.dst p).gate = b ∧ i + board.shift p = j) ∧
      (¬ K.Lo 0 (x.dir - (gateZ p).2)) ∧
      ¬ K.Lo 0 (y.dir - (gateZ (board.dst p)).2) := by
  rcases split h with r | ⟨_, _, l, k, r, _, q, hu, hv, f, _⟩
  · exact (no_gate r hx hy ne).elim
  obtain ⟨s, dx⟩ := start r hx hu
  obtain ⟨t, dy⟩ := stop q hv hy
  refine ⟨l.track, ?_, dx, ?_⟩
  · evt [s, t, f, show Ev l.Ok from hu.ok] with s t f o
    refine ⟨o.1, s.1, ?_⟩
    rw [f.track, ← s.2.1, f.epoch]
    exact t
  · evrw [f.mono fun h => h.track]
    exact dy

end AtlasDay

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
