module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailCalyx
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailIncoming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Petal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellCov
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ComFits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Centered shells

Local estimates shared by H6 and K2 near the source.
We *center* a shell (`Ground.center`) at a strip event in aligned
coordinates. Thus the test instruments (`Calyx`) are available.
Anisotropic estimates are equivalent (`Center.conv`) to unit-cost
estimates on the shell in comoving coordinates.

`Center.eik`: eikonal estimate with parameters. In comoving
coordinates use scaled metric bounds; we gain either from the
time derivative or angular weights, or, for the vertical-vertical
term, from vanishing of that coefficient at leading order.

`Center.OnRig`: comparison with rig coordinates in the situation of
a beam echo. Centered and reference charts differ by translation and
bounded spatial dilation; in the latter the map to rig coordinates
is close to identity. Thus we can use label estimates, in particular
for the phase and comoving time derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

noncomputable section

open Set Wedge ER Cyl Gauge Filter Topology
open scoped Accelerate

@[expose] public section
open scoped Dominance EvRW

variable {c : Source.Config} {j : Job c} {G : Gauge} {n : ℕ}

variable (g : Ground j) {p : ℋ (X n)} {M : Mask (Fin n)}

local notation "v₀" => j.root.v
local notation "β" => Job.Venue.bonus c

/-! ## Comoving shell at normalized angular position -/

/-- Includes a bounded buffer *below* the strip, and hence stable
under following a characteristic into the past. -/
structure Center (j : Job c) (G : Gauge) where
  g : Ground j
  τ : ℋ ℝ
  x : ℋ (X 4)
  cold : ¬ G.Dom (1 : ℋ ℝ) (depth j.root.v τ (x 0))
  angle : Ev (rho j.root.v (X.tail (X.tail x)) = 1)
  lower : Ev (j.D.lower - 1 ≤ X.tail x 0)
  upper : Ev (X.tail x 0 ≤ j.D.upper - depth j.root.v τ (x 0) ^ barrierExp j.root.v)

namespace Center
variable (z : Center j G)

abbrev t : ℋ ℝ := z.x 0
abbrev v : ℋ ℝ := X.tail z.x 0
abbrev d : ℋ ℝ := depth v₀ z.τ z.t
abbrev y : ℋ (X 4) := com focus v₀ z.τ z.x

abbrev shell (p : ℋ (X n)) (M : Mask (Fin n)) : Shell n :=
  j.shell G p M z.τ z.x

abbrev dummy : Shell 1 := z.shell 0 (Mask.limit 1)

abbrev lo : ℋ ℝ := j.D.lower - z.d ^ barrierExp v₀
/-- In the strip proper (hence estimates of the moving field apply). -/
def Active := Ev (z.lo ≤ z.v)

include z

lemma pos : Ev (0 < z.d) := Ev.all (depth_pos ..)
lemma cv : Cv z.d 0 := cv_zero_iff.mpr (fun h => z.cold (.of_ordinary (h.trans (.norm .refl))))
lemma small : G.Dom z.d 1 := .of_ordinary z.cv.dom

lemma v_dom : G.Dom z.v 1 := by
  apply Dom.of_const (C := max (1 - j.D.lower) j.D.upper)
  evt [z.lower, z.upper, z.pos] with hl hu hp
  rw [Real.norm_eq_abs, abs_one, mul_one]
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans (by rw [neg_sub]; exact hl),
    hu.trans ((sub_le_self _ (Real.rpow_nonneg hp.le _)).trans (le_max_right ..))⟩

variable [c.Ready]

lemma rates : Source.Good c v₀ := (Petal.host z.g).feed.rates
lemma lit : (z.shell p M).Lit :=
  z.rates.weights.one_dom_rho.mp (.congr_right .refl (z.angle.mono fun a => a.symm))

private lemma position : ∀ i : Fin 3, G.Dom (z.x i.succ) 1 := by
  have ha : G.Dom (X.tail (X.tail z.x)) 1 :=
    z.rates.weights.rho_dom_one.mp (.congr .refl (z.angle.mono fun a => a.symm))
  exact Fin.cases z.v_dom fun i => ha.clm (Axes.coord i)

lemma ok : (z.shell p M).Ok :=
  ⟨z.rates, z.small, .pi z.position, .refl, fun _ => .refl⟩

lemma cradle : (z.shell p M).Cradle := by
  refine ⟨z.ok, rfl, z.cold, ?_⟩
  intro i
  change G.Dom (sVec v₀ z.d i * 1) 1
  simp only [mul_one]
  refine Fin.cases ?_ (Fin.cases ?_ ?_) i
  · exact .refl
  · exact .refl
  · intro k
    simp only [sVec, tVec, X.cons_succ]
    dominance only [z.small, z.pos, (z.rates.weights k).2]

lemma near : Cv (X.tail z.y) focus := Petal.tiny_spatial z.cradle z.dummy.on_y

omit [c.Ready] in
lemma vertical : Ev (j.D.v z.y = z.d * z.v) := by
  evt []
  simp [Drum.v, Drum.rel, y, tail_com, dil_first, z.g.deck.sound.center, v, d, t]

lemma radius : Ev (j.D.ρ z.y = z.d) := by
  evt [z.pos, z.angle] with hp ha
  simp only [Drum.ρ, Drum.θ, Drum.rel, y, tail_com, tail_dil, z.g.deck.sound.center,
    add_sub_cancel_left, z.g.deck.nest.rates]
  rw [z.rates.weights.rho_adil hp.le, ha, mul_one]

lemma bar : Ev (
    j.D.lo (j.D.θ z.y) = z.d * z.lo ∧
    j.D.v z.y ≤ j.D.hi (j.D.θ z.y)) := by
  evt [z.pos, z.radius, z.vertical, z.upper] with hp hr hv hu
  unfold Drum.lo Drum.hi barrier
  unfold Drum.ρ at hr
  rw [hv, hr, z.g.deck.nest.rates]
  exact ⟨rfl, mul_le_mul_of_nonneg_left hu hp.le⟩

lemma punct : Ev (z.y ∈ j.D.punct) := by
  evt [z.pos, z.radius] with hp hr
  intro e
  simp only [Drum.ρ, Drum.θ, Drum.rel, e, sub_self, X.tail_zero, rho_zero] at hr
  exact hp.ne hr

lemma strip (ha : z.Active) : Ev (z.y ∈ j.D.strip) := by
  have hs : Ev (z.d < j.D.tail) := z.cv.ev (gt_mem_nhds z.g.deck.sound.tail_pos)
  evt [ha, z.pos, z.radius, z.vertical, z.bar, hs] with ha hp hr hv hb hs
  exact ⟨hr.trans_le hs.le,
    hb.1.trans_le ((mul_le_mul_of_nonneg_left ha hp.le).trans_eq hv.symm), hb.2⟩

lemma depth_eq (ha : z.Active) : Ev (j.ρ z.y = z.d) := by
  evt [z.strip ha, z.radius] with hs hr
  exact (ite_eq_left hs).trans hr

end Center

section
variable [c.Ready]
include g

/-- Recenter an event at small depth in the punctured strip. -/
lemma Ground.center {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.strip ∩ j.D.punct))
    (h : ¬ G.Dom (1 : ℋ ℝ) (j.ρ x)) :
    ∃ z : Center j G, (∀ [Cur], z.y = x) ∧ z.Active := by
  have rates : Source.Good c v₀ := (Petal.host g).feed.rates
  let τ : ℋ ℝ := x 0 - Real.log (j.ρ x) / j.root.v.κ
  let r : ℋ (X 4) := uncom focus v₀ τ x
  have hr : Ev (j.ρ x = j.D.ρ x) := by
    evt [hx] with hx
    exact ite_eq_left hx.1
  have hp : Ev (0 < j.ρ x) := by
    evt [hx, hr] with hx hr
    rw [hr, g.deck.sound.ρ_pos]
    intro e
    have hv : j.D.v x = 0 := by simpa [e] using hx.1.2
    apply hx.2
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    change ‖j.D.rel x‖ = 0
    simp [Drum.norm_rel, e, hv]
  have hd : Ev (depth v₀ τ (x 0) = j.ρ x) := by
    evt [hp] with hp
    simp [depth, τ, mul_div_cancel₀ _ rates.pos.ne', Real.exp_log hp]
  have hd' : Ev (depth v₀ τ (r 0) = j.ρ x) := by simpa only [r, time_uncom]
  have hs : Ev (j.ρ x ≤ 1) := by dominance only [h]
  have hv : Ev (X.tail r 0 ∈ Icc
      (j.D.lower - depth v₀ τ (r 0) ^ barrierExp v₀)
      (j.D.upper - depth v₀ τ (r 0) ^ barrierExp v₀)) := by
    evt [hx, hd, hd', hp, hr] with hx hd hd' hp hr
    obtain ⟨hl, hu⟩ := hx.1.2
    simp only [Drum.lo, Drum.hi, barrier] at hl hu
    unfold Drum.ρ at hr
    rw [← hr, g.deck.nest.rates] at hl hu
    rw [hd']
    unfold r
    rw [tail_uncom, dil_first, hd, ← g.deck.sound.center]
    exact ⟨(le_inv_mul_iff₀ hp).mpr hl, (inv_mul_le_iff₀ hp).mpr hu⟩
  have ha : Ev (rho v₀ (X.tail (X.tail r)) = 1) := by
    evt [hd, hp, hr] with hd hp hr
    unfold r
    rw [tail_uncom, tail_dil, hd, rates.weights.rho_adil (inv_nonneg.mpr hp.le),
      ← g.deck.sound.center, ← g.deck.nest.rates]
    change (j.ρ x)⁻¹ * j.D.ρ x = 1
    rw [← hr, inv_mul_cancel₀ hp.ne']
  refine ⟨⟨g, τ, r, ?_, ha, ?_, ?_⟩, com_uncom .., ?_⟩
  · evrw [hd']; exact h
  · evt [hv, hp, hd', hs] with hv hp hd' hs
    refine le_trans (sub_le_sub_left ?_ _) hv.1
    rw [hd']
    exact Real.rpow_le_one hp.le hs rates.weights.barrierExp_pos.le
  · evt [hv] with hv; exact hv.2
  · unfold Center.Active
    evt [hv] with hv; exact hv.1

end

/-! ## Changing coordinates in the symbol estimates -/

lemma Center.power (z : Center j G) {m n : ℝ} (hmn : m ≤ n) :
    G.Dom (z.d^n) (z.d^m) := by dominance only [z.pos, z.small, hmn]

namespace Center
variable (z : Center j G) [c.Ready]

abbrev cost : ℋ (X 4) := X.cons 1 (fun i => z.d ^ (-wt v₀ i))

lemma cost_eq (ha : z.Active) : Ev (j.cost z.y = z.cost) := by
  evt [z.strip ha, z.radius] with hs hr
  simp [Job.cost, hs, Drum.cost, hr, z.g.deck.nest.rates, cost]

lemma one_cost (i : Fin 4) : G.Dom (1 : ℋ ℝ) (z.cost i) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · exact .refl
  · simp only [cost, X.cons_succ]
    dominance only [z.pos, z.small, (z.rates.weights.wt_mem k).1]

lemma send : G.Fits ⊤ (com focus v₀ z.τ) z.x 1 z.cost :=
  Wedge.com_fits _ _ _ z.position

lemma recv : G.Fits ⊤ (uncom focus v₀ z.τ) z.y z.cost 1 :=
  (Wedge.uncom_drift focus v₀ z.τ (x := z.y)
    (by simp only [y, uncom_com]; exact z.position)).fits_one

/-- Transfer to unit-cost comoving jets. -/
lemma conv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X n → X 4 → E)} {s : ℋ ℝ} :
    G.Sym ⊤ (Function.uncurry f) (p, z.y) (Sum.elim 1 z.cost) s M.left ↔
      (z.shell p M).At ⊤ f s := by
  constructor
  · intro h
    exact Sym.fiber (x := z.x) (g := (z.shell p M).map ∘ Prod.snd) h
      (z.send.comp (x := (p, z.x)) (f := Prod.snd) .snd_proj)
  · intro h
    have h' := Sym.fiber (M := M) (s := s) (p := p) (c := 1)
      (f := fun r => f r.1 (com focus v₀ z.τ r.2))
      (by simp only [Function.comp_apply, y, uncom_com]; exact h)
      (z.recv.comp (x := (p, z.y)) (f := Prod.snd) .snd_proj)
    simp only [Function.comp_apply, com_uncom] at h'
    exact h'

lemma conv₀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {s : ℋ ℝ} :
    G.Sym ⊤ f z.y z.cost s ↔ G.Sym ⊤ (f ∘ com focus v₀ z.τ) z.x 1 s := by
  constructor
  · exact fun h => Sym.comp (f := com focus v₀ z.τ) h z.send
  intro h
  refine (Sym.comp (g := f ∘ com focus v₀ z.τ) ?_ z.recv).congr ?_
  · simpa only [y, uncom_com]
  · evt []
    filter_upwards with x
    simp [com_uncom]

end Center

/-! ## Lab components of an excess term -/

open Petal

variable {b : ℋ (X n → Chord c)}

lemma Calyx.ride {t : ℋ ℝ} (h : Calyx j G p M b t) :
    Ride G p M (fun q => ((b q).desk j).pose) t := Ride.slots h.slots h.pose

lemma Calyx.pose_germ {x : ℋ (X 4)} (h : Calyx j G p M b (x 0)) :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (p, x),
      CAt 1 ((b z.1).desk j).pose (z.2 0) ∧ (((b z.1).desk j).pose (z.2 0)).Valid) := by
  have hr := h.ride
  evt [hr.sym.uc.ev_one le_top, hr.valid_germ] with hc hv
  have ht : ContinuousAt (fun z : X n × X 4 => (z.1, z.2 0)) (p, x) := by fun_prop
  filter_upwards [ht.eventually hc.ev_nat, hv] with z hc hv
  exact ⟨slice_c hc, hv⟩

namespace Center
open scoped Price

def lab (j : Job c) (b : ℋ (X n → Chord c)) (F : ℋ (X n → TenF)) :
    ℋ (X n → TenF) := fun q x => toAL ((b q).desk j).pose x (F q x)

lemma lab_iff [c.Ready] (z : Center j G) (h : Calyx j G p M b z.t)
    {F : ℋ (X n → TenF)} {s : ℋ ℝ} :
    (z.shell p M).At ⊤ (lab j b F) s ↔ (z.shell p M).At ⊤ F s := by
  have h : Calyx j G p M b (z.y 0) := by simpa only [y, time_com]
  rw [← z.conv, ← z.conv]
  have hc : ∀ i : Fin n ⊕ Fin 4, G.Dom (1 : ℋ ℝ) (Sum.elim 1 z.cost i)
    | .inl _ => .refl
    | .inr i => z.one_cost i
  have hr := h.ride
  constructor
  · intro hh
    refine (carry hh (hr.jac_phi.cost hc)).congr ?_
    evt [h.pose_germ] with hp
    filter_upwards [hp] with w hw
    exact (inverseAL hw.1 hw.2 _).symm
  · exact fun hh => carry hh (hr.bj.cost hc)

/-! ## Budgets -/

private lemma bonus_pos : 0 < β := mul_pos (by norm_num) c.α_pos

local notation "N" => Tail.order c

section
include g
variable [c.Ready]

lemma budgets :
    β ≤ shellGain v₀ ∧ 2 * β ≤ shellGain v₀ ∧ j.m + β ≤ N - 2 ∧ N ≤ j.m + c.α * c.D / 20 := by
  have rates : Source.Good c v₀ := (host g).feed.rates
  have hr := abs_lt.mp g.deck.good.bg.geometry.rates
  unfold CoreModel.s at hr
  unfold Job.Venue.bonus Tail.order Job.m shellGain
  rw [αs_eq]
  price +defeq only [(rates.α_bounds 0).1, c.α_pos, rates.α_small, rates.deep_α, hr,
    rates.m_bounds.1, rates.m_bounds.2]

end

/-! ## Eikonal estimate -/

private lemma model_zz (m : Mat 4) : (covModel m).inv 1 1 = 0 := by
  by_cases h : (covModel m).det = 0
  · unfold Mat.inv
    unfold Mat.det at h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by simp [h])]
    rfl
  have h0 := congrFun (congrFun (Mat.mm_inv h) 0) 0
  have h1 := congrFun (congrFun (Mat.mm_inv h) 0) 1
  have e (j : Fin 4) :
      (covModel m).mm (covModel m).inv 0 j = m 0 1 * (covModel m).inv 1 j := by
    simp [Mat.mm_apply, Fin.sum_univ_succ, covModel]
  rw [e] at h0 h1
  simp only [Mat.one_apply, ↓reduceIte, zero_ne_one, mul_eq_zero] at h0 h1
  exact h1.resolve_left (left_ne_zero_of_mul_eq_one h0)

private lemma gradient {o : X 3} {b : Rates} {r : ℝ} {f : ScalF} {x : X 4}
    (hf : DifferentiableAt ℝ (f ∘ com o b r) x) :
    grad4 f (com o b r x) =
      (jac (com o b r) x).inv.tp.mv (grad4 (f ∘ com o b r) x) := by
  rw [jac_inv_com]
  funext i
  change pd i f _ = _
  conv_lhs => rw [show f = (f ∘ com o b r) ∘ uncom o b r by ext; simp [com_uncom]]
  exact (pd_comp (g := f ∘ com o b r) i (by rw [uncom_com]; exact hf)
    ((uncom_reg o b r (com o b r x)).diff le_top)).trans (by rw [uncom_com]; rfl)

/-- Exact formula feeding the cancellation in the zz coefficient. -/
private lemma eik_sum (b : Rates) (r : ℝ) (f : TenF) (φ : ScalF) (x : X 4)
    (hf : DifferentiableAt ℝ (φ ∘ com focus b r) x) :
    Raw.quad (invTen (f (com focus b r x))) (grad4 φ (com focus b r x)) =
      ∑ i, ∑ k, scaledInv b r (tensor f) x i k / depth b r (x 0) *
        (sVec b (depth b r (x 0)) i * pd i (φ ∘ com focus b r) x) *
        (sVec b (depth b r (x 0)) k * pd k (φ ∘ com focus b r) x) := by
  let y := com focus b r x
  change Mat.bil (unpack (invTen (f y))) (grad4 φ y) (grad4 φ y) = _
  dsimp only [y]
  unfold invTen
  rw [gradient hf, unpack_pack_eq (Mat.Symm.inv (unpack_swap _)), ← Mat.pull_bil, ← Mat.inv_pull]
  unfold Mat.bil
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [scaledInv, pullMetric, tensor, grad4]
  have hd := depth_pos b r (x 0)
  have hs (i : Fin 4) : 0 < sVec b (depth b r (x 0)) i := by
    refine Fin.cases zero_lt_one (Fin.cases zero_lt_one ?_) i
    intro
    exact Real.rpow_pos_of_pos hd _
  have hi := hs i
  have hk := hs k
  field_simp

private lemma geometric (a : Chord c) (f : TenF) (x : X 4)
    (hp : CAt 1 (a.play j).pose (x 0)) (hv : ((a.play j).pose (x 0)).Valid) :
    (a.desk j).geom ((a.play j).G +
      fun y => toAL (a.play j).pose y ((f - a.metric) y)) x = tensor f x := by
  change Mat.pull (unpack (((a.play j).G + _) (Source.unchart (a.play j).pose
    (Source.chart (a.play j).pose x)))) _ = _
  rw [Source.unchart_chart hv, Pi.add_apply, playG hv, ← map_add, Pi.sub_apply,
    add_sub_cancel, ← unpack_pullSym]
  exact congrArg unpack (inverseAL hp hv _)

variable (z : Center j G)

local notation "T" => z.shell p M

variable [c.Ready]

private lemma metric (h : Calyx j G p M b z.t) {f : ℋ (X n → TenF)}
    (hf : (T).At ⊤ (fun q => f q - (b q).metric) (z.d ^ j.m)) :
    (T).FieldSym (fun q => scaledInv v₀ z.τ (tensor (f q))) 1 ∧
    (T).FieldSym (fun q x => scaledInv v₀ z.τ (tensor (f q)) x 1 1) (z.d ^ β) := by
  let H : ℋ (X n → TenF) := lab j b (fun q => f q - (b q).metric)
  let base : ℋ (X n → TenF) := fun q => ((b q).play j).G
  let m : ℋ (X n → TenF) := base + H
  let geom : ℋ (X n → GField) := fun q => ((b q).desk j).geom (m q)
  have hu : (T).At ⊤ H (z.d ^ j.m) := (z.lab_iff h).mpr hf
  have hc : (T).Cradle := z.cradle
  have hs := hc.shifts (k := ⊤) (u := H) (s := z.d^j.m) (by simpa using hu)
  have hd : G.Dom (z.d^j.m * (1 / z.d)^2) (z.d^2) := by
    dominance only [z.small, z.pos, show 10 ≤ j.m from (slack_m hc).1]
  have hm : (T).Shifts ⊤ (m - base) ((T).d^2) := by
    simp only [m, add_sub_cancel_left]
    exact ⟨hs.uc, fun w hw => Sym.mono (hs.bound w hw) hd⟩
  have i := ((h.cribs z.g hc).eWave hc hm).metric
  have hy : Calyx j G p M b (z.y 0) := by simpa only [y, time_com]
  have e : Ev ((fun w => scaledInv v₀ z.τ (tensor (f w.1)) w.2) =ᶠ[𝓝 (p, z.x)]
      (fun w => scaledInv v₀ z.τ (geom w.1) w.2)) := by
    evt [hy.pose_germ, (T).map_lim] with hp ht
    filter_upwards [ht.eventually hp] with w hw
    have e : geom w.1 (com focus v₀ z.τ w.2) = tensor (f w.1) (com focus v₀ z.τ w.2) :=
      geometric _ _ _ hw.1 hw.2
    simp [scaledInv, pullMetric, e]
  refine ⟨((i.pass z.ok).inv z.ok).congr e, ?_⟩
  refine (((((i.inv_error z.ok).apply 1).apply 1).mono
    (z.power (budgets z.g).1)).congr ?_)
  evt [e] with e
  filter_upwards [e] with x hx
  simp only [Function.uncurry, hx, leadingCov, Pi.sub_apply, model_zz, sub_zero]
  rfl

/-- Phase bounds in comoving coordinates. -/
structure Phase (p : ℋ (X n)) (M : Mask (Fin n)) (φ : ℋ (X n → ScalF)) : Prop where
  all : (z.shell p M).FieldSym (fun q => φ q ∘ com focus v₀ z.τ) 1
  time : (z.shell p M).FieldSym (fun q => pd 0 (φ q ∘ com focus v₀ z.τ)) (z.d ^ β)

omit [c.Ready] in
private lemma lift_flat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {s : ℋ ℝ} (h : G.Sym ⊤ f z.x 1 s) :
    (T).FieldSym (fun _ => f) s := Sym.comp (f := Prod.snd) h .snd_proj

omit [c.Ready] in
private lemma depth_flat (a : ℝ) :
    (T).FieldSym (fun _ x => depth v₀ z.τ (x 0) ^ a) (z.d^a) :=
  z.lift_flat ((sym_depth_first _ _ _ _ a).cost (Fin.cases .refl fun i => by
    simp only [X.cons_succ]
    exact .zero))

lemma eik (h : Calyx j G p M b z.t) {f : ℋ (X n → TenF)} {φ : ℋ (X n → ScalF)}
    (hf : (T).At ⊤ (fun q => f q - (b q).metric) (z.d ^ j.m))
    (hp : z.Phase p M φ) :
    (T).At ⊤ (fun q x => Raw.quad (invTen (f q x)) (grad4 (φ q) x)) (z.d^(β-1)) := by
  let u : ℋ (Fin 4 → X n → ScalF) := fun i q x =>
    sVec v₀ (depth v₀ z.τ (x 0)) i * pd i (φ q ∘ com focus v₀ z.τ) x
  have ha (i : Fin 4) : (T).FieldSym (fun q => pd i (φ q ∘ com focus v₀ z.τ)) 1 := by
    simpa only [Pi.one_apply, mul_one] using!
      Sym.pd_fiber (c := 1) (d := 1) hp.all i (show (⊤ : ℕ∞) + 1 ≤ ⊤ from le_top)
  have hb := (budgets z.g).1
  unfold shellGain at hb
  have high (i : Fin 4) (hi : i ≠ 1) : (T).FieldSym (u i) (z.d ^ β) := by
    induction i using Fin.cases with
    | zero => simpa [u, sVec] using hp.time
    | succ i =>
      induction i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ i =>
        refine ((z.depth_flat (p := p) (M := M) (1/2 - αs v₀ i)).mul (ha i.succ.succ)).mono ?_
        simp only [mul_one]
        exact z.power (by linarith only [hb, (z.rates.weights i).2, (z.rates.weights 0).2])
  have low (i : Fin 4) : (T).FieldSym (u i) 1 := by
    by_cases hi : i = 1
    · subst i
      simpa [u, show ∀ d, sVec v₀ d 1 = 1 from fun _ => rfl] using ha 1
    · exact (high i hi).mono (by simpa using! z.power bonus_pos.le)
  obtain ⟨hm, hz⟩ := z.metric h hf
  have hd : (T).FieldSym (fun _ x => depth v₀ z.τ (x 0)) z.d := by
    simpa using z.depth_flat (p := p) (M := M) 1
  let term : ℋ (Fin 4 → Fin 4 → X n → ScalF) := fun i k q x =>
    scaledInv v₀ z.τ (tensor (f q)) x i k / depth v₀ z.τ (x 0) * u i q x * u k q x
  have hd0 : G.Dom z.d ‖z.d‖ := .self_norm
  have hn : Ev (z.d ≠ 0) := z.pos.mono (·.ne')
  have ht (i k : Fin 4) : (T).FieldSym (term i k) (z.d^(β-1)) := by
    have hi := ((hm.apply i).apply k).div hd hd0 hn
    by_cases a : i = 1
    · by_cases b : k = 1
      · subst i k
        exact (((hz.div hd hd0 hn).mul (low 1)).mul (low 1)).mono (by dominance only [z.pos])
      · exact ((hi.mul (low i)).mul (high k b)).mono (by dominance only [z.pos])
    · exact ((hi.mul (high i a)).mul (low k)).mono (by dominance only [z.pos])
  have ht' : (T).FieldSym (fun q x => ∑ i, ∑ k, term i k q x) (z.d^(β-1)) :=
    Sym.sum _ fun i _ => Sym.sum _ fun k _ => ht i k
  refine ht'.congr ?_
  evt [hp.all.uc.ev_one le_top] with hs
  filter_upwards [hs.ev_nat] with x hx
  exact eik_sum _ _ (f x.1) (φ x.1) _ (slice_c hx).diff1

abbrev Flat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (X 4 → E)) (s : ℋ ℝ) := G.Sym ⊤ f z.x 1 s

structure Phase₀ (f : ℋ ScalF) : Prop where
  all : z.Flat (f ∘ com focus v₀ z.τ) 1
  time : z.Flat (pd 0 (f ∘ com focus v₀ z.τ)) (z.d ^ β)

/-- Slice version. -/
lemma eik₀ (h : Calyx j G p M b z.t) {f : ℋ Image}
    (hf : G.Sym ⊤ (f.slow - (b p).metric) z.y z.cost (z.d ^ j.m))
    (hp : z.Phase₀ f.Φ) :
    G.Sym ⊤ f.eik z.y z.cost (z.d ^ (β-1)) := by
  let B : ℋ (X n → TenF) := fun q => f.slow - (b p).metric + (b q).metric
  have he : (T).FieldSym (fun q => (fun x => Raw.quad (invTen (B q x)) (grad4 f.Φ x))
      ∘ com focus v₀ z.τ) (z.d^(β-1)) := z.eik h (φ := fun _ => f.Φ)
    (by
      simp only [B, add_sub_cancel_right]
      exact z.lift_flat (z.conv₀.mp hf))
    ⟨z.lift_flat hp.all, z.lift_flat hp.time⟩
  have h₁ := he.at_param
  simp only [shell, Job.shell, B, sub_add_cancel] at h₁
  exact z.conv₀.mpr h₁

/-! ## Centered chart versus rig coordinates

We work on the beam tube, automatically away from vertices for
a centered event; get sharp depth comparison, and for components
in rig coordinates a good comoving time derivative bound. -/

omit [c.Ready] in
lemma phase_of_map (m : ℋ (X 4 → X 4)) (a : ℋ ScalF) (f : ℋ ScalF)
    (he : Ev (f ∘ com focus v₀ z.τ =ᶠ[𝓝 z.x] a ∘ m))
    (hm : G.Drift ⊤ m z.x 1 1)
    (hp : z.Flat (fun x => pd 0 m x - StableAttractors.axis (X 4) 0) (z.d ^ β))
    (ha : G.Sym ⊤ a (m z.x) 1 1)
    (ht : G.Sym ⊤ (pd 0 a) (m z.x) 1 (z.d ^ β)) :
    z.Phase₀ f := by
  have hi (i : Fin 4) : G.Sym ⊤ (pd i a) (m z.x) 1 1 := by
    simpa using ha.pd i (show (⊤ : ℕ∞) + 1 ≤ ⊤ from le_top)
  have hs : z.Flat (fun x => ∑ i, (pd 0 m x - StableAttractors.axis (X 4) 0) i * pd i a (m x)) (z.d ^ β) := by
    refine Sym.sum _ (fun i _ => ?_)
    simpa using (hp.apply i).mul ((hi i).comp hm.fits_one)
  refine ⟨(ha.comp hm.fits_one).congr he, ((ht.comp hm.fits_one).add hs).congr ?_⟩
  evt [he, hm.uc.ev_one le_top, ha.uc.ev_one le_top] with he hm ha
  filter_upwards [he.eventuallyEq_nhds, hm.ev_nat, hm.continuousAt.eventually ha.ev_nat]
    with x he hm ha
  rw [pd_congr _ he]
  refine (pd_comp 0 ha.diff1 hm.diff1).trans ?_
  simp [sub_mul, Finset.sum_sub_distrib]

open Veil

section Echo
variable (k : ℋ ℤ)

/-- Our shell → shell with pivot zero for the reference event. -/
def aff : ℋ (Pt → Pt) :=
  uncom focus v₀ 0 ∘ j.echo (-k) ∘ com focus v₀ z.τ

abbrev ref : ℋ Pt := j.echo (-k) z.y
abbrev dref : ℋ ℝ := depth v₀ 0 (z.ref k 0)

omit [c.Ready] in
lemma aff_eq [Cur] (x : Pt) :
    z.aff k x = X.cons (x 0 + ((-k : ℤ) : ℝ) * j.root.L)
      (dil v₀ (z.d / z.dref k) (X.tail x)) := by
  have e : (depth v₀ 0 (x 0 + ((-k : ℤ) : ℝ) * j.root.L))⁻¹ * depth v₀ z.τ (x 0) =
      z.d / z.dref k := by
    unfold d dref ref y
    rw [Job.echo_time, time_com]
    simp only [depth, t, ← Real.exp_sub, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  simp only [aff, Function.comp_apply, uncom, Job.echo_time, time_com, Job.echo_tail,
    tail_com, add_sub_cancel_left]
  rw [dil_dil, e]
  · exact inv_nonneg.mpr (depth_pos ..).le
  · exact (depth_pos ..).le

lemma drift_aff (hd : G.Dom z.d (z.dref k)) : G.Drift ⊤ (z.aff k) z.x 1 1 := by
  have hx : G.Drift ⊤ id z.x 1 1 := .id
  refine Drift.pi (Fin.cases ?_ ?_)
  · simp only [aff_eq, X.cons_zero]
    exact (hx.apply 0).add (.const _)
  · intro i
    have hi := (hx.apply i.succ).sym (z.position i)
    have h0 : Ev (0 < z.dref k) := Ev.all (depth_pos ..)
    have hw : G.Dom ((z.d / z.dref k) ^ wt v₀ i) 1 := by
      dominance only [hd, h0, z.pos, (z.rates.weights.wt_mem i).1]
    simp only [aff_eq, X.cons_succ]
    simpa using! ((Sym.const hw).mul hi).drift

omit [c.Ready] in
lemma aff_pd [Cur] {x : Pt} (h : DifferentiableAt ℝ (z.aff k) x) :
    pd 0 (z.aff k) x = StableAttractors.axis Pt 0 := by
  let v := StableAttractors.axis Pt 0
  have e (t : ℝ) : z.aff k (x + t • v) = z.aff k x + t • v := by
    have he : v = X.cons 1 0 := by
      funext i
      induction i using Fin.cases <;> simp [v]
    simp [aff_eq, he, ← X.cons_add, ← X.cons_smul, add_right_comm]
  refine HasDerivAt.unique (h.hasFDerivAt.hasLineDerivAt v) ?_
  simp only [e]
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (z.aff k x)

end Echo

lemma via_echo (k : ℋ ℤ) (hd : G.Dom z.d (z.dref k))
    (M : ℋ (Pt → Pt))
    (hm : G.Sym ⊤ (M - id) (z.aff k z.x) 1 (z.d ^ β)) :
    G.Drift ⊤ (M ∘ z.aff k) z.x 1 1 ∧
    z.Flat (fun x => pd 0 (M ∘ z.aff k) x - StableAttractors.axis Pt 0) (z.d ^ β) := by
  have h := z.drift_aff k hd
  have hs : z.Flat ((M ∘ z.aff k) - z.aff k) (z.d ^ β) := hm.comp h.fits_one
  have hd' : G.Drift ⊤ (M ∘ z.aff k) z.x 1 1 := by
    simpa using! ((hs.mono (by simpa using! z.power bonus_pos.le)).drift.add h)
  have hs' : z.Flat (pd 0 ((M ∘ z.aff k) - z.aff k)) (z.d ^ β) := by
    simpa using hs.pd 0 (show (⊤ : ℕ∞) + 1 ≤ ⊤ from le_top)
  refine ⟨hd', hs'.congr ?_⟩
  evt [hd'.uc.ev_one le_top, h.uc.ev_one le_top] with ha hb
  filter_upwards [ha.ev_nat, hb.ev_nat] with x ha hb
  rw [← z.aff_pd k hb.diff1]
  exact (pd_sub _ ha.diff1 hb.diff1).symm

/-- On a (cold, hence early) echo. -/
structure OnRig (v : j.Venue) (i : j.Id) (k : ℋ ℤ) : Prop where
  hv : v.Sound
  active : z.Active
  tube : Ev (z.ref k ∈ (j.beam i).tube j.G (4*j.w))

abbrev shift (v : j.Venue) (i : j.Id) (k : ℋ ℤ) : ℋ (Pt → Pt) :=
  v.map i ∘ j.echo (-k) ∘ com focus v₀ z.τ

variable {v : j.Venue}

namespace OnRig
variable {z} {i : j.Id} {k : ℋ ℤ} (h : z.OnRig v i k)
include h

local notation "r" => z.ref k
local notation "shifted" => z.shift v i k

omit [c.Ready] in
lemma width : 4*j.w ≤ 32*j.w := by linarith [h.hv.pos]

omit [c.Ready] in
lemma wide : Ev (r ∈ (j.beam i).tube j.G (32*j.w)) :=
  h.tube.mono fun hz => Beam.tube_mono h.width hz

lemma ref_depth : Ev (j.ρ r = z.d) := by
  evt [z.depth_eq h.active] with he; exact (j.echo_ρ ..).trans he

lemma compare : ordinary.Dom z.d (z.dref k) ∧ ordinary.Dom (z.dref k) z.d := by
  have hc := h.hv.ρ_compare z.g.deck h.wide
  rw [z.g.deck.nest.rates] at hc
  evrw [← h.ref_depth]
  exact hc

lemma early : Follows (r 0) atBot :=
  (h.hv.early_iff' z.g.deck h.wide).mpr (z.cv.congr_ev (h.ref_depth.mono fun e => e.symm))

lemma punct : Ev (r ∈ (j.beam i).punct j.G (4*j.w)) := by
  evt [h.tube, h.early.ev (eventually_lt_atBot ((j.beam i).o 0 - 4*j.w))] with ht he
  refine ((h.hv.beam_of h.width i).punct_or ht).resolve_right fun hn => ?_
  have hh : |r 0 - (j.beam i).o 0| ≤ 4*j.w := hn.1
  price only [he, (abs_le.mp hh).1]

lemma pay (a : ℝ) (ha : β ≤ a) : G.Dom (z.dref k ^ a) (z.d ^ β) := by
  have dp : Ev (0 < z.dref k) := Ev.all (depth_pos ..)
  dominance only [h.compare, dp, z.pos, z.small, ha]

lemma shift_rig {I : Set ℝ} (ht : Ev (z.t ∈ I)) :
    Ev (shifted z.x ∈ v.rig I i k (4*j.w)) := by
  change Ev (v.map i r ∈ _)
  evt [ht, h.punct, h.early.ev (eventually_le_atBot (v.cut i))] with ht pu he
  refine ⟨(v.map_time i r).trans_le he, h.hv.map_patch h.width pu, ?_⟩
  simpa [v.map_time, Job.now, ref, Job.echo_time, y, t, time_com] using ht

lemma fly_shift : Ev ((j.echo k ∘ v.fly i ∘ shifted) =ᶠ[𝓝 z.x] com focus v₀ z.τ) := by
  evt [h.punct] with pu
  have eb : Tendsto (j.echo (-k) ∘ com focus v₀ z.τ) (𝓝 z.x) (𝓝 r) :=
    ((com_reg focus v₀ z.τ z.x).continuousAt.add_const _)
  filter_upwards [eb.eventually (h.hv.fly_map (Beam.punct_mono h.width pu))] with x hx
  simpa only [shift, Function.comp_apply, j.echo_echo_neg] using congrArg (j.echo k) hx

private lemma shifted_bounds :
    G.Drift ⊤ shifted z.x 1 1 ∧
    z.Flat (fun x => pd 0 shifted x - StableAttractors.axis Pt 0) (z.d ^ β) := by
  let m : ℋ (Pt → Pt) := v.map i ∘ com focus v₀ 0
  have e [Cur] : shifted = m ∘ z.aff k := by
    ext
    simp [m, aff, shift, com_uncom]
  simp only [e]
  refine z.via_echo k h.compare.1.of_ordinary m ?_
  have away := h.hv.cusp_away z.g.deck (p := r) (by
    simpa [Drum.rel, ref, j.echo_tail, z.g.deck.sound.center] using z.near.sub_const focus)
  have hm := h.hv.recv_error z.g.deck le_rfl h.wide away
  unfold Sail.gain at hm
  rw [z.g.deck.nest.rates, z.g.deck.sound.center] at hm
  have hb := (budgets z.g).2.1
  unfold shellGain at hb
  exact hm.of_ordinary.mono (h.pay _ (by linarith only [hb]))

lemma shift_drift : G.Drift ⊤ shifted z.x 1 1 := h.shifted_bounds.1

lemma shift_time : z.Flat (fun x => pd 0 shifted x - StableAttractors.axis Pt 0) (z.d ^ β) :=
  h.shifted_bounds.2

lemma phase {I : Set ℝ} (ht : Ev (z.t ∈ I)) {f : ℋ ScalF} (hp : v.IncPhase G I f) :
    z.Phase₀ f := by
  have hr := h.shift_rig ht
  refine z.phase_of_map _ (f ∘ j.echo k ∘ v.fly i) _ ?_ h.shift_drift h.shift_time ?_ ?_
  · evt [h.fly_shift] with he
    exact he.symm.fun_comp f
  · simpa [Job.Venue.depthSize] using! (hp i k).all _ hr
  · have h₁ := (hp i k).time _ hr
    unfold Job.Venue.depthSize at h₁
    simp only [shift, Function.comp_apply, v.map_time, z.g.deck.nest.rates] at h₁
    exact h₁.mono (h.pay _ le_rfl)

end OnRig
end Center

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
