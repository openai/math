module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Lanes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathFlightAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathWayWeather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Uniform.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseReverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathGout
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Station: fixed-layout convergence; safety and coordinates

First we use the Flight geometry, including for tolls and safety.
Then we construct the grid, for precise work in vertex tiles.

## Travel near a fixed station

Here the order is fixed; the metrics converge smoothly.

* `Current`: background convergence facts. Based on Flight geometry.
* Tickets for long travel. In particular a universal exponential rate,
  at any order, for the sending coefficient.
* `Station`: warranty-proof context. `Bay`: one standard packet; we
  usually get properties at a standard packet, then for all packets by echo.
* Safety. Includes sweeping backwards from a box collar, missing other
  boxes by timelike ordering, and passing clear of the core of our own box
  by a zoom-limit argument on secant vectors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
open Ultra.Extensions
open scoped Ultra.Grow

open _root_.Set _root_.Filter Stab.Port Stab.Laser.Ray Ultra Shooting.Toll Bichar
open Cyl (Fabric)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

abbrev envelope : Set (V 4) := {x | rad (sp x) < 0.14}

lemma envelope_open : IsOpen envelope :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

lemma zone_subset : Flight.zoneSet ⊆ envelope :=
  fun _ hx => lt_of_le_of_lt hx
    (by norm_num [Flight.radius] : Flight.radius < 0.14)

/-- Basic consequences of a course. -/
structure Medium (p : ℕ) (g : Fabric) : Prop where
  course : Course 0 p g
  laws : Flight.Laws g p
  sliced (b) {x} : rad (sp x) ≤ 0.14 → Sliced (gout b g x)
  cd (b) : ContDiff ℝ 2 (gout b g)
  smooth : Cyl.IsCd ∞ g → ∀ b, ContDiff ℝ ∞ (gout b g)
  period (b) (z : ℤ) : Function.Periodic (gout b g) (tx (Cyl.shift (z * p)) 0)

/-- Strong convergence current. -/
structure Current (k p m : ℕ) (g : Fabric) (f : Hy Fabric) : Prop where
  high : 5 ≤ m
  steady : Flight.Steady k p m f g
  limit : Medium p g
  media : Ev (Medium p f)
  converges (b) (x) : TendsCAt m uf (fun _ => gout b f) (gout b g) x

variable {k p m : ℕ} {g : Fabric} {f : Hy Fabric}

section
variable [Course.API] [Flight.ReverseAPI] [Flight.API]

lemma medium (h : Course k p g) : Medium p g where
  course := h.mono (Nat.zero_le _) h.pos dvd_rfl
  laws := h.laws
  sliced b := Flight.ReverseAPI.sliced (h.base b)
  cd b := (Flight.gout_cd (by decide) h.cd b).of_le (by decide)
  smooth := Flight.gout_cd le_rfl
  period := Flight.gout_period h.echo

lemma current_of_drift (hm : 5 ≤ m) (h : Course k p g) (hg : Cyl.IsCd m g)
    (d : Flight.Drift m p f g) : Current k p m g f :=
  let s := d.steady hm h hg
  ⟨hm, s, medium h, s.course.mono medium, d.goutC' hg⟩

end

lemma Medium.regular (c : Medium p g) (b) {x} (hx : x ∈ envelope) :
    Regular (gout b g) x :=
  ⟨(c.cd b).contDiffAt, (envelope_open.eventually_mem hx).mono fun _ h =>
    c.sliced b (le_of_lt h)⟩

namespace Current

variable (c : Current k p m g f)
include c

lemma plus (b) :
    Plus uf (fun _ => gout b f) (fun _ => Corr.unit) (gout b g) envelope := by
  have hm : 2 ≤ (m : ℕ∞ω) := by exact_mod_cast le_trans (by decide) c.high
  exact plus_of_tends {
    op := envelope_open
    regular := fun _ => c.limit.regular b
    eventually_regular := fun _ h =>
      (c.media.prod_mk (envelope_open.eventually_mem h)).mono fun _ h => h.1.regular b h.2
    metric := fun x _ => (c.converges b x).of_le bot_le
  } (fun x _ => (c.converges b x).of_le hm)

lemma secant [LensAPI] (b) {u : Sky} (he : u.1 ∈ envelope) (hn : u.2 ≠ 0)
    {v : Hy Sky} {t : Hy ℝ} (hv : Near (𝓝 u) v) (ht : Near (𝓝 u.t) t) :
    TendsCAt 1 uf (fun _ w => secVel (gout b f) v.t (sp v.1, w) t)
      (Bichar.vel (gout b g u.1)) u.2 := by
  have hm : tx u.t u.phase.1 ∈ envelope := (tx_sp u.1).symm ▸ he
  have h := (c.plus b).toWeak.secant
    (through_refl ⟨c.limit.regular b hm, hn⟩ hm)
    (hv.fst.apply 0) ht (hv.fst.map continuous_sp.continuousAt)
  simpa [secVel, Sky.t, Sky.phase] using h

lemma stock (b : Bool) {j : ℕ} (hj : j < m) {C : Hy ℝ} (hc : Huge 0 C) :
    Ev (∀ x, rad (sp x) ≤ 0.14 → Stock j C (gout b f) x) := by
  have hp : 0 < Cyl.shift p := Cyl.shift_pos (by exact_mod_cast c.limit.course.pos)
  refine stock_periodic hc hp ?_
    (fun x _ => (c.converges b x).of_le (by exact_mod_cast hj))
    (c.media.mono fun h _ hx => (h.sliced b hx).isSymm)
    (fun _ hx => c.limit.sliced b hx)
  exact c.media.mono fun h z => funext fun x => by
    simpa [Cyl.shift_mul, zsmul_eq_mul, shift] using h.period b z x

/-! ### Tolls for long trips -/

lemma fee_finite {b : Bool} {e : Phase} {s t : ℝ}
    {e' : Hy Phase} {s' t' D : Hy ℝ}
    (h : Through (gout b g) Flight.zoneSet s e t)
    (hs : Near (𝓝 s) s') (he : Near (𝓝 e) e') (ht : Near (𝓝 t) t')
    (hd : Huge 0 D) :
    Ev (Fee D (gout b f) s' e' t') := by
  have hn := hs.prodMk (he.prodMk ht)
  have j : TendsCAt 1 uf (fun _ => inputs (ray (gout b f))) (inputs (ray (gout b g))) (s, e, t) :=
    (c.plus b).full _ (h.mono zone_subset)
  have jac := ((tends_phaseD (k := 0) j).near hn).norm
  have freq := (j.near hn).snd.norm
  filter_upwards [near_huge hd jac, near_huge hd freq, near_huge hd
    (freq.inv (norm_ne_zero_iff.mpr h.lives.finish.2))] with _ hj hu hl using ⟨hu, hl, hj⟩

end Current

lemma near_finite {x : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) x) : x ≲ 1 := by
  obtain ⟨r, _, h⟩ := h.bounded
  ugrow [h]

lemma near_future {s t : Hy ℝ} {s₀ : ℝ} (hs : Near (𝓝 s₀) s) (ht : Ev (s ≤ t)) :
    (∃ t₀, Near (𝓝 t₀) t ∧ s₀ ≤ t₀) ∨ Near atTop t := by
  by_cases h : ∃ r : ℝ, Ev (t ≤ r)
  · obtain ⟨r, hr⟩ := h
    have low : Ev (s₀ - 1 ≤ t) :=
      ((hs.ev (le_mem_nhds (sub_one_lt _))).and ht).mono fun h => h.1.trans h.2
    obtain ⟨t₀, -, h⟩ := isCompact_Icc.exists_near (low.and hr)
    exact .inl ⟨t₀, h, hs.le h ht⟩
  right
  refine near_atTop.mpr fun r => ?_
  have he : Ev (¬t ≤ r) := ev_not.mpr fun hr => h ⟨_, hr⟩
  exact he.mono fun h => le_of_not_ge h

lemma cap_pos (k) : 0 < Flight.cap k := by unfold Flight.cap; positivity

lemma cap_le_one (k) : Flight.cap k ≤ 1 :=
  div_le_one_of_le₀ (by simp) (by positivity)

private lemma scale_le {r : ℝ} (hr : 0 < r) (v : Phase) :
    ‖rescale r v‖ ≤ max 1 r * ‖v‖ := by
  rw [Prod.norm_def, rescale_fst, rescale_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  refine max_le ?_ (mul_le_mul (le_max_right ..) (norm_snd_le _) (norm_nonneg _) (by positivity))
  exact (norm_fst_le _).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))

private lemma scale_fee {s t : ℝ} {e : Phase} {b : Bool} {ξ r D : ℝ} (hr : 0 < r)
    (h : Flight.Cost ξ g b s e t)
    (d₁ : r * Real.exp (ξ * (t - s)) ≤ D)
    (d₂ : r⁻¹ * (Real.exp (ξ * (t - s)) * Real.sqrt 3) ≤ D)
    (d₃ : max 1 r * (Real.exp (ξ * (t - s)) * max 1 r⁻¹) ≤ D) :
    Fee D (gout b g) s (rescale r e) t where
  freq := by
    rw [ray_rescale hr, rescale_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact le_trans (mul_le_mul_of_nonneg_left ((norm_le_rad _).trans h.hi) hr.le) d₁
  inverse := by
    rw [ray_rescale hr, rescale_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv]
    refine le_trans (mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀
      (norm_pos_iff.mpr h.through.lives.finish.2)).mpr ?_) (inv_pos.mpr hr).le) d₂
    have hl := h.lo.trans (rad_le _)
    norm_num [neg_mul, Real.exp_neg] at hl
    rwa [mul_assoc, mul_comm, ← inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  jac := by
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_) d₃
    intro v
    have a := h.through.lives.phaseD_rescale hr (rescale r⁻¹ v)
    rw [← rescale_mul, mul_inv_cancel₀ hr.ne', rescale_one] at a
    rw [a, mul_assoc, mul_assoc]
    exact (scale_le hr _).trans <| mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm ..).trans
        (mul_le_mul h.jac (scale_le (inv_pos.mpr hr) _) (norm_nonneg _) (Real.exp_pos _).le))
      (by positivity)

namespace Current

variable (c : Current k p m g f)
include c

lemma fee_long {b : Bool} {e : Phase} {e' : Hy Phase} {s t D : Hy ℝ}
    (he : Near (𝓝 e) e') (hn : e.2 ≠ 0)
    (hh : Ev (rad e'.1 ≤ Flight.radius))
    (ht : Near atTop (t - s)) (hd : Ev (0 < D))
    (hp : Real.exp (3 * Flight.cap k * (t - s)) ≺ D) :
    Ev (Fee D (gout b f) s e' t) := by
  have he' : Ev (e'.2 ≠ 0) := he.snd.ev (eventually_ne_nhds hn)
  have h := c.steady.cost b (e := normed e') ht
    (hh.and (he'.mono rad_normed))
  let r : Hy ℝ := rad e'.2
  have hr : Near (𝓝 (rad e.2)) r := he.snd.map continuous_rad.continuousAt
  have hi := hr.inv (rad_pos_iff.mpr hn).ne'
  let E : Hy ℝ := Real.exp (3 * Flight.cap k * (t - s))
  have d₁ : Ev (r * E ≤ D) := by ugrow [near_finite hr, hd, hp]
  have d₂ : Ev (r⁻¹ * (E * Real.sqrt 3) ≤ D) := by ugrow [near_finite hi, hd, hp]
  have d₃ : Ev (max 1 r * (E * max 1 r⁻¹) ≤ D) := by
    ugrow [near_finite ((Near.const 1).max hr), near_finite ((Near.const 1).max hi), hd, hp]
  filter_upwards [he', h, d₁, d₂, d₃] with _ he' h d₁ d₂ d₃
  simpa only [rescale_normed] using scale_fee (rad_pos_iff.mpr he') h d₁ d₂ d₃

lemma ticket {b : Bool} {j : ℕ} (hj : j < m)
    {l : Hy Label} {l₀ : Label} {r : Hy (Label → ℝ × Phase)} {r₀ : Label → ℝ × Phase}
    (hr : NearJet j r r₀ l l₀)
    (lim : ∀ u ≥ (r₀ l₀).1,
      Through (gout b g) Flight.zoneSet (r₀ l₀).1 (r₀ l₀).2 u)
    {t D : Hy ℝ} {a : ℝ}
    (run : Ev (Through (gout b f) Flight.zoneSet (r l).1 (r l).2 t))
    (ht : Ev ((r l).1 ≤ t)) (age : Ev (|t - a| ≤ D))
    (hd : Huge 0 D)
    (hp : Real.exp (3 * Flight.cap k * (t - (r l).1)) ≺ D) :
    Ev (Ticket j D (gout b f) a r l t) := by
  have fees : Ev (∀ u, u ∈ uIcc (r l).1 t → Fee D (gout b f) (r l).1 (r l).2 u) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    have h : Ev ((r l).1 ≤ u ∧ u ≤ t) :=
      (ht.and hu).mono fun h => by simpa [uIcc_of_le h.1] using h.2
    have hs := hr.near.fst
    have he := hr.near.snd
    rcases near_future hs h.left with ⟨u₀, hu₀, h₀⟩ | hu₀
    · exact c.fee_finite (lim _ h₀) hs he hu₀ hd
    refine c.fee_long he (lim _ le_rfl).lives.start.2 ?_ ?_ hd.pos ?_
    · exact run.mono fun h => by
        simpa [Flight.zoneSet] using h.start
    · simp only [sub_eq_add_neg]
      exact hu₀.tendsto.atTop_add hs.tendsto.neg
    · have hcost : Ev (Real.exp (3 * Flight.cap k * (u - (r l).1)) ≤
            Real.exp (3 * Flight.cap k * (t - (r l).1))) :=
        h.mono fun h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (sub_le_sub_right h.2 _) (mul_nonneg (by norm_num) (cap_pos _).le))
      have hnon : Ev (0 ≤ Real.exp (3 * Flight.cap k * (u - (r l).1))) :=
        .of_forall (Real.exp_pos _).le
      ugrow [hcost, hp, hnon]
  have bf := bill_near hd (hr.post (g := dropTime a)
    ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd))
  filter_upwards [run, age, fees, bf, c.stock b hj hd] with _ r a h b s
  exact ⟨b, a, r.lives, h, fun u hu => (s _ (zone_subset (r.mem u hu)).le).2.2⟩

end Current

/-! ### Very long sending -/

lemma top_huge {x : Hy ℝ} (hx : Near atTop x) : Huge 0 x := by
  intro y hy
  obtain ⟨y₀, h⟩ := std_zero_iff.mp hy
  exact (h.and (hx.ev (eventually_gt_atTop y₀))).mono fun h => h.1.symm ▸ h.2

lemma huge_exp_gap {x y : Hy ℝ} (h : Huge 0 (y - x)) :
    Real.exp x ≺ Real.exp y := by
  have b := h.exp.one_strict.strict
  simp only [Real.exp_sub] at b
  have p : Ev (0 < Real.exp x) := .of_forall (Real.exp_pos _)
  ugrow [b, p]

lemma pay_long {s : ℝ} {s' t : Hy ℝ} (k : ℕ) (hs : Near (𝓝 s) s') (ht : Near atTop t) :
    Huge 0 (Real.exp (10 * t)) ∧ Ev (s' ≤ t) ∧ Ev (|t - 0| ≤ Real.exp (10 * t)) ∧
    Real.exp (3 * Flight.cap k * (t - s')) ≺ Real.exp (10 * t) := by
  have h := top_huge ht
  refine ⟨(h.mono (h.pos.mono fun h => by linarith only [h])).exp, near_huge h hs,
    h.pos.mono (fun h => ?_), huge_exp_gap (h.mono ?_)⟩
  · rw [sub_zero, abs_of_pos h]
    exact le_trans (by linarith only [h]) (Real.add_one_le_exp _)
  filter_upwards [near_huge h hs, near_huge h hs.neg] with _ h g
  linarith only [h, g, mul_le_of_le_one_left (sub_nonneg.mpr h) (cap_le_one k)]

lemma radius_ring : Flight.radius ∈ Flight.ringSet :=
  ⟨Flight.enter_range.2.le.trans (by norm_num [Flight.radius]), le_rfl⟩

lemma start_run {b : Bool} {u : Sky} (c : Medium p g) (h : Flight.OK g b u)
    (t) (ht : u.t ≤ t) :
    Through (gout b g) Flight.zoneSet u.t u.phase t :=
  let q := c.laws.profile h
  q.through ((q.before radius_ring).le.trans ht)

namespace Current

variable (c : Current k p m g f)
    {b : Bool} {a : Node} {a' : Hy Node}
    (hn : Flight.SafeNode g b a) (ha : Near (𝓝 a) a')

include c hn

lemma event : a.event ∈ envelope := by
  rw [← Flight.launch_event g b]
  apply zone_subset
  exact tx_sp (Flight.launch g b a).1 ▸
    (start_run c.limit hn.safe.toOK _ le_rfl).start

include ha

lemma visit : Shooting.Visit m (gout b g) a 0 (gout b f) a' :=
  Shooting.visit_zero (by exact_mod_cast le_trans (by decide) c.high)
    (WithTop.coe_le_coe.mpr le_top) hn.valid ha
    (c.limit.sliced b (c.event hn).le) (c.converges b _)

lemma spot :
    TendsCAt m uf (fun _ => a'.spot (gout b f)) (a.spot (gout b g)) 0 :=
  (c.visit hn ha).spot rfl (show rad (0 : V 2) < 1 by simp)

lemma spot_near {l : Hy Label} (hl : Near (𝓝 0) l) :
    Near (𝓝 (Flight.launch g b a)) (a'.spot (gout b f) l) :=
  (c.spot hn ha).near hl

lemma safe {l : Hy Label} (hl : Near (𝓝 0) l) :
    Ev (Flight.Safe f b (a'.spot (gout b f) l)) :=
  c.steady.safe hn.safe (c.spot_near hn ha hl)

end Current

def pair (u : Sky) := (u.t, u.phase)

lemma pair_cd {j} : ContDiff ℝ j pair :=
  ((contDiff_apply ℝ ℝ 0).comp contDiff_fst).prodMk
    ((contDiff_sp.comp contDiff_fst).prodMk contDiff_snd)

namespace Current

variable (c : Current k p m g f)
    {b : Bool} {a : Node} {a' : Hy Node}
    (hn : Flight.SafeNode g b a) (ha : Near (𝓝 a) a')
include c hn ha

lemma sending {j : ℕ} (hj : j < m) {l : Hy Label} (hl : Near (𝓝 0) l)
    {t : Hy ℝ} (ht : Near atTop t) :
    Ev (2 ≤ Real.exp (10 * t) ∧
      Ticket j (Real.exp (10 * t)) (gout b f) 0 (pair ∘ a'.spot (gout b f)) l t ∧
      Billed j (Real.exp (10 * t)) (fun y => a'.stamp (gout b f) y.1) l ∧
      a'.stamp (gout b f) l.1 ≤ t) := by
  have hr := ((c.spot hn ha).of_le (Nat.cast_le (α := ℕ∞ω) |>.mpr hj.le)).nearJet hl |>.post
    pair_cd.contDiffAt
  obtain ⟨hd, he, hage, hp⟩ := pay_long k hr.near.fst ht
  have tr := c.ticket hj hr (start_run c.limit hn.safe.toOK)
    (((c.safe hn ha hl).and (c.media.and he)).mono
      fun h => start_run h.2.1 h.1.toOK _ h.2.2)
    he hage hd hp
  exact ((hd _ (.const 2)).mono le_of_lt).and
    (tr.and ((bill_near hd hr.fst).and he))

end Current

private lemma cost_jnorm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {F' : Hy (E → F)} {x : Hy E} {j : ℕ} {d : ℝ} {t : Hy ℝ}
    (h : Ev (Billed (j + 1) (Real.exp (10 * t) ^ d) F' x)) :
    jnorm j F' x ≲ Real.exp (10 * d * t) := by
  refine .of_le (.of_forall (jnorm_nonneg ..)) ?_
  filter_upwards [h] with _ h
  have q := (h.order (Nat.le_succ j)).cost
  rwa [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_right_comm 10] at q

theorem makeLongAPI [Course.API] [Flight.ReverseAPI] [Flight.API] : Shooting.LongAPI where
  spot_near hv _ _ ha _ hm := Shooting.spot_near hv ha hm
  live_near := Shooting.live_near
  high j := by
    obtain ⟨d, hd, u⟩ := universal_cost (j + 1) (by omega)
    refine ⟨10 * d, by positivity, ?_⟩
    intro b p m k g f a a' l t hj hc hcd hdr _ hn ha hl ht
    have c := current_of_drift (by omega) hc hcd hdr
    have h := c.sending hn ha (j := j + 1) (by omega) hl ht
    have v : Ev (Billed (j + 1) (Real.exp (10 * t) ^ d) (Shooting.outward (gout b f) a') (l, t) ∧
        Billed (j + 1) (Real.exp (10 * t) ^ d) (Shooting.sender (gout b f) a') (l, t)) :=
      h.mono fun h => without_expected_type u _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨cost_jnorm v.left, cost_jnorm v.right⟩

/-! ### Station visits -/

structure Kitbag (p n : ℕ) (g : Fabric) (a : UnitID → Node) (δ : ℝ) (W : Way) : Prop
    extends Medium p W.g, W.Clockwork, Flight.Room W.g g n a δ where
  ticks : W.ticks = p
  roster {i} : W.has i → i.Active n
  tickback (z : ℤ) : W.Tock (z * p)
  event_echo {i} : W.has i → ∀ z : ℤ,
    (a (i.shift (z * p))).event = (a i).event + tx (Cyl.shift (z * p)) 0
  launch_echo {i} : W.has i → ∀ z : ℤ,
    Flight.launch g i.origin (a (i.shift (z * p))) =
      (Flight.launch g i.origin (a i)).shift (Cyl.shift (z * p))

/-- Context for issuing a warranty. We give ourselves a large constant C;
ease it back toward an ordinary one afterwards. -/
structure Station (j n m k p : ℕ) (g : Fabric) (a : UnitID → Node) (d δ : ℝ)
    (W : Hy Way) (C : Hy ℝ) : Prop extends Current k p m g W.g where
  depot : Depot j n m k p g a d
  pos : 0 < δ
  kitbag : Ev (Kitbag p n g a δ W)
  home_node (i : UnitID) : i.Home p → Ev (W.has i) → Near (𝓝 (a i)) (W.node i)
  home_width (i : UnitID) : i.Home p → Ev (W.has i) → Near (𝓝 0) (W.w i)
  width (i : UnitID) : Ev (W.has i) → Ev (0 < W.w i)
  huge : Huge 0 C
  money (i : UnitID) : Ev (W.has i) → Huge 0 (C * W.ζ i)

variable {j n : ℕ} {a : UnitID → Node} {d δ : ℝ} {W : Hy Way} {C : Hy ℝ}

lemma kitbag [Node.Theory] (s : Depot j n m k p g a d) {b : Hy ℝ}
    (v : DepotVisit n m p g a b W) (c : Current k p m g W.g) :
    ∃ δ > 0, Ev (Kitbag p n g a δ W) := by
  obtain ⟨δ, hδ, h⟩ := c.steady.room s.repeat_nodes s.clear
  refine ⟨δ, hδ, ?_⟩
  have ec := c.limit.laws.echo
  filter_upwards [c.media, v.echo, h, v.ticks, v.active] with _ hm he hr ht ha
  refine ⟨hm, he, hr, ht, ha _, fun z => ?_, fun hi z => ?_, fun hi z => ?_⟩
  · rw [← ht]
    refine he.tock z (fun b x => ?_)
    rw [ht]
    exact hm.period b z x
  · rw [s.repeat_nodes (ha _ hi)]
    rfl
  · rw [s.repeat_nodes (ha _ hi)]
    exact (ec z).launch (s.clear.node (ha _ hi))

private lemma money_le {B : ℕ} (hn : 2 ≤ B) {b : ℝ} (hb : b ∈ Ioc 0 1) :
    (B : ℝ) ≤ (((1 + b⁻¹) * B) ^ B * b ^ 2) := by
  have h : 1 ≤ (B : ℝ) := by exact_mod_cast le_trans (by decide) hn
  have p := hb.1
  have q : 1 ≤ 1 + b⁻¹ := by simpa using (inv_pos.mpr p).le
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le q h) hn) (by positivity))
  rw [← mul_pow, mul_right_comm, add_mul, inv_mul_cancel₀ p.ne']
  exact (le_self_pow₀ h (by decide : 2 ≠ 0)).trans (pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_left (by positivity) (by simpa using p.le)) _)

lemma issue_of_station [Node.Theory] (s : Depot j n m k p g a d) {b : Hy ℝ}
    (v : DepotVisit n m p g a b W) (c : Current k p m g W.g)
    (P : Hy (ℝ → Prop))
    (h : ∀ {δ : ℝ} {C : Hy ℝ}, Station j n m k p g a d δ W C → Ev (P C)) :
    ∃ B : ℕ, 1 ≤ B ∧ Ev (P (((1 + b⁻¹) * B) ^ B)) := by
  obtain ⟨δ, hδ, hk⟩ := kitbag s v c
  by_contra! hn
  obtain ⟨B, hB, hB'⟩ := overspill
    (fun B => 1 ≤ B → ¬P (((1 + b⁻¹) * B) ^ B))
    (fun B => ev_imp.mpr fun hb => ev_not.mpr (hn B (ev_const.mp hb)))
  let C : Hy ℝ := ((1 + b⁻¹) * B) ^ B
  suffices q : Station j n m k p g a d δ W C from
    ev_not.mp (Ev.mp (near_atTop.mp hB 1) hB') (h q)
  have cp : Ev (0 ≤ C) :=
    v.window.mono fun h => by
      have := h.1
      dsimp [C]; positivity
  have money : Huge 0 (C * b ^ 2) :=
    (top_huge (hB.map tendsto_natCast_atTop_atTop)).mono
      (((near_atTop.mp hB 2).and v.window).mono fun h => money_le h.1 h.2)
  have w (i) (hi : Ev (W.has i)) : Ev (0 < b ∧ b ≤ W.w i) := by
    filter_upwards [v.window, v.min_width, hi] with _ h hm hi using ⟨h.1, hm _ hi⟩
  exact {
    toCurrent := c
    depot := s
    pos := hδ
    kitbag := hk
    home_node := v.nodes
    home_width := v.widths
    width := fun i hi => (w i hi).mono fun h => h.1.trans_le h.2
    huge := money.mono ((cp.and v.window).mono fun h =>
      mul_le_of_le_one_right h.1 (pow_le_one₀ h.2.1.le h.2.2))
    money := fun i hi => money.mono ((cp.and (w i hi)).mono fun h =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.2.1.le h.2.2 _) h.1)
  }

lemma ev_bool {P : Hy (Bool → Prop)} :
    Ev (∀ b : Bool, P b) ↔ ∀ b : Bool, Ev (P b) :=
  eventually_all

/-- A standard packet that's active in the visit. -/
structure Bay (j n m k p : ℕ) (g : Fabric) (a : UnitID → Node) (d δ : ℝ)
    (W : Hy Way) (C : Hy ℝ) (i : UnitID) : Prop
    extends Station j n m k p g a d δ W C where
  has : Ev (W.has i)

namespace Station

variable (s : Station j n m k p g a d δ W C)
include s

lemma period_pos : 0 < p := s.limit.course.pos

lemma bay {i : UnitID} (h : Ev (W.has i)) : Bay j n m k p g a d δ W C i := ⟨s, h⟩

lemma packets {P : Hy (UnitID → Prop)}
    (echo : Ev (∀ i : UnitID, W.has i → P i → ∀ z : ℤ, P (i.shift (z * p))))
    (here : ∀ i : UnitID, Bay j n m k p g a d δ W C i → Ev (P i)) :
    Ev (∀ i, W.has i → P i) := by
  have hp := s.period_pos
  have h : Ev (∀ i ∈ UnitID.roster n p, W.has i → P i) :=
    (eventually_all_finset _).mpr fun i _ => ev_imp.mpr fun hi => here i (s.bay hi)
  filter_upwards [h, echo, s.kitbag] with _ h echo c
  intro i hi
  let r := i.reduce p
  let z := i.epoch p
  have e : r.shift (z * p) = i := i.shift_reduce p
  have hr := (c.tickback z).has r |>.mp (e.symm ▸ hi)
  have q := h r (UnitID.mem_roster.mpr ⟨c.roster hr, i.reduce_home hp⟩) hr
  exact e ▸ echo r hr q z

end Station

namespace Bay

variable {i : UnitID} (b : Bay j n m k p g a d δ W C i)
include b

lemma active : i.Active n :=
  ev_const.mp ((b.kitbag.and b.has).mono fun h => h.1.roster h.2)

lemma safeNode : Flight.SafeNode g i.origin (a i) :=
  b.depot.clear.node b.active

lemma reduce : Bay j n m k p g a d δ W C (i.reduce p) :=
  b.bay ((b.kitbag.and b.has).mono fun h =>
    ((h.1.tickback (i.epoch p)).has _).mp (by rw [UnitID.shift_reduce]; exact h.2))

lemma node : Near (𝓝 (a i)) (W.node i) := by
  let r := i.reduce p
  let z := i.epoch p
  have hr := b.home_node r (i.reduce_home b.period_pos) b.reduce.has
  have e := b.depot.repeat_nodes b.reduce.active z
  rw [UnitID.shift_reduce] at e
  rw [e]
  let t := Cyl.shift (z * p)
  have he : Near (𝓝 ((a r).shift t)) ((W.node r).shift t) :=
    (hr.fst.add (.const _)).prodMk hr.snd
  exact he.congr ((b.kitbag.and b.reduce.has).mono fun h => by
    simpa [UnitID.shift_reduce, z] using ((h.1.tickback z).node h.2).symm)

lemma w : Near (𝓝 0) (W.w i) :=
  (b.home_width _ (i.reduce_home b.period_pos) b.reduce.has).congr
    ((b.kitbag.and b.reduce.has).mono fun h => by
      simpa [UnitID.shift_reduce] using ((h.1.tickback (i.epoch p)).w h.2).symm)

lemma positive : Ev (0 < W.w i) := b.width i b.has

lemma funded : Huge 0 (C * W.ζ i) := b.money i b.has

lemma ζ : Near (𝓝 0) (W.ζ i) := by simpa [Way.ζ] using b.w.pow 2

lemma port : Near (𝓝 (a i).event) (W.event i) := b.node.fst

lemma time : Near (𝓝 (a i).time) (W.time i) := b.port.apply 0

end Bay

def desk (g : Fabric) (a : UnitID → Node) (i : UnitID) :=
  gout i.origin g (a i).event

def baseFrame (g : Fabric) (a : UnitID → Node) (i : UnitID) :=
  basisMatrix (desk g a i)

def dart (g : Fabric) (a : UnitID → Node) (i : UnitID) :=
  Flight.launch g i.origin (a i)

namespace Bay

variable {i : UnitID} (b : Bay j n m k p g a d δ W C i)
include b

lemma desk_slice : Sliced (desk g a i) :=
  b.limit.sliced _ (b.event b.safeNode).le

lemma desk_near : Near (𝓝 (desk g a i)) (W.met i.origin (W.event i)) :=
  (b.converges _ _).near b.port

lemma basis : Near (𝓝 (baseFrame g a i)) (W.basis i) :=
  b.desk_near.map (Mesh.basisMatrix_cd b.desk_slice).continuousAt

lemma basis_det : (baseFrame g a i).det ≠ 0 :=
  Mesh.basisMatrix_det b.desk_slice

lemma basis_inv : Near (𝓝 (baseFrame g a i)⁻¹) (W.basis i)⁻¹ :=
  b.basis.tendsto.matrix_inv b.basis_det

lemma lapse : Near (𝓝 (baseFrame g a i 0 0)) (W.basis i 0 0) :=
  b.basis.tendsto.matrix_elem 0 0

lemma lapse_pos : 0 < baseFrame g a i 0 0 :=
  Mesh.basisMatrix_pos b.desk_slice

lemma span : Near (𝓝 0) (W.span i) := by simpa [Way.span] using b.ζ.mul b.lapse

lemma blowTime {s : ℝ} {t : Hy ℝ} (ht : Near (𝓝 s) t) :
    Near (𝓝 (a i).time) (W.blowTime i t) := by
  simpa [Way.blowTime] using b.time.add (b.span.mul ht)

lemma blow {x : V 4} {X : Hy (V 4)} (hx : Near (𝓝 x) X) :
    Near (𝓝 (a i).event) (W.blow i X) := by
  simpa [Way.blow] using b.port.add (b.ζ.smul (b.basis.tendsto.matrix_mulVec hx))

lemma dart_ok : Flight.OK g i.origin (dart g a i) := b.safeNode.safe.toOK

lemma profile : Flight.Profile g i.origin (dart g a i) :=
  b.limit.laws.profile b.dart_ok

lemma dart_near {l : Hy Label} (hl : Near (𝓝 0) l) :
    Near (𝓝 (dart g a i)) (W.spot i l) := b.spot_near b.safeNode b.node hl

lemma sit : Shooting.Visit m (gout i.origin g) (a i) 0 (W.met i.origin) (W.node i) :=
  b.visit b.safeNode b.node

end Bay

/-! ### Elementary clearance of centers -/

lemma compact_near_norm {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {x : Hy E} {r : ℝ} (h : Ev (‖x‖ ≤ r)) :
    ∃ y : E, ‖y‖ ≤ r ∧ Near (𝓝 y) x := by
  simpa [Metric.mem_closedBall] using (isCompact_closedBall 0 r).exists_near (x := x)
    (by simpa [Metric.mem_closedBall] using h)

def Close (a : UnitID → Node) (d δ : ℝ) (W : Way) (i : UnitID) : Prop :=
  0 < W.w i ∧ W.w i < tw ∧ W.span i < 0.001 ∧
  ∀ X, ‖X‖ ≤ 2 →
    rad (sp (W.blow i X)) < min 0.10 d ∧
    dist (W.blow i X) (a i).event < min (δ / 2) 0.05

lemma Bay.close {i} (b : Bay j n m k p g a d δ W C i) :
    Ev (Close a d δ W i) := by
  refine b.positive.and ((b.w.ev (gt_mem_nhds tw_pos)).and
    ((b.span.ev (gt_mem_nhds (by norm_num))).and ?_))
  refine ev_forall.mpr fun X => ev_imp.mpr fun hx => ?_
  obtain ⟨x, -, hx⟩ := compact_near_norm hx
  have hs := lt_min_iff.mpr (b.depot.center i b.active)
  have hp := lt_min (half_pos b.pos) (by norm_num : (0 : ℝ) < 0.05)
  exact (((b.blow hx).map (continuous_rad.comp continuous_sp).continuousAt).ev
    (gt_mem_nhds hs)).and ((b.blow hx).ev (Metric.ball_mem_nhds _ hp))

lemma Station.close (s : Station j n m k p g a d δ W C) :
    Ev (∀ i, W.has i → Close a d δ W i) := by
  refine s.packets ?_ (fun _ => Bay.close)
  filter_upwards [s.kitbag] with _ h
  intro i hi c z
  simp only [Close, (h.tickback z).w hi, (h.tickback z).span hi, (h.tickback z).blow hi,
    h.event_echo hi, sp_add, sp_tx, add_zero, dist_add_right]
  exact c

section
variable {W : Way}

/-- The room and center properties. -/
structure Berth (p n : ℕ) (g : Fabric) (a : UnitID → Node) (d δ : ℝ) (W : Way) : Prop
    extends Kitbag p n g a δ W where
  close {i} : W.has i → Close a d δ W i
  two : 2 ≤ p
  slot {i} : W.has i → Flight.InSlot i (a i)
  pos : 0 < δ

namespace Kitbag
variable (h : Kitbag p n g a δ W)
include h

lemma roster_set :
    {i | W.has i ∧ i.Home W.ticks} ⊆ (UnitID.roster n p : Set UnitID) := by
  rw [h.ticks]
  exact fun _ hh => UnitID.mem_roster.mpr ⟨h.roster hh.1, hh.2⟩

end Kitbag

namespace Berth

variable (h : Berth p n g a d δ W) {i : UnitID}
include h

lemma w_pos (hi : W.has i) : 0 < W.w i := (h.close hi).1

lemma desk (hi : W.has i) : Sliced (W.met i.origin (W.event i)) := by
  have a := ((h.close hi).2.2.2 0 (by simp)).1
  rw [blow_zero] at a
  exact h.sliced _ (((lt_min_iff.mp a).1).le.trans (by norm_num))

lemma det (hi : W.has i) : (W.basis i).det ≠ 0 := Mesh.basisMatrix_det (h.desk hi)

lemma tile_near (hi : W.has i) {x} (hx : ‖W.zoom i x‖ ≤ 2) :
    rad (sp x) < 0.10 ∧ rad (sp x) < d ∧ dist x (a i).event < δ / 2 := by
  have hh := (h.close hi).2.2.2 _ hx
  have he : W.blow i (W.zoom i x) = x := by
    have hp : 0 < W.ζ i := pow_pos (h.w_pos hi) _
    rw [blow, zoom, Matrix.mulVec_smul, smul_inv_smul₀ hp.ne',
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.det hi)),
      Matrix.one_mulVec, add_sub_cancel]
  rw [he, lt_min_iff, lt_min_iff] at hh
  exact ⟨hh.1.1, hh.1.2, hh.2.1⟩

lemma time_near (hi : W.has i) {t} (ht : |W.zoomTime i t| ≤ 2) :
    dist t (a i).time < δ / 2 ∧ dist t (a i).time < 0.05 := by
  have hp : 0 < W.span i := mul_pos (pow_pos (h.w_pos hi) _) (Mesh.basisMatrix_pos (h.desk hi))
  have hh := ((h.close hi).2.2.2 (tx (W.zoomTime i t) 0) (by simpa [norm_tx] using ht)).2
  rw [dist_eq_norm] at hh
  have hb := (norm_le_pi_norm _ 0).trans_lt hh
  rw [Pi.sub_apply, W.blow_time, tx_zero, blowTime, zoomTime, mul_div_cancel₀ _ hp.ne',
    add_sub_cancel, ← dist_eq_norm] at hb
  exact lt_min_iff.mp hb

lemma sound : W.Sound where
  toClockwork := h.toClockwork
  ticks_two := h.ticks.symm ▸ h.two
  finite := (Finset.finite_toSet _).subset h.roster_set
  course := h.ticks.symm ▸ h.course
  echo := h.ticks.symm ▸ h.course.echo
  cart := (h.course.base false).good
  met_shift b x z := by
    rw [h.ticks]
    exact h.period b z x
  sliced := h.sliced
  basis_ortho hi := Mesh.basisMatrix_ortho (h.desk hi)
  basis_det := h.det
  basis_pos hi := Mesh.basisMatrix_pos (h.desk hi)
  w_pos := h.w_pos
  w_small hi := (h.close hi).2.1
  span_small hi := (h.close hi).2.2.1
  time_slot {i} hi t ht := by
    obtain ⟨hl, hr⟩ := h.slot hi
    have q := abs_lt.mp (h.time_near hi ht).2
    unfold UnitID.age
    constructor <;> linarith only [hl, hr, q.1, q.2]
  separated {i j} hi hj he t ht ht' := by
    by_contra hn
    have hs := h.apart (h.roster hi) (h.roster hj) hn he
    linarith only [hs, (h.time_near hi ht).1, (h.time_near hj ht').1,
      dist_triangle (a i).time t (a j).time, dist_comm t (a i).time]
  near hi _ hx := (h.tile_near hi hx).1

lemma centered : W.Centered d :=
  fun _ hi _ hx => (h.tile_near hi (le_trans hx (by norm_num))).2.1

end Berth
end

namespace Station

variable (s : Station j n m k p g a d δ W C)
include s

lemma berth : Ev (Berth p n g a d δ W) := by
  have hh := @s.depot.clear.slot
  have ht := s.depot.ticks
  have pos := s.pos
  filter_upwards [s.kitbag, s.close] with _ h hc
  exact ⟨h, hc _, ht, fun hi => hh (h.roster hi), pos⟩

lemma sound : Ev W.Sound := s.berth.mono Berth.sound

lemma centered : Ev (W.Centered d) := s.berth.mono Berth.centered

end Station

/-! ### Sweeping backwards from a box collar -/

def neighbors (n : ℕ) (t : ℝ) : Finset UnitID :=
  ((Finset.Iic n) ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ))).image
    (fun x => ⟨⟨x.1, ⌊t / Real.log 2⌋, x.2.1⟩, x.2.2.1, x.2.2.2⟩)

namespace Berth

variable {W : Way} (h : Berth p n g a d δ W)
include h

lemma neighbor {i : UnitID} (hi : W.has i) {y : V 4} (hy : ‖W.zoom i y‖ ≤ 0.37 * L)
    {t : ℝ} (ht : dist (y 0) t < 0.10) :
    i ∈ neighbors n t := by
  obtain ⟨l, r⟩ := h.sound.tile_slot hi (hy.trans (by norm_num [L]))
  unfold UnitID.age Cyl.shift at l r
  have hd := abs_lt.mp ht
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : ⌊t / Real.log 2⌋ = i.slot := by
    rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> linarith only [l, r, hd.1, hd.2]
  exact Finset.mem_image.mpr ⟨(i.cycle, i.half, i.origin, i.sib),
    by simpa [Tag.Active] using h.roster hi, by rw [e]⟩

lemma quiet {i : UnitID} {y : V 4} {t : ℝ} (hd : dist (y 0) t < 0.10)
    (neigh : ∀ v ∈ neighbors n t, W.has v → v.origin = i.origin →
      0.37 * L < ‖W.zoom v y‖) :
    ∀ v, W.has v → v.origin = i.origin → 0.37 * L < ‖W.zoom v y‖ := by
  intro v hv he
  by_contra! hz
  exact (neigh v (h.neighbor hv hz hd) hv he).not_ge hz

lemma boxPath_open (i : UnitID) : IsOpen (W.boxPath i) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have ht := continuous_apply (0 : Fin 4) (A := fun _ => ℝ) |>.continuousAt (x := x)
  have hv : ∀ᶠ y in 𝓝 x, ∀ v ∈ neighbors n (x 0), W.has v → v.origin = i.origin →
      0.37 * L < ‖W.zoom v y‖ := by
    simp only [eventually_all_finset, eventually_all]
    intro v _ hv he
    exact (W.cd_zoom v).continuous.norm.continuousAt.eventually
      (lt_mem_nhds (hx.2.2 v hv he))
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
      (gt_mem_nhds hx.1),
    (ht.sub_const _).eventually (gt_mem_nhds hx.2.1),
    ht.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 0.10)), hv]
    with y hr ha hd hn
  exact ⟨hr, ha, h.quiet hd hn⟩

end Berth

/-- A ray chord as a secant times the length of its time projection. -/
lemma chord (g : Met) (u : Sky) (t) :
    (u.atTime g t).1 - u.1 = (t - u.t) • tx 1 (secVel g u.t u.phase t) := by
  change tx _ _ - _ = _
  have e : tx u.t u.phase.1 = u.1 := tx_sp _
  rw [← e, ← tx_sub, ← tx_smul, mul_one]
  by_cases h : u.t = t
  · subst t; simp
  · rw [secVel, ite_eq_right h, smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm h))]

lemma Sound.chord {W : Way} (h : W.Sound) {i : UnitID} (hi : W.has i)
    {X Y : V 4} {u : Sky} {t}
    (hx : W.blow i X = u.1)
    (hy : W.blow i Y = (u.atTime (W.met i.origin) t).1) :
    W.basis i *ᵥ (Y - X) = (W.basis i 0 0 * (Y 0 - X 0)) •
      tx 1 (secVel (W.met i.origin) u.t u.phase t) := by
  have c := Way.chord (W.met i.origin) u t
  have e : t - u.t = W.ζ i * (W.basis i 0 0 * (Y 0 - X 0)) := by
    change (u.atTime (W.met i.origin) t).1 0 - u.1 0 = _
    rw [← hy, ← hx, W.blow_time, W.blow_time]
    unfold blowTime span; ring
  rw [← hy, ← hx, blow, blow, add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.mulVec_sub,
    e, mul_smul] at c
  exact smul_right_inj (h.ζ_pos hi).ne' |>.mp c

lemma lip_safe {x y : V 4} (hx : x ∈ boxLip) (ht : y 0 ≤ x 0)
    (h : bil (eta 4) (y - x) (y - x) = 0) :
    0.37 * L < ‖y‖ := by
  have hn : - ‖y‖ ≤ y 0 := (abs_le.mp (norm_le_pi_norm y 0)).1
  rcases hx with ⟨⟨-, hx⟩, -⟩ | ⟨hx, hx', -⟩
  · linarith only [hx, L_pos, ht, hn]
  rw [bil_eta, Pi.sub_apply, ← rad_sq, sp_sub] at h
  have hl : ‖sp y - sp x‖ ≤ x 0 - y 0 :=
    (norm_le_rad _).trans (le_of_sq_le_sq (by linarith only [h]) (sub_nonneg.mpr ht))
  linarith only [hx', (abs_le.mp hx).2, hn, hl, norm_sp_le y,
    norm_sub_norm_le (sp x) (sp y), norm_sub_rev (sp x) (sp y), L_pos]

namespace Bay
variable [LensAPI] {i : UnitID} (b : Bay j n m k p g a d δ W C i)
include b

lemma chord_null {x y : V 4} {X Y : Hy (V 4)} {u : Hy Sky} {q : V 3} {t : Hy ℝ}
    (hx : Near (𝓝 x) X) (hy : Near (𝓝 y) Y)
    (hn : q ≠ 0) (hu : Near (𝓝 ((a i).event, q)) u)
    (hX : Ev (W.blow i X = u.1))
    (hY : Ev (W.blow i Y = (u.atTime (W.met i.origin) t).1)) :
    bil (eta 4) (y - x) (y - x) = 0 := by
  have ht := ((b.blow hy).congr hY).apply 0
  have v : Near (𝓝 (tang (desk g a i) q))
      (tx 1 (secVel (W.met i.origin) u.t u.phase t)) :=
    ((Near.const 1).prodMk
      ((b.secant _ (b.event b.safeNode) hn hu ht).near hu.snd)).map
      (txCLE 3).continuous.continuousAt
  have lhs : Near _ _ := b.basis.tendsto.matrix_mulVec (hy.sub hx)
  have rhs := (b.lapse.mul ((hy.apply 0).sub (hx.apply 0))).smul v
  have he := (lhs.congr
    ((((b.sound.and b.has).and hX).and hY).mono fun h =>
      h.1.1.1.chord h.1.1.2 h.1.2 h.2)).unique rhs
  have ho : pull (desk g a i) (baseFrame g a i) = eta 4 :=
    Mesh.basisMatrix_ortho b.desk_slice
  rw [← ho, bil_pull, he, bil_smul_left, bil_smul_right,
    tang_null b.desk_slice hn, mul_zero, mul_zero]

lemma clears_neighbor {x : V 4} (hx : x ∈ boxLip)
    {X : Hy (V 4)} (hx' : Near (𝓝 x) X)
    {u : Hy Sky} {q : V 3} (hn : q ≠ 0) (hu : Near (𝓝 ((a i).event, q)) u)
    (hX : Ev (W.blow i X = u.1))
    (hok : Ev (Flight.OK W.g i.origin u))
    {t : Hy ℝ}
    (hr : Ev (Flight.cross W.g i.origin i.origin u Flight.radius ≤ t)) (ht : Ev (t ≤ u.t))
    {v : UnitID} (hv : Ev (W.has v)) (he : v.origin = i.origin) :
    Ev (0.37 * L < ‖W.zoom v (Flight.sky W.g i.origin i.origin u t).1‖) := by
  let z : Hy (V 4) := (Flight.sky W.g i.origin i.origin u t).1
  let Y : Hy (V 4) := W.zoom v z
  change Ev (0.37 * L < ‖Y‖)
  simp only [← not_le, ev_not]
  intro hlow
  obtain ⟨y, hy, hy'⟩ := compact_near_norm hlow
  have hY : Ev (W.blow v Y = z) :=
    (b.sound.and hv).mono fun h => h.1.blow_zoom h.2 _
  by_cases heq : i = v
  · subst v
    have c := b.chord_null hx' hy' hn hu hX (t := t) (by
      filter_upwards [hY, hok, b.media, hr] with _ hy hok h hr
      exact hy.trans (congrArg Prod.fst ((h.laws.profile hok).home hr)))
    suffices y 0 ≤ x 0 from (lip_safe hx this c).not_ge hy
    apply (hy'.apply 0).le (hx'.apply 0)
    filter_upwards [b.sound, b.has, hX, hY, ht] with _ s hi hx hy ht
    rw [← (s.blowTime_mono hi).le_iff_le, ← W.blow_time, ← W.blow_time, hy, hx]
    exact le_trans (le_of_eq (Flight.sky_t ..)) ht
  have bv := b.bay hv
  have hz := (bv.blow hy').congr hY
  have e : Ev (Flight.Earlier W.g i.origin u.1 z ∨ Flight.Earlier W.g i.origin z u.1) := by
    rcases lt_or_gt_of_ne heq with h | h
    · have a := b.depot.clear.earlier b.active bv.active he.symm h
      exact (b.steady.earlier a hu.fst hz).mono Or.inl
    · have a := b.depot.clear.earlier bv.active b.active he h
      rw [he] at a
      exact (b.steady.earlier a hz hu.fst).mono Or.inr
  apply ev_const.mp
  filter_upwards [e, b.media, hok, hr] with _ e h hok hr
  exact h.laws.misses hok e hr rfl

end Bay

/-- At every collar point, each backward ray avoids all core boxes. -/
def Headwind (W : Way) (i : UnitID) (u : Sky) : Prop :=
  Flight.OK W.g i.origin u ∧ i.age u.t < 0.8 ∧
  ∀ t, t ∈ Icc (Flight.cross W.g i.origin i.origin u Flight.radius) u.t →
    ∀ v, W.has v → v.origin = i.origin →
      0.37 * L < ‖W.zoom v (Flight.sky W.g i.origin i.origin u t).1‖

def Seaworthy (W : Way) (i : UnitID) : Prop :=
  ∀ X ∈ boxLip, ∀ q, ‖q‖ = 1 → W.Headwind i (W.blow i X, q)

lemma Bay.seaworthy [LensAPI] {i} (b : Bay j n m k p g a d δ W C i) :
    Ev (W.Seaworthy i) := by
  unfold Seaworthy
  simp only [ev_forall, ev_imp]
  intro X hx Q hq
  obtain ⟨x, hx, hx'⟩ := boxLip_compact.exists_near hx
  obtain ⟨q, -, hq'⟩ := compact_near_norm (hq.mono le_of_eq)
  have e := hq'.norm.unique ((Near.const 1).congr (hq.mono Eq.symm))
  have hn : q ≠ 0 := norm_pos_iff.mp (by simp [e])
  let u : Hy Sky := (W.blow i X, Q)
  have hu := (b.blow hx').prodMk hq'
  have hok : Flight.OK g i.origin ((a i).event, q) := ⟨b.safeNode.track, hn⟩
  have track := b.steady.track hok.track (hu.fst.map continuous_sp.continuousAt)
  have hok' : Ev (Flight.OK W.g i.origin u) :=
    (track.and (hq'.ev (eventually_ne_nhds hn))).mono fun h => ⟨h.1, h.2⟩
  have hu0 : Near (𝓝 (a i).time) u.t := hu.fst.apply 0
  refine hok'.and (Ev.and ?_ (ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_))
  · have lh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    exact (hu0.sub (.const _)).ev (gt_mem_nhds (by
      linarith only [lh, (b.depot.clear.slot b.active).2]))
  have hr := ((b.steady.crossC hok i.origin _ radius_ring).near (hu.prodMk (.const _)))
  obtain ⟨t₀, ht₀, _⟩ | htop := near_future hr ht.left
  · let y : Hy (V 4) := (Flight.sky W.g i.origin i.origin u t).1
    have hd : Ev (dist (y 0) t₀ < 0.10) :=
      (ht₀.congr (.of_forall (Flight.sky_t ..).symm)).ev (Metric.ball_mem_nhds _ (by norm_num))
    have near : Ev (∀ v ∈ neighbors n t₀, W.has v → v.origin = i.origin →
        0.37 * L < ‖W.zoom v y‖) := by
      apply (eventually_all_finset _).mpr
      exact fun v _ => ev_imp.mpr fun hv => ev_imp.mpr fun he =>
        b.clears_neighbor hx hx' hn hu (.of_forall rfl) hok' ht.left ht.right hv (ev_const.mp he)
    exact (b.berth.and (hd.and near)).mono fun h => h.1.quiet h.2.1 h.2.2
  · filter_upwards [htop.ev (eventually_gt_atTop ((a i).time + 1)), ht,
      hu0.ev (ge_mem_nhds (lt_add_one _))] with _ h ht hs
    exact (h.not_ge (ht.2.trans hs)).elim

lemma slot_age (i : UnitID) (t : ℝ) (d : ℤ) :
    (i.shift d).age (t + Cyl.shift d) = i.age t := by
  simp [UnitID.age, Cyl.shift_add]

lemma shift_ok {u : Sky} {b : Bool} (h : Flight.OK g b u) (T : ℝ) :
    Flight.OK g b (u.shift T) :=
  ⟨by simpa [Sky.shift, sp_add] using h.track, h.ne⟩

lemma id_unshift (d : ℤ) (v : UnitID) : ∃ q : UnitID, q.shift d = v :=
  ⟨v.shift (-d), by rw [← UnitID.shift_add, neg_add_cancel, UnitID.shift_zero]⟩

lemma real_unshift (T s : ℝ) : ∃ t, t + T = s := ⟨s - T, sub_add_cancel ..⟩

lemma Headwind.shift {W : Way} {d : ℤ} (h : W.Tock d) (e : Flight.EchoLaw W.g (Cyl.shift d))
    {i u} (w : W.Headwind i u) :
    W.Headwind (i.shift d) (u.shift (Cyl.shift d)) := by
  have st : (u.shift (Cyl.shift d)).t = u.t + Cyl.shift d := rfl
  refine ⟨shift_ok w.1 _, by rw [st, slot_age]; exact w.2.1, ?_⟩
  rw [UnitID.shift_origin, st, e.cross w.1 _ _ radius_ring]
  intro s
  obtain ⟨t, rfl⟩ := real_unshift (Cyl.shift d) s
  simp only [mem_Icc, add_le_add_iff_right]
  intro ht v
  obtain ⟨q, rfl⟩ := id_unshift d v
  rw [h.has q, e.sky w.1 _ _ ht.1]
  intro hq he
  simp only [Sky.shift, h.zoom hq]
  exact w.2.2 _ ht q hq he

lemma Station.seaworthy [LensAPI] (s : Station j n m k p g a d δ W C) :
    Ev (∀ i, W.has i → W.Seaworthy i) := by
  refine s.packets ?_ (fun _ => Bay.seaworthy)
  filter_upwards [s.kitbag] with _ h
  intro i hi c z X hx q hq
  rw [(h.tickback z).blow hi]
  exact (c X hx q hq).shift (h.tickback z) (h.laws.echo z)

lemma Headwind.escape [LensAPI] {W : Way} {i u} (w : W.Headwind i u)
    (pr : Flight.Profile W.g i.origin u) {r : ℝ} (hr : 0 < r) :
    ∃ t, Shard.Exits (W.met i.origin) (W.boxPath i) boxExit u.1 (r • u.2) t ∧
      ∀ s ∈ Ico t u.t, Geometry.Lens (W.met i.origin) u.t (rescale r u.phase) s := by
  have hm : 0.135 ∈ Flight.ringSet :=
    ⟨Flight.enter_range.2.le.trans (by norm_num), by norm_num [Flight.radius]⟩
  let t := Flight.cross W.g i.origin i.origin u 0.135
  have c := pr.crosses i.origin hm
  have before : t < u.t := pr.before hm
  refine ⟨t, ⟨before, (through_rescale (s := u.t) (e := u.phase) hr).mpr
    ⟨(pr.through c.ge).lives, ?_⟩, ?_⟩, ?_⟩
  · rw [uIcc_of_ge before.le]
    intro s hs
    have hg := c.ge.trans hs.1
    change (u.atTime (gout i.origin W.g) s).1 ∈ _
    rw [← pr.home hg]
    refine ⟨lt_of_le_of_lt (((pr.point _ hg).rad_le_iff hm).mpr hs.1) (by norm_num), ?_,
      w.2.2 s ⟨hg, hs.2⟩⟩
    exact lt_of_le_of_lt (sub_le_sub_right ((Flight.sky_t ..).le.trans hs.2) _) w.2.1
  · change tx _ (ray _ _ (rescale r u.phase) t).1 ∈ _
    rw [ray_rescale hr, rescale_fst]
    change 0.133 < rad (sp (u.atTime (gout i.origin W.g) t).1)
    rw [← pr.home c.ge, c.rad_eq]
    norm_num
  · intro s hs
    have hg := c.ge.trans hs.1
    exact ((pr.through hg).lives.lens_rescale hr).mpr (pr.lens hg hs.2.ne)

lemma Medium.sweep [LensAPI] {W : Way} {i} (h : Medium p W.g) (w : W.Seaworthy i) :
    Shard.Sweep (W.met i.origin) (W.boxPath i) boxExit (W.boxEdge i) := by
  rintro _ ⟨X, hx, rfl⟩ q hq
  obtain ⟨v, hv, r, hr, rfl⟩ : ∃ v : V 3, ‖v‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ q = r • v :=
    let p := norm_pos_iff.mpr hq
    ⟨‖q‖⁻¹ • q, by simp [norm_smul, p.ne'], ‖q‖, p, (smul_inv_smul₀ p.ne' q).symm⟩
  have g := w X hx v hv
  exact g.escape (h.laws.profile g.1) hr

lemma Station.safeBox [LensAPI] (s : Station j n m k p g a d δ W C) :
    Ev W.Safe := by
  filter_upwards [s.berth, s.seaworthy] with _ h w
  refine ⟨h.sound, fun hi => h.sweep (w _ hi), fun _ => h.boxPath_open _, ?_⟩
  intro i hi x hx
  obtain ⟨q, hq⟩ := exists_ne (0 : V 3)
  obtain ⟨t, ⟨-, ht, -⟩, -⟩ := h.sweep (w _ hi) _ hx q hq
  simpa using ht.start

end

/-!
## Grid

The two local frames, at a smooth station. We work here in the physical metric,
over infinitesimal distances, at a point with standard part. From smooth
convergence we get all the metric and chart estimates needed at this stage,
including exact inversions (through whole slices). The echo allows us to do
this even for tiles at unlimited time.
-/

section

open _root_.Set _root_.Filter Stab.Port Stab.Laser.Ray Stab.Laser.Ray.Local Ultra
open Cyl (Fabric)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ### First-order zoom in smooth families -/

section
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {f : Hy (E → F)} {g : E → F} {x : E} {y : Hy E} {r : Hy ℝ}

lemma near_difference (h : TendsCAt 1 uf @f g x) (hy : Near (𝓝 x) y)
    (hr : Near (𝓝 0) r) (hp : Ev (0 < r)) {v : Hy E} {w : E} (hv : Near (𝓝 w) v) :
    Near (𝓝 (fderiv ℝ g x w)) (r⁻¹ • (f (y + r • v) - f y)) := by
  apply (hv.map (fderiv ℝ g x).continuous.continuousAt).trans_dist
  obtain ⟨B, b, hb⟩ := hv.bounded
  have hz : Near (𝓝 x) (y + r • v) := by simpa using hy.add (hr.smul hv)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨R, hR, l⟩ := h.approximatesLinear (div_pos he b)
  have ball := Metric.closedBall_mem_nhds x hR
  filter_upwards [hy.mem ball, hz.mem ball, l, hp, hb] with _ hy hz l p hb
  have e := l _ hy _ hz
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos p, map_smul] at e
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  rw [← mul_lt_mul_iff_right₀ p, ← Real.norm_of_nonneg p.le, ← norm_smul,
    smul_sub, Real.norm_of_nonneg p.le, smul_inv_smul₀ p.ne']
  refine e.trans_lt ((mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left hb p) (div_pos he b)).trans_eq ?_)
  rw [mul_comm _ B, ← mul_assoc, div_mul_cancel₀ _ b.ne', mul_comm]

lemma tends_difference {m : ℕ} (hm : 1 ≤ m) (h : TendsCAt m uf @f g x)
    (hy : Near (𝓝 x) y) (hr : Near (𝓝 0) r) (hp : Ev (0 < r)) (v : E) :
    TendsCAt m uf (fun _ z => r⁻¹ • (f (y + r • z) - f y)) (fderiv ℝ g x) v := by
  cases m with
  | zero => omega
  | succ m =>
    have h1 := h.of_le (m := 1) (by exact_mod_cast hm)
    have hyz : TendsCAt m uf (fun _ z => y + r • z) (fun _ => x) v := by
      simpa using ((tendsCAt_const hy).add ((tendsCAt_const hr).smul
        (tendsCAt_id (n := (m : ℕ∞ω)) (x := v))))
    rw [Nat.cast_succ]
    refine TendsCAt.succ_of_hasFDerivAt
      ((tendsto_prod_near (fun z => r⁻¹ • (f (y + r • z) - f y)) _).mpr fun w hw =>
        near_difference h1 hy hr hp hw)
      ?_
      (.of_forall fun _ => (fderiv ℝ g x).hasFDerivAt)
      (hyz.andThen (h.fderiv_right (by simp)))
    have hd := h1.eventually_contDiffAt le_rfl (by simp)
    filter_upwards [(tendsto_fst.prodMk hyz.tendsto).eventually hd,
      tendsto_fst.eventually hp] with ⟨i, z⟩ d p
    refine (((d.differentiableAt (by simp)).hasFDerivAt.comp z
      (((hasFDerivAt_id z).const_smul r).const_add y)).sub_const (f y)
      |>.const_smul r⁻¹).congr_fderiv ?_
    ext
    simp [inv_smul_smul₀ p.ne']

end

/-! ### Axis interval -/

def PathClear (W : Way) (i : UnitID) : Prop :=
  (W.node i).Valid (W.met i.origin) ∧
  ∀ t, |t| < 3 * W.ζ i →
    W.center i t ∈ envelope ∧
    HasDerivAt (W.center i) (sliceNormal (W.met i.origin (W.center i t))) t

variable {j n m k p : ℕ} {g : Fabric} {a : UnitID → Node} {d δ : ℝ} {W : Hy Way} {C : Hy ℝ}

namespace Bay
variable {i : UnitID} (b : Bay j n m k p g a d δ W C i)
include b

lemma pathClear : Ev (W.PathClear i) := by
  refine b.sit.ev_valid.and (ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_)
  have hr : Near (𝓝 0) (3 * W.ζ i) := by simpa using (Near.const 3).mul b.ζ
  have ht' : Near (𝓝 0) t := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => abs_nonneg _) (ht.mono le_of_lt) hr)
  have hc := b.sit.center.near ht'
  rw [Node.center_zero] at hc
  exact (hc.open envelope_open (b.event b.safeNode)).and
    ((b.sit.center_run.2 t ht').mono fun h =>
      (odeC_good (fun z => sliceNormal (W.met i.origin z.2))).hasDerivAt h)

end Bay

namespace Station
variable (s : Station j n m k p g a d δ W C)
include s

lemma pathClear : Ev (∀ i, W.has i → W.PathClear i) := by
  refine s.packets ?_ (fun _ => Bay.pathClear)
  filter_upwards [s.kitbag] with _ h
  intro i hi c z
  have a := h.tickback z
  refine ⟨?_, ?_⟩
  · rw [a.node hi]
    exact (a.echo i).valid.mpr c.1
  rw [funext (a.center hi), a.ζ hi]
  intro t ht
  have v := c.2 t ht
  simpa [UnitID.shift_origin, envelope, a.met, sp_add] using
    And.intro v.1 (v.2.add_const (tx (Cyl.shift (z * p)) 0))

end Station

def gauge (W : Way) (i : UnitID) : Model := ⟨W.met i.origin, W.node i, 1⟩

/-- Axis-frame property on the infinitesimal packet interval, or
more generally a packet interval short enough for full chart inversion. -/
structure Frame (W : Way) (i : UnitID) : Prop extends W.Sound where
  has : W.has i
  node : (W.node i).Good (W.met i.origin)
  pair (s : ℝ) : |s| ≤ 2 → (W.gauge i).Axis (W.ζ i * s)

lemma PathClear.frame [Uniform.API] {W : Way} {i}
    (c : W.PathClear i) (hi : W.has i) (h : W.Sound)
    (cd : ContDiff ℝ ∞ (W.met i.origin)) :
    W.Frame i := by
  have hp := h.ζ_pos hi
  have hs (t) (ht : |t| < 3 * W.ζ i) :=
    (envelope_open.eventually_mem (c.2 t ht).1).mono fun y hy =>
      And.intro (cd.contDiffAt (x := y)) (h.sliced i.origin hy.le)
  have hd : Uniform.Sleeve (W.gauge i) (3 * W.ζ i) := by
    refine ⟨c.1, fun t ht => ⟨W.center i, ?_, W.center_zero i⟩, hs⟩
    intro u hu
    have h0 : (0 : ℝ) ∈ Ioo (-(3 * W.ζ i)) (3 * W.ζ i) := abs_lt.mp (by simp; positivity)
    have hu' := abs_lt.mpr (ordConnected_Ioo.uIcc_subset h0 (abs_lt.mp ht) hu)
    have hu := (hs u hu').self_of_nhds
    exact ⟨((hu.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).sliceNormal hu.2).comp
      (f := Prod.snd) (u, W.center i u) contDiffAt_snd,
      (c.2 u hu').2.hasDerivWithinAt⟩
  refine ⟨h, hi, ⟨c.1, ?_⟩, fun s hh => Uniform.API.axis hd ?_⟩
  · simpa [center] using hs 0 (by simp; positivity)
  rw [abs_mul, abs_of_pos hp, mul_comm]
  exact mul_lt_mul_of_pos_right (hh.trans_lt (by norm_num)) hp

lemma Station.frames [Uniform.API] (s : Station j n m k p g a d δ W C)
    (sm : Ev (Cyl.IsCd ∞ W.g)) :
    Ev (∀ i, W.has i → W.Frame i) := by
  filter_upwards [s.pathClear, s.sound, s.media, sm] with _ c h m sm i hi
  exact (c i hi).frame hi h (m.smooth sm _)

lemma Bay.frame [Uniform.API] {i} (b : Bay j n m k p g a d δ W C i)
    (sm : Ev (Cyl.IsCd ∞ W.g)) :
    Ev (W.Frame i) :=
  ((b.frames sm).and b.has).mono fun h => h.1 _ h.2

/-! ### Exact coordinate changes -/

def outward (W : Way) (i : UnitID) := W.zoom i ∘ W.chart i
def inward (W : Way) (i : UnitID) := W.loc i ∘ W.blow i
def watch (W : Way) (i : UnitID) := W.zoomTime i ∘ W.stamp i

structure Spin (A : Mat 4 4) : Prop where
  time (x) : (A *ᵥ x) 0 = x 0
  space (x y) : sp (A *ᵥ x) ⬝ᵥ sp (A *ᵥ y) = sp x ⬝ᵥ sp y

namespace Spin

variable {A : Mat 4 4}

lemma of_eta (time : ∀ x, (A *ᵥ x) 0 = x 0)
    (e : pull (eta 4) A = eta 4) :
    Spin A := by
  refine ⟨time, fun x y => ?_⟩
  have h := bil_pull (eta 4) A x y
  rw [e, bil_eta, bil_eta, time, time] at h
  exact add_left_cancel h.symm

variable (h : Spin A)
include h

lemma orthogonal : Aᵀ * A = 1 := by
  suffices pull 1 A = 1 by simpa [pull] using this
  refine bil_ext fun x y => ?_
  have eq (x y : V 4) : bil 1 x y = x 0 * y 0 + sp x ⬝ᵥ sp y := by
    simp [bil, dotProduct, Fin.sum_univ_succ, sp_apply]
  rw [bil_pull, eq, eq, h.time, h.time, h.space]

lemma right (x) : A *ᵥ Aᵀ *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp h.orthogonal, Matrix.one_mulVec]

lemma left (x) : Aᵀ *ᵥ A *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, h.orthogonal, Matrix.one_mulVec]

lemma transpose : Spin Aᵀ :=
  ⟨fun x => by rw [← h.time (Aᵀ *ᵥ x), h.right], fun x y => by rw [← h.space, h.right, h.right]⟩

lemma radius (x) : rad (sp (A *ᵥ x)) = rad (sp x) := by
  rw [rad, h.space];rfl

lemma bound_space (x) : ‖A *ᵥ x‖ ≤ max ‖x 0‖ (rad (sp x)) := by
  rw [← tx_sp (A *ᵥ x), norm_tx, h.time, ← h.radius x]
  exact max_le_max le_rfl (norm_le_rad _)

lemma bound (x) : ‖A *ᵥ x‖ ≤ 1.8 * ‖x‖ := by
  have hs : Real.sqrt (3 : ℕ) ≤ 1.8 := by rw [Real.sqrt_le_iff];norm_num
  refine (h.bound_space x).trans (max_le ?_ ((rad_le _).trans ?_))
  · exact (norm_le_pi_norm x 0).trans
      (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
  · exact mul_le_mul hs (norm_sp_le _) (norm_nonneg _) (by norm_num)

end Spin

lemma jac_shrink (r : ℝ) (x : V 4) :
    jacmat (fun y => r • y) x = r • (1 : Mat 4 4) := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [jacmat_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  change (fderiv ℝ (r • id) x) _ = _
  rw [((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r).fderiv]
  rfl

namespace Frame

variable {W : Way} {i : UnitID} (h : W.Frame i)
include h

lemma pos : 0 < W.ζ i := h.ζ_pos h.has

lemma axis {s} (hs : |s| ≤ 2) :
    (W.node i).Axis (W.met i.origin) (W.ζ i * s) :=
  (h.pair s hs).axis

lemma place_cd {z : V 4} (hz : |z 0| ≤ 2) :
    ContDiffAt ℝ ∞ ((W.node i).place (W.met i.origin)) (W.ζ i • z) := by
  rw [← tx_sp (W.ζ i • z)]
  exact ((h.axis hz).cd_place _).comp _ (contDiffAt_const.prodMk contDiffAt_id)

lemma chart_cd {z : V 4} (hz : |z 0| ≤ 2) :
    ContDiffAt ℝ ∞ (W.chart i) z :=
  (h.place_cd hz).comp z (contDiffAt_id.const_smul _)

lemma outward_cd {z : V 4} (hz : |z 0| ≤ 2) :
    ContDiffAt ℝ ∞ (W.outward i) z :=
  (W.cd_zoom i).contDiffAt.comp z (h.chart_cd hz)

lemma outward_frame {s} (hs : |s| ≤ 2) :
    W.basis i * jacmat (W.outward i) (tx s 0) =
      (W.node i).frame (W.met i.origin) (W.ζ i * s) := by
  let z : V 4 := tx s 0
  have hz : |z 0| ≤ 2 := hs
  have a : jacmat (W.chart i) z = _ :=
    jacmat_comp ((h.place_cd hz).differentiableAt (by simp))
      (f := fun y => W.ζ i • y) (differentiableAt_id.const_smul (W.ζ i))
  rw [outward, jacmat_comp ((W.cd_zoom i).contDiffAt.differentiableAt (by simp))
      ((h.chart_cd hz).differentiableAt (by simp)),
    a, W.jacmat_zoom, jac_shrink, Matrix.mul_smul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    ← mul_assoc, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (h.basis_det h.has)), one_mul, inv_smul_smul₀ h.pos.ne']
  rw [show W.ζ i • z = tx (W.ζ i * s) 0 by simp [z, ← tx_smul]]
  rfl

lemma chart_ortho {s} (hs : |s| ≤ 2) (ht : ‖W.outward i (tx s 0)‖ ≤ 1) :
    pull (W.zoomG i (W.zoom i (W.chart i (tx s 0))))
      (jacmat (W.zoom i ∘ W.chart i) (tx s 0)) = eta 4 := by
  have e : W.chart i (tx s 0) = (W.node i).center (W.met i.origin) (W.ζ i * s) := by
    simp [chart, ← tx_smul]
  change pull (W.zoomG i (W.outward i _)) (jacmat (W.outward i) _) = _
  rw [W.zoomG_in _ ht, ← pull_mul, h.outward_frame hs, outward, Function.comp_apply,
    h.blow_zoom h.has, e]
  exact (h.axis hs).frame_pull

lemma spin : Spin (W.turn i) := by
  have z : |(0 : ℝ)| ≤ 2 := by norm_num
  have k : W.basis i * W.turn i = (W.node i).frame (W.met i.origin) (W.ζ i * 0) := by
    simpa [turn, outward] using h.outward_frame z
  refine Spin.of_eta (fun x => ?_) ?_
  · let y := W.turn i *ᵥ x
    have e : W.basis i *ᵥ tx (y 0) (sp y) =
        (W.node i).frame (W.met i.origin) (W.ζ i * 0) *ᵥ tx (x 0) (sp x) := by
      rw [tx_sp, tx_sp, ← k, ← Matrix.mulVec_mulVec]
    rw [basis, Mesh.basisMatrix_tx, (h.axis z).frame_tx] at e
    have p := congrFun e 0
    apply mul_right_cancel₀ (h.basis_pos h.has).ne'
    simp only [Pi.add_apply, tx_zero, add_zero, Pi.smul_apply, smul_eq_mul, mul_zero,
      Node.center_zero] at p
    exact p
  rw [← h.basis_ortho h.has, ← pull_mul, k, h.basis_ortho h.has]
  simpa [event] using (h.axis z).frame_pull

lemma time {z} : W.outward i z 0 = W.watch i (z 0) := by
  rw [outward, Function.comp_apply, h.zoom_time h.has, W.chart_time];rfl

lemma clock_cd {s} (hs : |s| ≤ 2) : ContDiffAt ℝ ∞ (W.clock i) (W.ζ i * s) :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.comp _
    ((h.axis hs).cd_center.comp _ (contDiffAt_const.prodMk contDiffAt_id))

lemma stamp_cd {s} (hs : |s| ≤ 2) : ContDiffAt ℝ ∞ (W.stamp i) s :=
  (h.clock_cd hs).comp s (contDiffAt_const.mul contDiffAt_id)

lemma watch_cd {s} (hs : |s| ≤ 2) : ContDiffAt ℝ ∞ (W.watch i) s :=
  ((h.stamp_cd hs).sub contDiffAt_const).div_const _

lemma undo {z : V 4} (hz : |z 0| ≤ 2) :
    W.loc i (W.chart i z) = z := by
  have e := (h.axis hz).locate_place
  rw [show W.ζ i * z 0 = (W.ζ i • z) 0 from rfl] at e
  rw [loc, chart, ← tx_sp (W.ζ i • z), e, tx_sp, inv_smul_smul₀ h.pos.ne']

lemma inward_outward {z : V 4} (hz : |z 0| ≤ 2) :
    W.inward i (W.outward i z) = z := by
  simp [inward, outward, h.blow_zoom h.has, h.undo hz]

lemma invert {s} (hs : |s| ≤ 2) {x : V 4} (e : W.watch i s = W.zoomTime i (x 0)) :
    ContDiffAt ℝ ∞ (W.loc i) x ∧ W.chart i (W.loc i x) = x ∧ W.loc i x 0 = s := by
  have ex : x 0 = W.stamp i s := (h.zoomTime_mono h.has).injective e.symm
  have ax := (h.pair s hs).slices.self_of_nhds
  have sl : (W.node i).Slice (W.met i.origin) (x 0) := ex.symm ▸ ax
  refine ⟨?_, ?_, ?_⟩
  · have c := sl.cd_locate (sp x)
    rw [tx_sp] at c
    exact (c.comp x (contDiffAt_const.prodMk contDiffAt_id)).const_smul _
  · rw [chart, loc, smul_inv_smul₀ h.pos.ne']
    simpa using sl.place_locate (sp x)
  · rw [loc, Pi.smul_apply, smul_eq_mul, Node.time_locate, ex, stamp, clock,
      (h.axis hs).proper_stamp, inv_mul_cancel_left₀ h.pos.ne']

lemma inward_zero : W.inward i 0 = 0 := by
  simpa [outward] using h.inward_outward (z := 0) (by simp)

end Frame

/-! ### Convergence to rotations -/

def dial (g : Fabric) (a : UnitID → Node) (i : UnitID) : Mat 4 4 :=
  (baseFrame g a i)⁻¹ * jacmat ((a i).place (gout i.origin g)) 0

namespace Station
variable (s : Station j n m k p g a d δ W C)
include s

lemma order : j + 1000 ≤ m := s.depot.order

lemma one : 1 ≤ m := le_trans (by decide) s.high

lemma one' : 1 ≤ (m : ℕ∞ω) := by exact_mod_cast s.one

lemma price_order : j ≤ m := le_trans (by omega) s.order

lemma price_order' : (j : ℕ∞ω) ≤ m := by exact_mod_cast s.price_order

end Station

namespace Bay
variable {i : UnitID} (b : Bay j n m k p g a d δ W C i)
include b

lemma place :
    TendsCAt m uf (fun _ => (W.node i).place (W.met i.origin))
      ((a i).place (gout i.origin g)) 0 := by
  have c := (contDiff_apply ℝ ℝ (0 : Fin 4) (n := (m : ℕ∞ω))).contDiffAt
    (x := 0) |>.tendsCAt (l := uf)
  have v := c.andThen b.sit.center
  have sp := contDiff_sp (n := 3) (m := (m : ℕ∞ω)) |>.contDiffAt (x := 0) |>.tendsCAt (l := uf)
  exact v.add (((c.andThen b.sit.mat).prodMk sp).post
    (contDiffAt_const.tx (contDiffAt_fst.matrix_mulVec contDiffAt_snd)))

lemma ζ_pos : Ev (0 < W.ζ i) :=
  (b.sound.and b.has).mono fun h => h.1.ζ_pos h.2

lemma outwardC (z) :
    TendsCAt m uf (fun _ => W.outward i) (fun y => dial g a i *ᵥ y) z := by
  have t := tends_difference b.one b.place (.const 0) b.ζ b.ζ_pos z
  refine (((tendsCAt_const b.basis_inv).prodMk t).post
    (contDiffAt_fst.matrix_mulVec contDiffAt_snd)).congr ?_ ?_
  · exact .of_forall fun y => by simp [Matrix.mulVec_smul, outward, chart, zoom, event]
  · exact .of_forall fun y => by simp only [dial, ← Matrix.mulVec_mulVec, jacmat_mulVec]

lemma turn : Near (𝓝 (dial g a i)) (W.turn i) := by
  have h := ((b.outwardC 0).tendsto_fderiv b.one').comp
    (tendsto_id.prodMk tendsto_const_nhds)
  have e : fderiv ℝ (fun y => dial g a i *ᵥ y) 0 = matCL 4 4 (dial g a i) :=
    (matCL 4 4 (dial g a i)).fderiv
  rw [e] at h
  rw [← (matCL 4 4).symm_apply_apply (dial g a i)]
  exact ((matCL 4 4).symm.continuous.tendsto _).comp h

variable (fr : Ev (W.Frame i))
include fr

lemma spin : Spin (dial g a i) := by
  have t (x) : Near (𝓝 (dial g a i *ᵥ x)) (W.turn i *ᵥ x) :=
    b.turn.tendsto.matrix_mulVec tendsto_const_nhds
  have s (x) := ((t x).map continuous_sp.continuousAt).tendsto
  exact ⟨fun x => ((t x).apply 0).eq_of_const (fr.mono fun f => f.spin.time x),
    fun x y => Near.eq_of_const ((s x).dotProduct (s y)) (fr.mono fun f => f.spin.space x y)⟩

lemma watchC (t : ℝ) :
    TendsCAt m uf (fun _ => W.watch i) id t := by
  refine ((((contDiffAt_id.tx contDiffAt_const).tendsCAt.andThen
    (b.outwardC (tx t 0))).post (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt)).congr ?_ ?_
  · exact (tendsto_fst.eventually fr).mono fun _ f => f.time
  · exact .of_forall fun _ => (b.spin fr).time _

lemma inwardC {x : V 4} (hx : |x 0| < 2) :
    TendsCAt m uf (fun _ => W.inward i) (fun y => (dial g a i)ᵀ *ᵥ y) x := by
  have d := b.spin fr
  let z := (dial g a i)ᵀ *ᵥ x
  rw [← d.right x]
  refine (b.outwardC z).inverse b.one' ?_ ?_ (.of_forall d.left)
  · have e : fderiv ℝ (fun y => dial g a i *ᵥ y) z = matCL 4 4 (dial g a i) :=
      (matCL 4 4 (dial g a i)).fderiv
    rw [e]
    have inj : Function.Injective (matCL 4 4 (dial g a i)) :=
      Function.LeftInverse.injective d.left
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj)), rfl⟩
  · have h : ∀ᶠ y in 𝓝 z, |y 0| ≤ 2 :=
      (continuous_apply _).abs.continuousAt.eventually
        (ge_mem_nhds (by simpa [z, d.transpose.time]))
    exact (fr.prod_mk h).mono fun _ v => v.1.inward_outward v.2

end Bay

/-! ### Errors on fixed balls -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Frost (j : ℕ) (r : ℝ) (f : E → F) : Prop :=
  ∀ x, ‖x‖ ≤ r →
    jnorm j f x ≤ Weather.dust j ∧ ‖fderiv ℝ f x‖ < 0.00001 ∧ DifferentiableAt ℝ f x

lemma Frost.dust {f : E → F} {r} (h : Frost j r f)
    {x} (hx : ‖x‖ ≤ r) (hc : ContDiffAt ℝ ∞ f x) :
    Weather.Dust j f x := ⟨hc, (h _ hx).1⟩

lemma Frost.bound {f : E → F} {r} (h : Frost j r f)
    (hz : f 0 = 0) {x} (hx : ‖x‖ ≤ r) :
    ‖f x‖ ≤ 0.00001 * ‖x‖ := by
  have c : Convex ℝ {x : E | ‖x‖ ≤ r} := by
    simpa [Metric.closedBall] using (convex_closedBall (0 : E) r)
  have h0 : ‖(0 : E)‖ ≤ r := by simpa using (norm_nonneg x).trans hx
  simpa [hz] using c.norm_image_sub_le_of_norm_fderiv_le (fun _ h' => (h _ h').2.2)
    (fun _ h' => (h _ h').2.1.le) h0 hx

lemma dust_positive (j) : 0 < Weather.dust j := by
  unfold Weather.dust; positivity

lemma clean {f : Hy (E → F)} {x} {y : Hy E} (hy : Near (𝓝 x) y)
    (h : TendsCAt j uf @f 0 x) :
    Ev (jnorm j f y ≤ Weather.dust j) :=
  (h.nearJet hy).jnorm.ev (ge_mem_nhds (by simpa [jnorm_zero_fun] using dust_positive j))

lemma Station.frost [ProperSpace E] (s : Station j n m k p g a d δ W C)
    {r} {f : Hy (E → F)}
    (hf : ∀ x, ‖x‖ ≤ r → TendsCAt m uf @f 0 x) :
    Ev (Frost j r f) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨x, hx, hx'⟩ := compact_near_norm hy
  have h := hf x hx
  refine (clean hx' (h.of_le s.price_order')).and (Ev.and ?_ ?_)
  · exact ((h.tendsto_fderiv s.one').comp hx'.index_pair).norm.eventually
      (gt_mem_nhds (by simp;norm_num))
  · exact ((h.of_le s.one').ev_contDiffAt hx' (by simp)).mono
      fun h => h.differentiableAt (by simp)

end

def Laid (W : Way) (j : ℕ) (i : UnitID) : Prop :=
  Frost j 2 (fun z => W.outward i z - W.turn i *ᵥ z) ∧
  Frost j 1.2 (fun x => W.inward i x - (W.turn i)ᵀ *ᵥ x) ∧
  Frost j 2 (fun s => W.watch i s - s)

lemma Bay.laid {i} (b : Bay j n m k p g a d δ W C i)
    (fr : Ev (W.Frame i)) :
    Ev (W.Laid j i) := by
  refine (b.frost ?_).and ((b.frost ?_).and (b.frost ?_))
  · intro z _
    simpa [Pi.zero_def] using (b.outwardC z).sub
      (((tendsCAt_const b.turn).prodMk tendsCAt_id).post
        (contDiffAt_fst.matrix_mulVec contDiffAt_snd))
  · intro x hx
    have ht : |x 0| < 2 := ((norm_le_pi_norm x 0).trans hx).trans_lt (by norm_num)
    simpa [Pi.zero_def] using (b.inwardC fr ht).sub
      (((tendsCAt_const b.turn.tendsto.matrix_transpose).prodMk tendsCAt_id).post
        (contDiffAt_fst.matrix_mulVec contDiffAt_snd))
  · intro t _
    simpa [Pi.zero_def] using (b.watchC fr t).sub tendsCAt_id

structure Grid (W : Way) (j : ℕ) (i : UnitID) : Prop extends W.Frame i where
  laid : W.Laid j i

lemma Station.grid [Uniform.API] (s : Station j n m k p g a d δ W C)
    (sm : Ev (Cyl.IsCd ∞ W.g)) :
    Ev (∀ i, W.has i → W.Grid j i) := by
  suffices h : Ev (∀ i, W.has i → W.Laid j i) from
    ((s.frames sm).and h).mono fun h i hi => ⟨h.1 i hi, h.2 i hi⟩
  refine s.packets ?_ (fun i b => b.laid (b.frame sm))
  filter_upwards [s.kitbag] with _ h
  intro i hi c z
  have t := h.tickback z
  simp only [Laid, outward, inward, watch, t.turn hi, Function.comp_apply, t.chart hi,
    t.zoom hi, t.blow hi, t.loc hi, t.stamp hi, t.zoomTime hi]
  exact c

namespace Grid

variable {W : Way} {i : UnitID} (h : W.Grid j i)
include h

lemma outF : Frost j 2 (fun z => W.outward i z - W.turn i *ᵥ z) := h.laid.1

lemma inF : Frost j 1.2 (fun x => W.inward i x - (W.turn i)ᵀ *ᵥ x) := h.laid.2.1

lemma rateF : Frost j 2 (fun s => W.watch i s - s) := h.laid.2.2

lemma stamp_err {s} (hs : |s| ≤ 2) :
    |W.zoomTime i (W.stamp i s) - s| ≤ 0.00001 * |s| :=
  h.rateF.bound (by simp [watch]) hs

lemma stamp_rate {s} (hs : |s| ≤ 2) :
    deriv (W.stamp i) s ∈ Ioo (0.99999 * W.span i) (1.00001 * W.span i) := by
  have h1 : HasDerivAt (fun t => W.watch i t - t)
      (deriv (W.stamp i) s / W.span i - 1) s :=
    ((((h.stamp_cd hs).differentiableAt (by simp)).hasDerivAt.sub_const (W.time i)).div_const
      _).sub (hasDerivAt_id s)
  have d : |deriv (fun t => W.watch i t - t) s| < 0.00001 := by
    refine lt_of_le_of_lt ?_ (h.rateF s hs).2.1
    simpa only [deriv, norm_one, mul_one, Real.norm_eq_abs] using
      (fderiv ℝ (fun t => W.watch i t - t) s).le_opNorm 1
  rw [h1.deriv, abs_lt] at d
  exact ⟨(lt_div_iff₀ (h.span_pos h.has)).mp (by linarith only [d.1]),
    (div_lt_iff₀ (h.span_pos h.has)).mp (by linarith only [d.2])⟩

lemma stamp_mono : StrictMonoOn (W.stamp i) (Icc (-2) 2) :=
  strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun _ hs => (h.stamp_cd (abs_le.mpr hs)).continuousAt.continuousWithinAt)
    (fun x hs => lt_trans (mul_pos (by norm_num) (h.span_pos h.has))
      (h.stamp_rate (abs_le.mpr (interior_subset hs : x ∈ Icc (-2) 2))).1)

lemma loc {x : V 4} (hx : |W.zoomTime i (x 0)| ≤ 1.2) :
    ContDiffAt ℝ ∞ (W.loc i) x ∧ W.chart i (W.loc i x) = x ∧
    |W.loc i x 0 - W.zoomTime i (x 0)| ≤ 0.00002 * |W.zoomTime i (x 0)| := by
  have c : ContinuousOn (W.watch i) (Icc (-2) 2) :=
    fun _ hs => (h.watch_cd (abs_le.mpr hs)).continuousAt.continuousWithinAt
  have err (s) (hs : |s| ≤ 2) : |W.watch i s - s| ≤ 0.00001 * |s| := h.stamp_err hs
  have v : W.zoomTime i (x 0) ∈ Icc (W.watch i (-2)) (W.watch i 2) := by
    have l := (abs_le.mp (err (-2) (by norm_num))).2
    have r := (abs_le.mp (err 2 (by norm_num))).1
    norm_num at l r
    exact ⟨(le_trans (by linarith only [l]) (abs_le.mp hx).1),
      (abs_le.mp hx).2.trans (by linarith only [r])⟩
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc (by norm_num) c v
  obtain ⟨h₁, h₂, h₃⟩ := h.invert (abs_le.mpr hs) e
  refine ⟨h₁, h₂, ?_⟩
  rw [h₃, ← e]
  have he := err s (abs_le.mpr hs)
  rw [abs_sub_comm] at he
  linarith only [he, abs_sub_abs_le_abs_sub s (W.watch i s), abs_nonneg (W.watch i s)]

lemma chart_dist {z} (hz : ‖z‖ ≤ 1.2) :
    ‖W.outward i z - W.turn i *ᵥ z‖ ≤ 0.01 * ‖z‖ :=
  (h.outF.bound (by simp [outward]) (hz.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

lemma loc_dist {x} (hx : ‖W.zoom i x‖ ≤ 1.2) :
    ‖W.loc i x - (W.turn i)ᵀ *ᵥ W.zoom i x‖ ≤ 0.01 * ‖W.zoom i x‖ := by
  have a := h.inF.bound (by simp [h.inward_zero]) hx
  simp only [inward, Function.comp_apply, h.blow_zoom h.has] at a
  exact a.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

lemma ortho {s} (hs : |s| ≤ 0.6) :
    pull (W.zoomG i (W.zoom i (W.chart i (tx s 0))))
      (jacmat (W.zoom i ∘ W.chart i) (tx s 0)) = eta 4 := by
  have t : ‖tx s (0 : V 3)‖ ≤ 0.6 := by simpa [norm_tx] using hs
  have a : ‖W.turn i *ᵥ tx s 0‖ ≤ 0.6 :=
    (h.spin.bound_space _).trans (by simpa using hs)
  have e := h.chart_dist (t.trans (by norm_num))
  exact h.chart_ortho (hs.trans (by norm_num)) (by
    linarith only [e, t, a, norm_sub_norm_le (W.outward i (tx s 0)) (W.turn i *ᵥ tx s 0)])

lemma chart_bound {z} (hz : ‖z‖ ≤ 1.2) : ‖W.outward i z‖ ≤ 2 * ‖z‖ := by
  linarith only [h.spin.bound z, (norm_sub_norm_le ..).trans (h.chart_dist hz), norm_nonneg z]

lemma loc_bound {x} (hx : ‖W.zoom i x‖ ≤ 1.2) : ‖W.loc i x‖ ≤ 2 * ‖W.zoom i x‖ := by
  linarith only [h.spin.transpose.bound (W.zoom i x),
    (norm_sub_norm_le ..).trans (h.loc_dist hx), norm_nonneg (W.zoom i x)]

end Grid

namespace Sound

variable {W : Way} {i : UnitID} {l : Label} (h : W.Sound)
include h

lemma small (hi : W.has i) {c : ℝ} (hc : 0 < c) (hl : W.size i l < c ^ 2) :
    |l.1 / W.ζ i| < c * tw ∧ rad l.2 < c * W.w i := by
  unfold size at hl
  constructor
  · rw [← div_lt_iff₀ tw_pos, ← abs_of_pos tw_pos, ← abs_div]
    apply lt_of_pow_lt_pow_left₀ 2 hc.le
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_lt hl
  · rw [← div_lt_iff₀ (h.w_pos hi)]
    exact lt_of_pow_lt_pow_left₀ 2 hc.le ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hl)

lemma labeled (hi : W.has i) (hl : l ∈ W.labels i) :
    |l.1 / W.ζ i| < 4 * tw ∧ rad l.2 < 4 * W.w i :=
  h.small hi (by norm_num) (lt_of_lt_of_eq (show W.size i l < 16 from hl) (by norm_num))

lemma small_twenty (hi : W.has i) (hl : W.size i l ≤ 20) :
    |l.1 / W.ζ i| < 5 * tw ∧ rad l.2 < 5 * W.w i :=
  h.small hi (by norm_num) (hl.trans_lt (by norm_num))

lemma narrow (hi : W.has i) (hl : W.size i l ≤ 20) :
    |l.1 / W.ζ i| ≤ 2 ∧ rad l.2 < 1 := by
  obtain ⟨r, s⟩ := h.small_twenty hi hl
  exact ⟨r.le.trans (by norm_num [tw, L]),
    (s.trans (mul_lt_mul_of_pos_left (h.w_small hi) (by norm_num))).trans (by norm_num [tw, L])⟩

end Sound

lemma size_twenty {W : Way} {i l} (hl : l ∈ W.labels i) : W.size i l ≤ 20 :=
  (size_le hl).trans (by norm_num)

lemma Grid.clock_zoom {W : Way} {i l} (h : W.Grid j i) (hl : l ∈ W.labels i) :
    |W.zoomTime i (W.clock i l.1)| < 5 * tw := by
  have e := h.stamp_err (h.narrow h.has (size_twenty hl)).1
  rw [stamp, mul_div_cancel₀ _ h.pos.ne'] at e
  linarith only [e, (h.labeled h.has hl).1,
    abs_sub_abs_le_abs_sub (W.zoomTime i (W.clock i l.1)) (l.1 / W.ζ i), tw_pos]

lemma Station.foot [Uniform.API] (s : Station j n m k p g a d δ W C)
    (sm : Ev (Cyl.IsCd ∞ W.g)) : Ev W.Foot := by
  filter_upwards [s.sound, sm, s.media, s.grid sm] with _ h sm m gs
  let g : ∀ {i}, W.has i → W.Grid j i := fun {i} => gs i
  exact {
    toSound := h
    cd := sm
    met_cd := m.smooth sm
    node_good := fun hi => (g hi).node
    axis := fun hi => (g hi).axis
    turn_orth := fun hi => (g hi).spin.orthogonal
    turn_time := fun hi => (g hi).spin.time
    stamp_cd := fun hi => (g hi).stamp_cd
    stamp_rate := fun hi => (g hi).stamp_rate
    stamp_mono := fun hi => (g hi).stamp_mono
    stamp_err := fun hi => (g hi).stamp_err
    chart_cd := fun hi => (g hi).chart_cd
    chart_ortho := fun hi => (g hi).ortho
    loc_chart := fun hi => (g hi).undo
    loc_cd := fun hi _ hx => ((g hi).loc hx).1
    chart_loc := fun hi _ hx => ((g hi).loc hx).2.1
    loc_time_err := fun hi _ hx => ((g hi).loc hx).2.2
    chart_dist := fun hi => (g hi).chart_dist
    loc_dist := fun hi => (g hi).loc_dist
    chart_bound := fun hi => (g hi).chart_bound
    loc_bound := fun hi => (g hi).loc_bound
    label_time := fun hi _ hl => (h.labeled hi hl).1
    label_dir := fun hi _ hl => (h.labeled hi hl).2
    clock_cd := fun hi _ hl => by
      have d := (g hi).clock_cd (h.narrow hi (size_twenty hl)).1
      rwa [mul_div_cancel₀ _ (g hi).pos.ne'] at d
    clock_zoom := fun hi => (g hi).clock_zoom
  }

/-! ### The normalized metric -/

def grain (W : Way) (i : UnitID) (x : V 4) :=
  (W.w i)⁻¹ • (pull (W.met i.origin (W.blow i x)) (W.basis i) - eta 4)

def chalk (W : Way) (i : UnitID) (x : V 4) :=
  (W.w i)⁻¹ • (W.zoomG i x - eta 4)

lemma Bay.grainC {i} (b : Bay j n m k p g a d δ W C i) (x) :
    TendsCAt m uf (fun _ => W.grain i) 0 x := by
  have e := ((tendsCAt_const (n := (m : ℕ∞ω)) (x := x) b.basis).prodMk tendsCAt_id).post
    (contDiffAt_fst.matrix_mulVec contDiffAt_snd)
  have l := e.andThen
    (tends_difference b.one (b.converges i.origin _) b.port b.ζ b.ζ_pos _)
  have c := (((tendsCAt_const b.w).smul l).prodMk (tendsCAt_const b.basis)).post
    (contDiffAt_fst.pull contDiffAt_snd)
  refine c.congr ?_ (.of_forall fun _ => by simp [pull])
  filter_upwards [tendsto_fst.eventually (b.sound.and b.has)] with ⟨_, y⟩ h
  change pull (W.w i • (W.ζ i)⁻¹ •
    (W.met _ (W.blow i y) - W.met _ (W.event i))) (W.basis i) = W.grain i y
  rw [grain, ← h.1.basis_ortho h.2, smul_smul, Way.ζ, sq, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (h.1.w_pos h.2).ne', one_mul]
  simp only [pull, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]

lemma finite_standard {α : Type} {s : Finset α} {x : Hy α} (h : Ev (x ∈ s)) :
    ∃ y : α, Ev (x = y) := by
  by_contra! hn
  have ne : Ev (∀ y ∈ s, x ≠ y) :=
    (eventually_all_finset _).mpr fun y _ => ev_not.mpr (hn y)
  exact ev_const.mp ((ne.and h).mono fun h => h.1 _ h.2 rfl)

namespace Station
variable (s : Station j n m k p g a d δ W C)
include s

lemma recenter {i : Hy UnitID} (hi : Ev (W.has i)) :
    ∃ r : UnitID, Bay j n m k p g a d δ W C r ∧
      ∃ z : Hy ℤ, Ev (r.shift (z * p) = i) := by
  let z : Hy ℤ := i.epoch p
  have hp := s.period_pos
  have h : Ev (W.has (i.reduce p) ∧ i.reduce p ∈ UnitID.roster n p) := by
    filter_upwards [hi, s.kitbag] with _ hi h
    have hr := ((h.tickback z).has (i.reduce p)).mp (by rw [UnitID.shift_reduce]; exact hi)
    exact ⟨hr, UnitID.mem_roster.mpr ⟨h.roster hr, i.reduce_home hp⟩⟩
  obtain ⟨r, e⟩ := finite_standard h.right
  exact ⟨r, s.bay ((e.and h.left).mono fun h => h.1 ▸ h.2), z,
    e.mono fun e => by rw [← e, UnitID.shift_reduce]⟩

variable {i : Hy UnitID}

lemma thin (hi : Ev (W.has i)) : Near (𝓝 0) (W.w i) := by
  obtain ⟨r, b, z, e⟩ := s.recenter hi
  apply b.w.congr
  filter_upwards [e, b.has, s.kitbag] with _ e br h
  rw [← e, (h.tickback z).w br]

lemma grainC (hi : Ev (W.has i)) (x) :
    TendsCAt m uf (fun _ => W.grain i) 0 x := by
  obtain ⟨r, b, z, e⟩ := s.recenter hi
  refine (b.grainC x).congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually ((s.kitbag.and b.has).and e)]
    with ⟨_, y⟩ ⟨⟨h, br⟩, e⟩
  have t := h.tickback z
  simp only [grain, ← e, t.blow br, t.w br, t.basis br, t.met, UnitID.shift_origin]

lemma chalkC (hi : Ev (W.has i)) {x} (hx : ‖x‖ < 1) :
    TendsCAt m uf (fun _ => W.chalk i) 0 x := by
  refine (s.grainC hi x).congr ?_ .rfl
  filter_upwards [(tendsto_snd.norm).eventually (ge_mem_nhds hx)] with ⟨_, y⟩ hy
  simp [chalk, W.zoomG_in _ hy, grain]

lemma fine (hi : Ev (W.has i)) :
    Ev (Frost j 1 (W.grain i)) :=
  s.frost (fun x _ => s.grainC hi x)

end Station

/-! ### Small-error bounds; inserting zoom fan convergence -/

lemma near_circle {q : Hy Pnt} (hq : Ev (q ∈ circle)) :
    ∃ p : Pnt, Uniform.Band 0.025 p ∧ Near (𝓝 p) q := by
  have h : Ev (‖q‖ ≤ 1 ∧ ‖q.t‖ ≤ 0.025 ∧ ‖q.r‖ ≤ 0.025 ∧ rad q.u = 1) := by
    filter_upwards [hq] with _ hq
    obtain ⟨⟨l, -⟩, r⟩ := hq
    unfold L at l
    have t : |q.t| ≤ 0.025 := by linarith only [l, abs_nonneg q.r]
    have s : |q.r| ≤ 0.025 := by linarith only [l, abs_nonneg q.t]
    rw [Prod.norm_def, Prod.norm_def]
    exact ⟨max_le (t.trans (by norm_num)) (max_le (s.trans (by norm_num))
      ((norm_le_rad _).trans r.le)), t, s, r⟩
  obtain ⟨p, -, hp⟩ := compact_near_norm h.left
  have hn := (hp.snd.snd.map continuous_rad.continuousAt).eq_of_const h.right.right.right
  exact ⟨p, ⟨hp.fst.norm.le (.const _) h.right.left,
    hp.snd.fst.norm.le (.const _) h.right.right.left,
    rad_pos_iff.mp (hn.symm ▸ zero_lt_one)⟩, hp⟩

lemma cone_dust {i : Hy UnitID} {R}
    (h : Uniform.Cone (W.zoomModel i) (W.w i) j R) :
    Ev (∀ q ∈ circle, Weather.Dust j (W.zoomModel i).fan.phaseRem q) := by
  refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
  obtain ⟨p, b, hp⟩ := near_circle hq
  filter_upwards [clean hp (h.phaseRem p b), h.ready, hq] with _ c r hq
  exact ⟨((r (15 * L) (by norm_num [L])).here hq.1).cd_rem, c⟩

lemma metric_dust {W : Way} {i} (hm : ContDiff ℝ ∞ (W.met i.origin))
    (h : Frost j 1 (W.grain i)) {x} (hx : ‖x‖ < 1) :
    Weather.Dust j (W.chalk i) x := by
  have c : ContDiffAt ℝ ∞ (W.grain i) x :=
    (((hm.comp (W.cd_blow i)).contDiffAt.pull contDiffAt_const).sub contDiffAt_const).const_smul _
  have e : W.chalk i =ᶠ[𝓝 x] W.grain i :=
    (continuousAt_id.norm.eventually (ge_mem_nhds hx)).mono fun y hy => by
      change ‖y‖ ≤ 1 at hy
      rw [chalk, grain, W.zoomG_in _ hy]
  exact ⟨c.congr_of_eventuallyEq e, (jnorm_congr e).le.trans (h _ hx.le).1⟩

lemma Grid.clear {W : Way} {i} (h : W.Grid j i)
    (hm : ContDiff ℝ ∞ (W.met i.origin)) (hw : W.w i ≤ Weather.dust j)
    (f : Frost j 1 (W.grain i))
    (c : ∀ q ∈ circle, Weather.Dust j (W.zoomModel i).fan.phaseRem q) :
    Weather.Clear W j i where
  narrow := hw
  metric := metric_dust hm f
  chart {_} hz :=
    let h2 := hz.trans (by norm_num : (0.6 : ℝ) ≤ 2)
    h.outF.dust h2
      ((h.outward_cd ((norm_le_pi_norm ..).trans h2)).sub
        (contDiffAt_const.matrix_mulVec contDiffAt_id))
  loc {x} hx := by
    have h2 : ‖x‖ ≤ 1.2 := hx.trans (by norm_num)
    have ht : |W.zoomTime i ((W.blow i x) 0)| ≤ 1.2 := by
      rw [W.blow_time, h.zoom_blowTime h.has]
      exact (norm_le_pi_norm ..).trans h2
    exact h.inF.dust h2 (((h.loc ht).1.comp _ (W.cd_blow i).contDiffAt).sub
      (contDiffAt_const.matrix_mulVec contDiffAt_id))
  stamp ht := h.rateF.dust (ht.trans (by norm_num))
    ((h.watch_cd (ht.trans (by norm_num))).sub contDiffAt_id)
  phase := c _

lemma Station.cleanTile [Uniform.API] (s : Station j n m k p g a d δ W C)
    (sm : Ev (Cyl.IsCd ∞ W.g)) {i : Hy UnitID} (hi : Ev (W.has i))
    (flat : Uniform.Flat (W.zoomModel i) (W.w i) (j + 20)) :
    Ev (Weather.Clear W j i) := by
  obtain ⟨_, h⟩ := Uniform.API.near_flat flat
  have hd := (s.thin hi).ev (ge_mem_nhds (dust_positive j))
  filter_upwards [s.grid sm, s.foot sm, hi, hd, s.fine hi, cone_dust h] with _ g h hi hd fine cone
  exact (g i hi).clear (h.met_cd _) hd fine cone

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Way.makeLongAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way
