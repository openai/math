module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksSeamEntry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.SeamHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Fleet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Rank
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Constraint

/-!
# Delivery of paired caps

PRS I.D. Here we apply pacing, get exact solutions, verify cap
hypotheses to boost their regularity, and package the result.
The pacing model and modes are verified in Trial and Rank.

* On slow paths the trial constructions are already well-defined
  and geometrically controlled.
* On exact paths with early asymptotics and a late plateau on
  the path variables, we recover these behaviors for the trial
  fields throughout our domain. In particular we export exponential
  convergence at the early end. For this we use `Base.history`:
  compare the path to stationarity, with some exponential confidence
  remaining after paying for locality; use exactly the secant estimates
  developed for trials.
* We use Finish for the bootstrap. We propagate the balances from
  the seam and check the tracking specs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open scoped FilterAll RealArith

open Ultra

open Sphere Pace Sphere.Adia Finish
open scoped FastInstances.Normed Swift

/-! ## Exactness at the seam -/

namespace Cord
variable {d : Deck} {D : ℝ} {b c : Cord d D} {n : ℕ}

namespace Flows
variable (g : b.Flows n)
include g

lemma traces : Traces b.pulse (n+3) := by
  constructor
  · simpa only [pulse_q_seam] using g.port.q
  · simpa only [pulse_k_seam] using g.port.k
  · simpa only [pulse_R_seam] using g.port.R
  · simpa only [pulse_l_seam] using g.port.l
  · simpa only [pulse_P_seam] using g.port.P
  · change BoundedJet _ (fun x : ℝ × ℝ => b.drift.gas ((x.1, 0), x.2))
    simpa only [g.gas_seam, Prod.mk.eta] using g.port.gas

lemma match_port (h : c.Flows n) {s} (m : b.port.Match c.port s) :
    Match b.pulse c.pulse s := by
  constructor
  · simpa only [pulse_q_seam] using m.q
  · simpa only [pulse_R_seam] using m.R
  · simpa only [pulse_k_seam, pulse_q_seam] using m.k
  · simpa only [pulse_l_seam, pulse_q_seam, pulse_P_seam] using m.l
  · intro z hz
    rw [pulse_q_seam, g.pulse_feed _ _ hz,
      h.pulse_feed _ _ (div_pos (mul_pos (by norm_num) (g.port.pos s)) hz)]
    exact m.feed z hz

omit g in
lemma along_trace {v : ℝ × ℝ → ℝ} {s : ℝ} {w : ℝ → ℝ} {a : ℝ}
    (hv : DifferentiableAt ℝ v (s, 0)) (e : ∀ t, v (t, 0) = w t)
    (hw : HasDerivAt w a s) :
    b.pulse.K v (s, 0) = a + b.port.q s * Pulse.dy v (s, 0) := by
  have h := hv.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const _ (0:ℝ)))
  simp only [Function.comp_def, e] at h
  rw [Pulse.K, pulse_q_seam, show (1, b.port.q s) = (1, 0) + b.port.q s • ((0, 1) : ℝ × ℝ)
    from Prod.ext (by simp) (by simp), map_add, map_smul, h.unique hw]
  rfl

lemma balances (s) (hn : (n : ℕ∞ω) ≠ 0)
    (r : b.pulse.Regular n (s, 0)) (a : b.pulse.Along 1 (s, 0)) :
    b.pulse.Balances 1 (s, 0) := by
  constructor
  · rw [along_trace (r.cd_R.differentiableAt hn) b.pulse_R_seam (g.port.dR s),
      a.dy_R, pulse_l_seam, pulse_R_seam, pulse_P_seam]
    ring
  · rw [along_trace (r.cd_l.differentiableAt hn) b.pulse_l_seam (g.port.dl s),
      a.dy_l, pulse_l_seam, pulse_k_seam, g.seam_D, pulse_A_seam, g.seam_C, sub_add_cancel]
    rfl
  · rw [along_trace (r.cd_P.differentiableAt hn) b.pulse_P_seam (g.port.dP s),
      a.dy_P, pulse_k_seam, pulse_P_seam, g.seam_U, pulse_A_seam, g.seam_C, Port.B, sub_add_cancel]

end Flows

lemma Spun.ky (g : b.Spun n) (z : b.bulk = b.output) {s y}
    (h : b.x s y ∈ d.J) :
    b.pot.ky (s, y) = -2 + 3*b.pulse.A (s, y) + 3*b.pulse.C (s, y) := by
  change b.χ s (b.x s y) / _ = _
  have e := g.output_shear s ⟨_, h⟩
  simp only at e
  rw [χ_mem _ _ h, z, e, g.renew_x, mul_div_cancel_left₀ _ (g.pos s).ne']

end Cord

/-! ## High regularity and exact solution -/

namespace Boat
variable (B : Boat)

def J := Ioo (-B.L) B.c

lemma zero_J : 0 ∈ B.J :=
  ⟨by rarith [B.deep], B.c_pos⟩

lemma in_closed {t} (ht : t ∈ B.J) : t ∈ Icc (-B.L) B.c :=
  ⟨ht.1.le, ht.2.le⟩

lemma order_ne : (B.n : ℕ∞ω) ≠ 0 := by
  have h := B.trip.order
  exact_mod_cast (by omega : B.n ≠ 0)

end Boat

namespace Stern
variable (B : Stern)

def cap (p : B.Path) : Cap where
  p := (B.cord p).pulse
  v := (B.cord p).pot
  H s := -(B.cord p).h s
  lo := -B.L
  hi := B.c

def first := B.S (-1)
def last := B.S 1

lemma first_strong : B.first.Strong (B.n+2) := B.endpoint _ (.inl rfl)
lemma last_strong : B.last.Strong (B.n+2) := B.endpoint _ (.inr rfl)

lemma chart {a} (ha : a ∈ span) {y} (hy : y ∈ B.J) :
    y ∈ (B.S a).chart := (B.room_at ha).chart hy.2.le

lemma deck_mem {a} (ha : a ∈ span) {y} (hy : y ∈ B.J) :
    (B.S a).x y ∈ B.deck.J := (B.room_at ha).x_mem (B.in_closed hy)

/-- Ordinary specs on the paced solution, enough for a regular exact solution. -/
structure Launched (p : B.Path) (pace : ℝ) : Prop where
  pos : 0 < pace
  runs : B.model.Runs pace p
  spin : (B.cord p).Spun B.n
  geo : B.Geo p
  coincide : ∃ r, Cord.Coincide B.n (B.cord p) (B.camp 1) r
  empty : B.inner = false → ∀ s, (p s).1 = -1 → ∀ z, 0 < z → (B.cord p).port.feed (s, z) = 0

lemma launch [Fleet.API] {p : Hy B.Path} {pace : Hy ℝ}
    (hp : B.scene.good p) (pos : Ev (0 < pace)) (run : Ev (B.model.Runs pace p)) :
    Ev (B.Launched p pace) := by
  refine filter_all _ => ⟨¡pos, ¡run, ¡(B.spun hp), ¡(B.geo hp), ¡?late, ¡?vac⟩
  case vac =>
    exact ev_imp.mpr fun e => B.works.empty (ev_const.mp e) _ _ hp
  case late =>
    filter_upwards [run, B.coincide hp (B.base.still_mark last_span 0).good] with _ runs e
    obtain ⟨r, hr⟩ := eventually_atTop.mp runs.late
    exact ⟨r, e r hr⟩

namespace Launched
variable {B} {p : B.Path} {pace : ℝ} (g : B.Launched p pace)
include g

lemma output : (B.cord p).bulk = (B.cord p).output := by
  funext s
  rcases B with ⟨B, i⟩
  have e := sub_eq_zero.mp (congrFun g.runs.zero s)
  cases i with
  | false => exact congrArg Prod.fst e
  | true => exact congrArg Prod.snd e

/-- Exact plateau in EF. The shear is bounded on the deck. -/
lemma late [Fleet.API] :
    ∀ᶠ s in atTop, ∀ y ∈ B.J, (B.cord p).pulse.Same B.last.r.pulse (s, y) (s, y) := by
  obtain ⟨r, e⟩ := g.coincide
  filter_upwards [Cord.eventually_future B.deck B.D_pos r] with s future
  intro y hy
  have f := future _ (B.deck_mem last_span hy)
  have hh : (B.cord p).h s = (B.S 1).h := (e.height f.now).trans (B.camp_h last_span s)
  have x : (B.cord p).x s y = (B.S 1).x y := by rw [Cord.x, hh]; rfl
  have q : (B.cord p).pulse.q (s, y) = B.last.r.q y := by
    change (B.cord p).q s ((B.cord p).x s y) = _
    rw [x, e.q f, B.camp_q last_span s f.mem, Shore.y_x]
    rfl
  have k : (B.cord p).pulse.k (s, y) = B.last.r.k y := by
    change (B.cord p).k s ((B.cord p).x s y) = _
    rw [x, e.k f, B.camp_k last_span s f.mem, Shore.y_x]
    rfl
  have t : (B.cord p).triple s y = B.last.triple y := by
    rw [Cord.triple, x, e.roll f, B.camp_roll last_span s f.mem, Shore.y_x]
    rfl
  refine ⟨q, k, congrArg Prod.fst t, congrArg (fun a => a.2.1) t,
    congrArg (fun a => a.2.2) t, fun u => ?_⟩
  change (B.cord p).drift.f s y (√u) / _ = B.last.r.f y (√u) / _
  rw [← g.spin.fit_x, x, e.fit f, B.camp_fit last_span s f.mem, Shore.y_x]
  rfl

lemma inside {s y} (hy : y ∈ B.J) :
    (B.cord p).x s y ∈ Ioo B.deck.left B.deck.right :=
  g.geo.cover _ _ (B.in_closed hy)

lemma deck {s y} (hy : y ∈ B.J) : (B.cord p).x s y ∈ B.deck.J :=
  Ioo_subset_Icc_self (g.inside hy)

lemma marked {s y} (hx : (B.cord p).x s y ∈ B.deck.J) {u}
    (h : (B.cord p).pulse.gas ((s, y), u) ≠ 0) :
    u < 121 ∧ -B.L+1 < y ∧ -3.5 < y + (B.target p s).m ∧
      (|y| ≤ B.c → B.η < u) := by
  have k : (B.cord p).drift.fit s ((B.cord p).x s y) (√u) ≠ 0 := by
    rw [g.spin.fit_x]
    exact Cord.gas_f h
  have l := g.geo.support _ _ _ hx k
  simpa only [g.spin.y_x, Real.sq_sqrt (Cord.gas_pos h).le] using l

lemma support (s y) (hy : y ∈ B.J) : (B.cord p).pulse.Support 121 (s, y) :=
  fun _ h => ⟨Cord.gas_pos h, (g.marked (g.deck hy) h).1⟩

lemma collar (s y) (hy : y ∈ Icc (-B.η) B.η) :
    0 < (B.cord p).pulse.q (s, y) ∧ ∀ u ≤ B.η, (B.cord p).pulse.gas ((s, y), u) = 0 := by
  have h : |y| ≤ B.c := (abs_le.mpr hy).trans B.η_lt.le
  have k := g.geo.cover s _ (B.collar_inside h)
  exact ⟨B.c_pos.trans (g.geo.near _ _ h), fun _ hu => by
    by_contra l
    exact hu.not_gt ((g.marked (Ioo_subset_Icc_self k) l).2.2.2 h)⟩

lemma cone : ∃ K, 0 < K ∧ ∀ s y u, y ∈ B.J → (B.cord p).pulse.gas ((s, y), u) ≠ 0 →
    |y - -(B.cord p).h s| ≤ K * √u := by
  obtain ⟨K, hK, l⟩ := g.geo.cone
  refine ⟨K, hK, fun s y u hy h => ?_⟩
  have e := g.spin.y_x s y
  rw [Cord.y] at e
  rw [show y - -(B.cord p).h s = (B.cord p).h s * (B.cord p).x s y by linear_combination -e]
  exact l _ _ _ (g.deck hy) (by rw [g.spin.fit_x]; exact Cord.gas_f h)

/-- Ready for the bootstrap over the fixed interval J. -/
lemma basic [Fleet.API] : (B.cap p).Basic B.n where
  zero := B.zero_J
  H := g.geo.root
  hd := g.spin.horizon
  good := g.spin.good
  q := rfl
  k := rfl
  ck s _ hy :=
    let c := g.spin.cont_triple (g.deck (s := s) hy)
    ⟨c.fst, c.snd.fst, c.snd.snd⟩
  radial s y hy ny := by
    have n : (B.cord p).x s y ≠ 0 := fun e => ny
      ((g.spin.y_x s y).symm.trans (by rw [e, Cord.y_zero]; rfl))
    have a := g.spin.d_triple (g.inside hy) n
    exact ⟨g.spin.ky g.output (g.deck hy), a.fst, a.snd.fst, a.snd.snd⟩
  support := ⟨121, g.support⟩
  trans := g.spin.trans
  cone := let ⟨_, _, k⟩ := g.cone; ⟨_, k⟩
  seam := ⟨B.c, B.c_pos, fun s => (g.geo.near s 0 (by simpa using B.c_pos.le)).le⟩
  traces := g.spin.traces
  hit := by
    refine ⟨-B.L+1, lt_add_of_pos_right _ zero_lt_one, fun ε pos => ?_⟩
    obtain ⟨T, hT⟩ := g.spin.arrival.hit ε pos
    refine ⟨T, fun s y u hy hu hn => ?_⟩
    obtain ⟨t, ht, k, l⟩ := hT s y u (g.deck hy) hu hn
    exact ⟨t, ht, k, fun r hr =>
      ⟨(g.marked (l r hr).1 (g.spin.trans_ne hn r)).2.1.le, (l r hr).2⟩⟩
  late := by
    obtain ⟨r, e⟩ := eventually_atTop.mp g.late
    filter_upwards [eventually_gt_atTop r] with s hs
    intro y hy u
    apply ((B.last_strong.regular s y (B.chart last_span hy)).cd_gas u).of_le
      (by exact_mod_cast (Nat.le_succ (B.n+1))) |>.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.fst.eventually (le_mem_nhds hs),
      continuousAt_fst.snd.eventually (isOpen_Ioo.mem_nhds hy)]
    rintro ⟨⟨s', y'⟩, u'⟩ h k
    exact (e s' h y' k).gas_eq u'

variable [Fleet.API] [BootAPI]

lemma regular (s y) (hy : y ∈ B.J) : (B.cord p).pulse.Regular B.n (s, y) :=
  (BootAPI.regular g.basic s y hy).1

lemma along (s y) (hy : y ∈ B.J) : (B.cord p).pulse.Along 1 (s, y) :=
  (BootAPI.regular g.basic s y hy).2

lemma dy (s y) (hy : y ∈ B.J) :
    Pulse.dy (B.cord p).pulse.k (s, y) = (B.cord p).pot.ky (s, y) :=
  (g.along s y hy).dy_k.trans (g.spin.ky g.output (g.deck hy)).symm

lemma solves (s y) (hy : y ∈ B.J) : (B.cord p).pulse.Solves 1 (s, y) := by
  have balance := g.spin.balances s B.order_ne (g.regular s _ B.zero_J)
    (g.along s _ B.zero_J)
  refine Constraint.propagate (I := B.J) isPreconnected_Ioo ?_ B.zero_J balance hy
  intro z hz
  filter_upwards [continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hz)]
  rintro ⟨t, r⟩ hr
  exact ⟨(g.regular t r hr).mono ((by decide : 2 ≤ 4).trans B.trip.order),
    g.along t r hr⟩

end Launched

/-! ## At the early end -/

/-- Exponential goal. -/
structure Close (p : B.Path) (s δ : ℝ) : Prop where
  h : |(B.cord p).h s - B.first.h| ≤ δ
  low : ∀ y ∈ B.J, Low (B.cord p).pulse B.first.r s y δ
  f : ∀ y ∈ B.J, ∀ z, |(B.cord p).pulse.f (s, y) z - B.first.r.pulse.f (s, y) z| ≤ δ

/-- Adds early exponential low control and overall tracking. -/
structure OnCourse (p : B.Path) (pace δ : ℝ) : Prop extends B.Launched p pace where
  early : ∃ σ, 0 < σ ∧ ∀ᶠ s in atBot, B.Close p s (Real.exp (σ*s))
  now : ∀ s, ∀ y ∈ B.J,
    (B.cord p).pulse.Positive (s, y) ∧ Low (B.cord p).pulse (B.target p s).r s y δ

end Stern

lemma Low.mono {p r s y δ ε} (h : Low p r s y δ) (e : δ ≤ ε) : Low p r s y ε :=
  ⟨h.q.trans e, h.k.trans e, h.dk.trans e, h.R.trans e, h.l.trans e, h.P.trans e⟩

lemma Stern.Close.mono {B : Stern} {p s δ ε} (h : B.Close p s δ) (e : δ ≤ ε) :
    B.Close p s ε :=
  ⟨h.h.trans e, fun _ k => (h.low _ k).mono e, fun _ k _ => (h.f _ k _).trans e⟩

lemma prim_near {f : Hy (ℝ → ℝ)} {g : ℝ → ℝ}
    (hf : Ev (Continuous f)) (hg : Continuous g)
    (h : ∀ (t) (x : Hy ℝ), x ⇢ t → f x ⇢ g t)
    {y : Hy ℝ} {u} (hy : y ⇢ u) :
    prim f y ⇢ prim g u := by
  have k : prim f u ⇢ prim g u :=
    nearInt 1 u (filter_all _ => (¡hf).intervalIntegrable _ _) hg.continuousOn
      (fun t _ x _ hx => h t x hx)
  exact k.of_diffV ((tinyInt (.const u) hy (fun x hx _ => (h _ x hx).bV)).congr
    (filter_all _ => (prim_diff ¡hf _ _).symm))

namespace Stern.OnCourse
variable {B : Stern} {p : B.Path} {pace δ : ℝ} (g : B.OnCourse p pace δ)
include g

lemma close {ε} (pos : 0 < ε) : ∀ᶠ s in atBot, B.Close p s ε := by
  obtain ⟨σ, hσ, h⟩ := g.early
  filter_upwards [h, (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atBot hσ)).eventually (ge_mem_nhds pos)]
    with s k e using k.mono e

lemma first_h : Tendsto (B.cord p).h atBot (𝓝 B.first.h) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [g.close (half_pos pos)] with s h using
    (Real.dist_eq _ _).trans_le h.h |>.trans_lt (half_lt_self pos)

lemma first_q : Tendsto (B.cord p).port.q atBot (𝓝 (B.first.r.q 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [g.close (half_pos pos)] with s h
  rw [Real.dist_eq, ← Cord.pulse_q_seam]
  exact (h.low _ B.zero_J).q.trans_lt (half_lt_self pos)

lemma first_k : Tendsto (B.cord p).port.k atBot (𝓝 (B.first.r.k 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [g.close (half_pos pos)] with s h
  rw [Real.dist_eq, ← Cord.pulse_k_seam]
  exact (h.low _ B.zero_J).k.trans_lt (half_lt_self pos)

lemma bulk : Tendsto (B.cord p).bulk atBot (𝓝 (B.arc B.i (-1))) := by
  have l : Tendsto p atBot (𝓝 (B.model.point (-1))) := by
    obtain ⟨c, hc, k⟩ := g.runs.early
    refine Metric.tendsto_nhds.mpr fun ε pos => ?_
    filter_upwards [k, (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot hc)).eventually (gt_mem_nhds pos)] with s h e
    rw [dist_eq_norm]
    exact h.trans_lt e
  refine tendsto_iff_near.mpr fun s hs => ?_
  rcases B with ⟨_, i⟩
  cases i
  · exact (hs.map l).snd.snd.fst
  · exact (hs.map l).snd.snd.snd

/-- Extend the convergence for the potential outside the domain we
are prescribing in Close. -/
lemma past_pot (y) : Tendsto (coords (B.cord p).pot) (atBot ×ˢ 𝓝 y)
    (𝓝 (coords (B.camp (-1)).pot (0, y))) := by
  apply tendsto_iff_near.mpr
  intro z hz
  have hs := hz.map tendsto_fst
  have hy := hz.map tendsto_snd
  have chi (t) (x : Hy ℝ) (hx : x ⇢ t) : (B.cord p).χ z.1 x ⇢ (B.camp (-1)).χ 0 t := by
    have e : Near atBot (shear B.D z.1 x) :=
      tendsto_atBot_mono (fun _ => sub_le_self _ (mul_nonneg B.D_pos.le (le_max_right ..))) hs
    unfold Cord.χ
    rw [B.camp_bulk first_span]
    exact (hx.map B.deck.continuous_taper.continuousAt).mul
      ((e.map g.bulk).evalC (hx.map B.deck.continuous_clamp.continuousAt))
  have ca := B.camp_input first_span
  have k (t) (x : Hy ℝ) (hx : x ⇢ t) : (B.cord p).k z.1 x ⇢ (B.camp (-1)).k 0 t := by
    unfold Cord.k
    rw [B.camp_port_k first_span]
    exact (hs.map g.first_k).add
      (prim_near (filter_all _ => g.spin.chi_s _) (ca.chi_s 0) chi hx)
  have h : (B.cord p).h z.1 ⇢ (B.camp (-1)).h 0 := by rw [B.camp_h first_span]; exact hs.map g.first_h
  have hn := ((B.camp_ready first_span).pos 0).ne'
  have x : (B.cord p).x z.1 z.2 ⇢ (B.camp (-1)).x 0 y := (Near.const 1).add (hy.div h hn)
  have q : (B.cord p).port.q z.1 ⇢ (B.camp (-1)).port.q 0 := by
    rw [B.camp_port_q first_span]
    exact hs.map g.first_q
  have m := prim_near (filter_all _ => g.spin.k_s _) (ca.k_s 0) k x
  exact (q.sub (h.mul m)).prodMk ((k _ _ x).prodMk ((chi _ _ x).div h hn))

lemma past (i : B.inner = true) : (B.cap p).Past B.n B.first.r (B.camp (-1)).pot (-B.first.h) where
  inside := ⟨(B.room_at first_span).horizon, (neg_lt_zero.mpr B.first.h_pos).trans B.c_pos⟩
  horizon := g.first_h.neg
  good := (B.camp_ready first_span).good
  stationary := B.camp_stationary first_span
  low := g.past_pot
  match_pot s y hy := by
    have h := B.camp_pot first_span s (B.deck_mem first_span hy)
    rwa [Shore.y_x] at h
  root := B.first.q_root
  rate := B.left_rate _ i
  regular s y hy := B.first_strong.regular s y (B.chart first_span hy)
  exponential := by
    obtain ⟨σ, hσ, he⟩ := g.early
    exact ⟨σ, hσ, he.mono fun _ h y hy => ⟨h.low y hy, h.f y hy⟩⟩

/-! Upgrade at the live end; alternatively get vacuum away from horizon. -/

lemma high [Fleet.API] [BootAPI] (i : B.inner = true) (K : Set ℝ)
    (h : K ⊆ B.J) (k : IsCompact K) :
    ∃ σ, 0 < σ ∧ ∀ᶠ s in atBot, ∀ y ∈ K,
      High B.n (B.cord p).pulse B.first.r.pulse s y (Real.exp (σ*s)) :=
  BootAPI.high g.basic (g.past i) _ h k

lemma empty_early (i : B.inner = false) :
    ∀ᶠ s in atBot, ∀ z, 0 < z → (B.cord p).port.feed (s, z) = 0 := by
  filter_upwards [(tendsto_id.const_mul_atBot g.pos).eventually (eventually_le_atBot (-1))]
    with s hs
  apply g.empty i
  rw [g.runs.selector]
  exact max_eq_left ((min_le_left ..).trans hs)

lemma vac_above (i : B.inner = false) {σ} (hσ : 0 < σ) :
    ∀ᶠ s in atBot, ∀ y ∈ B.J, ∀ u, (B.cord p).pulse.gas ((s, y), u) ≠ 0 → u < σ := by
  obtain ⟨r, e⟩ := eventually_atBot.mp (g.empty_early i)
  obtain ⟨T, h⟩ := g.spin.arrival.hit σ hσ
  filter_upwards [eventually_le_atBot (r-T)] with s hs y hy u hn
  by_contra! hu
  obtain ⟨t, ht, k, _⟩ := h s y u (g.deck hy) hu hn
  obtain ⟨z, hz, hne⟩ := g.spin.feed_hit hn k
  exact hne (e t (by rarith [hs, (abs_le.mp ht).2]) z hz)

lemma early_vac (i : B.inner = false) {ε} (pos : 0 < ε) :
    ∀ᶠ s in atBot, ∀ y ∈ B.J, ε ≤ |y + B.first.h| →
      ∀ u, (B.cord p).pulse.gas ((s, y), u) = 0 := by
  obtain ⟨K, hK, c⟩ := g.cone
  have ep := div_pos (half_pos pos) hK
  filter_upwards [g.close (half_pos pos), g.vac_above i (pow_pos ep 2)] with s hs v y hy h u
  by_contra hn
  apply h.not_gt
  have l : √u < ε/2/K := Real.sqrt_lt' ep |>.mpr (v y hy u hn)
  have q := abs_lt.mp ((c s y u hy hn).trans_lt ((lt_div_iff₀' hK).mp l))
  exact abs_lt.mpr ⟨by rarith [q.1, (abs_le.mp hs.h).2],
    by rarith [q.2, (abs_le.mp hs.h).1]⟩

end Stern.OnCourse

/-! ## On course -/

namespace Stern
variable [fleet : Fleet.API] [boot : BootAPI] (B : Stern)

omit [Fleet.API] [BootAPI] in
lemma within {v w : Hy ℝ} {x δ} (pos : 0 < δ) (hv : v ⇢ x) (hw : w ⇢ x) :
    Ev (|v-w| ≤ δ) :=
  (hv.diffV hw).norm.mem (ge_mem_nhds (by simpa using pos))

/-- Overall low tracking. Freeze, then use continuity along stationary path. -/
lemma now {p : Hy B.Path} {pace : Hy ℝ} (hp : B.scene.good p)
    (g : Ev (B.Launched p pace)) {δ} (pos : 0 < δ) :
    Ev (∀ s, ∀ y ∈ B.J, (B.cord p).pulse.Positive (s, y) ∧
      Low (B.cord p).pulse (B.target p s).r s y δ) := by
  refine ev_forall.mpr fun s => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨a, m⟩ := Scene.cover hp s
  obtain ⟨t, ht, e⟩ := (Near.const _).rectS (.const _) (w := y)
    (filter_all _ => B.in_closed ¡hy)
  have room := B.room_at m.mem
  have ch := room.chart ht.2
  obtain ⟨q, k, ky⟩ := B.window_pot m e (room.x_mem ht)
  have r := B.roll_lim m (B.x_lim m e) (room.x_mem ht)
  rw [Shore.y_x] at r
  have f := (B.S a).frozen ch
  have n := B.low B.i ch
  have j := (B.selector m).prodMk e
  have d : Pulse.dy (B.cord p).pulse.k (s, y) ⇢ deriv (B.S a).r.k t :=
    ky.congr (filter_all _ => ((¡g).dy _ _ ¡hy).symm)
  exact filter_all _ => ⟨⟨¡(r.fst.ev_pos f.R_pos), ¡(r.snd.fst.ev_pos f.l_pos),
    ¡(r.snd.snd.ev_pos f.P_pos), (¡g).spin.nonneg _ _⟩,
    ¡(within pos q (j.map n.q)), ¡(within pos k (j.map n.k)), ¡(within pos d (j.map n.dk)),
    ¡(within pos r.fst (j.map n.rad)), ¡(within pos r.snd.fst (j.map n.l)),
    ¡(within pos r.snd.snd (j.map n.P))⟩

/-! ### Exporting exponential history -/

omit [Fleet.API] [BootAPI]

/-- Chasing a stationary path at an exponentially small scale d,
with room before the targeting threshold ε. -/
structure Chase (p : Hy B.Path) (s d ε : Hy ℝ) : Prop where
  launched : ∃ pace : Hy ℝ, Ev (B.Launched p pace)
  good : B.scene.good p
  paid : B.base.Paid p (B.base.still (-1)) s d
  pos : Ev (0 < d)
  tiny : d ⇢ 0
  eps : Ev (0 < ε)
  margin : d ≺ ε

namespace Chase
open Ultra.Extensions
variable {B} {p : Hy B.Path} {s d ε : Hy ℝ} (c : B.Chase p s d ε)

def sample : Sample B.scene (-1) :=
  c.paid.sample c.pos c.tiny c.good (B.base.still_mark first_span _)

/-- For bounds by fan test; identical lanes. -/
def P := panel link fun _ => c.sample

lemma fits : B.eye.Fits c.P :=
  B.fits (Base.paid_fits c.sample c.paid)

include c

lemma small {v : Hy ℝ} (h : v ≲ d) : Ev (|v| ≤ ε) :=
  filter_all _ => (¡((h.trans_strict c.margin).lt)).le.trans_eq (abs_of_pos ¡c.eps)

lemma lit_h : c.P.Lit B.first.h (fun i j => (B.cord (c.P.u i j)).h s) :=
  B.glows_h.plays.here c.fits

lemma height : Ev (|(B.cord p).h s - B.first.h| ≤ ε) := by
  have k : (B.cord p).h s - (B.camp (-1)).h s ≲ d :=
    (c.lit_h.diff 0).rS
  simp only [B.camp_h first_span] at k
  exact c.small k

lemma compare {u v u' v' : Hy ℝ} (h : u-v ≲ d) (k : u'-v' ≲ d) (e : Ev (v = v')) :
    Ev (|u-u'| ≤ ε) :=
  c.small ((h.sub k).congr
    (filter_all _ => by rw [¡e, sub_sub_sub_cancel_right]) (filter_all _ => rfl))

lemma duel {v w : Hy (Tri → Bool → ℝ)} {a a' : ℝ}
    (hv : c.P.Lit a v) (hw : c.P.Lit a' w) (e : Ev (v 0 false = w 0 false)) :
    Ev (|v 0 true - w 0 true| ≤ ε) :=
  c.compare (hv.diff 0).rS (hw.diff 0).rS e

/-- When trying raw y on the chased trial, we compare with the
stationary trial at the same x, and also with the stationary value
at y (rather than its value at that x). The key inside the comparison:
on the stationary half of the sample pair, the two observables
agree. -/
structure Point (_ : B.Chase p s d ε) (y : Hy ℝ) (v : ℝ) : Prop where
  raw : Ev (y ∈ B.J)
  fit : Ev ((B.cord p).x s y ∈ B.deck.J)
  lim : (B.cord p).x s y ⇢ v
  mem : v ∈ B.deck.J

lemma point {y : Hy ℝ} (hy : Ev (y ∈ B.J)) : ∃ v, c.Point y v := by
  obtain ⟨_, g⟩ := c.launched
  have e : Ev ((B.cord p).x s y ∈ B.deck.J) :=
    filter_all _ => (¡g).deck ¡hy
  obtain ⟨v, hv, k⟩ := B.deck.compact.exists_near e
  exact ⟨v, hy, e, k, hv⟩

namespace Point
variable {c} {y : Hy ℝ} {v : ℝ} (i : c.Point y v)

include i

lemma y_lit : c.P.Lit (B.first.y v) (fun _ j => if j then y else B.first.y ((B.cord p).x s y)) := by
  have a : c.P.Lit v (fun _ _ => (B.cord p).x s y) := Fan.Lit.flat fun _ => i.lim
  obtain ⟨_, g⟩ := c.launched
  apply (c.lit_h.mul (a.sub (.const 1))).congr
  intro _ j
  cases j
  · change Ev ((B.camp (-1)).h s * ((B.cord p).x s y - 1) = B.first.y ((B.cord p).x s y))
    exact filter_all _ => by rw [B.camp_h first_span]; rfl
  · exact filter_all _ => (¡g).spin.y_x s y

lemma t_lit : c.P.Lit ((0:ℝ), B.first.y v)
    (fun _ j => (0, if j then y else B.first.y ((B.cord p).x s y))) :=
  (Fan.Lit.const _).pair i.y_lit

include fleet boot in
lemma low : Ev (Low (B.cord p).pulse B.first.r s y ε) := by
  have z := (Near.const (0:ℝ)).bS
  have q := B.lit_q c.fits z (x := fun _ => (B.cord p).x s y) (fun _ => i.lim)
  have k := B.lit_k c.fits z (x := fun _ => (B.cord p).x s y) (fun _ => i.lim)
  have χ := B.lit_χ c.fits z i.lim
  have r := B.lit_roll c.fits (u := fun _ => 0) (fun _ => .const _)
    (x := fun _ => (B.cord p).x s y) (fun _ => i.lim) i.mem
  simp only [add_zero] at q k χ r
  have ch : B.first.y v ∈ B.first.chart := B.mem first_span i.mem
  have reg := B.first_strong.regular 0 _ ch
  have ord : (1:ℕ∞ω) ≤ ↑(B.n+2) := by exact_mod_cast (by omega : 1 ≤ B.n+2)
  -- For each component: trial value at the common x of i; versus
  -- stationary profile applied to y_lit (so equal on minus half;
  -- plus comparison therefore gives the desired same-y comparison).
  have hq := c.duel q (i.t_lit.map (reg.cd_q.of_le ord))
    (filter_all _ => B.camp_q first_span s ¡i.fit)
  have hk := c.duel k (i.t_lit.map (reg.cd_k.of_le ord))
    (filter_all _ => B.camp_k first_span s ¡i.fit)
  have ht := c.duel (χ.div c.lit_h B.first.h_pos.ne')
    (i.y_lit.map (B.first.dk_one ch)) (filter_all _ =>
      ((B.camp_ready first_span).pot_ky s _).symm.trans (by
        rw [B.camp_y first_span]
        exact B.camp_pot_ky first_span s ¡i.fit))
  have hR := c.duel r.fst (i.t_lit.map (reg.cd_R.of_le ord))
    (filter_all _ => congrArg Prod.fst (B.camp_roll first_span s ¡i.fit))
  have hl := c.duel r.snd.fst (i.t_lit.map (reg.cd_l.of_le ord))
    (filter_all _ => congrArg (fun a => a.2.1) (B.camp_roll first_span s ¡i.fit))
  have hP := c.duel r.snd.snd (i.t_lit.map (reg.cd_P.of_le ord))
    (filter_all _ => congrArg (fun a => a.2.2) (B.camp_roll first_span s ¡i.fit))
  obtain ⟨_, g⟩ := c.launched
  exact filter_all _ => ⟨¡hq, ¡hk, by rw [(¡g).dy _ _ ¡i.raw]; exact ¡ht, ¡hR, ¡hl, ¡hP⟩

lemma station_gas (z : Hy ℝ) :
    B.first.r.f y z - B.first.r.f (B.first.y ((B.cord p).x s y)) z ≲ d := by
  by_cases h : Ev (z ∈ Ioo 0 10000)
  · obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_near (x := z)
      (filter_all _ => Ioo_subset_Icc_self ¡h)
    have l : c.P.Lit u (fun _ _ => z) := Fan.Lit.flat (fun _ => hu)
    have ch : B.first.y v ∈ B.first.chart := B.mem first_span i.mem
    have k := (i.y_lit.pair l).map ((B.first_strong.f _ ch u).of_le
      (by exact_mod_cast (by omega : 1 ≤ B.n+2)))
    exact (k.diff 0).rS
  have zero {w z : ℝ} (hw : w ∈ B.first.chart) (hz : z ∉ Ioo 0 10000) :
      B.first.r.f w z = 0 :=
    by_contra fun e => hz ((B.first.frozen hw).support _ e)
  refine Bound.zero.congr ?_ (filter_all _ => rfl)
  have hz := ev_not.mpr h
  exact filter_all _ => by rw [zero (B.chart first_span ¡i.raw) ¡hz,
    zero (w := B.first.y ((B.cord p).x s y)) (B.mem first_span ¡i.fit) ¡hz, sub_zero]

include fleet in
lemma gas (z : Hy ℝ) :
    Ev (|(B.cord p).pulse.f (s, y) z - B.first.r.pulse.f (s, y) z| ≤ ε) := by
  have l := B.bound_fit c.fits 0 0 ((B.cord p).x s y) z (Near.const _).bS i.fit
  simp only [add_zero] at l
  have k := c.compare l (i.station_gas z)
    (filter_all _ => congrFun (B.camp_fit first_span s ¡i.fit) z)
  obtain ⟨_, g⟩ := c.launched
  exact filter_all _ => by
    rw [Cord.pulse_f, B.first.pulse_f (B.chart first_span ¡i.raw), ← (¡g).spin.fit_x]
    exact ¡k

end Point

include fleet boot in
lemma close : Ev (B.Close p s ε) := by
  refine filter_all _ => ⟨¡c.height, ¡?left, ¡?right⟩
  case left =>
    exact ev_forall.mpr fun _ => ev_imp.mpr fun hy =>
      let ⟨_, i⟩ := c.point hy
      i.low
  case right =>
    exact ev_forall.mpr fun _ => ev_imp.mpr fun hy =>
      let ⟨_, i⟩ := c.point hy
      ev_forall.mpr i.gas

end Chase

include fleet boot

lemma onCourse {p : Hy B.Path} {pace : Hy ℝ} (hp : B.scene.good p)
    (pos : Ev (0 < pace)) (run : Ev (B.model.Runs pace p)) {δ} (hδ : 0 < δ) :
    Ev (B.OnCourse p pace δ) := by
  have g := B.launch hp pos run
  refine filter_all _ => ⟨¡g, ¡?_, ¡(B.now hp g hδ)⟩
  have m := B.base.still_mark first_span
  -- To get some early decay rate, enough to succeed whenever even a
  -- much smaller budget pays for input variation from stationarity.
  apply Base.history B.c_pos hp (m 0).good (filter_all _ => (¡run).early)
  intro s d ε hd hε he hw paid
  have tiny := (hw.trans he.tinyS).zeroS
  exact Chase.close ⟨⟨_, g⟩, hp, paid, hd, tiny, hε, hw⟩

end Stern

/-! ## Packaging -/

lemma NearJet.mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n} {f g : E → ℝ} {x δ ε} (h : NearJet n f g x δ) (e : δ ≤ ε) :
    NearJet n f g x ε :=
  fun i hi => (h i hi).trans e

lemma High.mono {n p r s y δ ε} (h : High n p r s y δ) (e : δ ≤ ε) : High n p r s y ε :=
  ⟨h.q.mono e, h.k.mono e, h.R.mono e, h.l.mono e, h.P.mono e, fun _ => (h.gas _).mono e⟩

namespace Boat
variable (B : Boat)

lemma ξ_clip (t : ℝ) : B.ξ (clip t) = B.ξ t := by
  have e : (-1:ℝ) ≤ 1 := by norm_num
  unfold clip
  rcases le_total t 1 with h | h
  · rw [min_eq_left h]
    rcases le_total (-1) t with l | l
    · rw [max_eq_right l]
    · have z : (-1:ℝ) ≤ 0 := by norm_num
      rw [max_eq_left l, B.trip.early _ z, B.trip.early _ (l.trans z)]
  · rw [min_eq_right h, max_eq_right e, B.trip.late _ le_rfl, B.trip.late _ h]

def arc_path := B.G ∘ B.ξ

lemma start_eq : B.arc_path 0 = B.G (B.ξ (-1)) :=
  congrArg B.G ((B.trip.early 0 le_rfl).trans (B.trip.early _ (by norm_num)).symm)

def pair (p : B.Path) (i : Bool) := ((B.side i).cord p).pulse

lemma strip {r} (hr : r < B.L) : Icc (-r) B.η ⊆ B.J :=
  fun _ h => ⟨(neg_lt_neg hr).trans_le h.1, h.2.trans_lt B.η_lt⟩

def Joins (p : B.Path) : Prop :=
  ∀ i s, (B.H.port i p).Match (B.H.port (!i) p) s

variable [Fleet.API] [BootAPI]

lemma track {p : B.Path} {pace δ} (g : ∀ i, (B.side i).OnCourse p pace δ)
    (j : B.Joins p) {r} (hr : r < B.L) :
    Track B.n B.inner r B.η 121 B.arc_path pace δ (B.pair p) := by
  have now (s) : B.arc_path (pace*s) = B.G (B.ξ (p s).1) := by
    rw [(g false).runs.selector, B.ξ_clip]
    rfl
  refine
    { regular := fun i s y hy => (g i).regular s y (B.strip hr hy)
      positive := fun i s y hy => ((g i).now s y (B.strip hr hy)).1
      solves := fun i s y hy => (g i).solves s y (B.strip hr hy)
      support := fun i s y hy => (g i).support s y (B.strip hr hy)
      matching := fun i s => (g i).spin.match_port (g (!i)).spin.toFlows (j i s)
      collar := fun i => (g i).collar
      vacuum := ?_
      low := ?_
      late := eventually_all.mpr fun i =>
        (g i).late.mono fun _ h y hy => h y (B.strip hr hy)
      early := ?_
      early_high := ?_
      early_vac := ?_ }
  · intro i s y hy
    rw [now s]
    intro h u
    by_contra hn
    exact h.not_gt ((g i).marked ((g i).deck (B.strip hr hy)) hn).2.2.1
  · intro i s y hy
    rw [now s]
    exact ((g i).now s y (B.strip hr hy)).2
  · rw [B.start_eq]
    exact fun _ pos => eventually_all.mpr fun i =>
      ((g i).close pos).mono fun _ h y hy => h.low y (B.strip hr hy)
  · intro inner
    choose σ pos h using fun i => (g i).high inner _ (B.strip hr) isCompact_Icc
    obtain ⟨i, hi⟩ := Finite.exists_min σ
    rw [B.start_eq]
    refine ⟨σ i, pos i, eventually_all.mpr fun k => ?_⟩
    filter_upwards [h k, eventually_le_atBot 0] with s hs hs0 y hy
    exact (hs y hy).mono (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (hi k) hs0))
  · rw [B.start_eq]
    intro inner ε pos
    simp only [add_sub_assoc]
    exact eventually_all.mpr fun i =>
      ((g i).early_vac inner pos).mono fun _ h y hy => h y (B.strip hr hy)

end Boat

def Journey (R : Run) (r : ℝ) : Prop :=
  ∃ η ∈ Ioo (0:ℝ) 0.1, ∃ Z, 0 < Z ∧
    ∀ δ, 0 < δ → ∀ᶠ pace in 𝓝[>] (0:ℝ),
      ∃ w, Track R.n R.inner r η Z (R.G ∘ R.ξ) pace δ w

variable [Solver] [Mode.Testing] [Fleet.API] [BootAPI]

lemma Boat.journey (B : Boat) {r} (hr : r < B.L) : Journey B.toRun r := by
  refine ⟨_, B.η_small, 121, by norm_num, fun δ pos =>
    eventually_iff_near.mpr fun pace hp => ?_⟩
  obtain ⟨p, h, run⟩ := Solver.solve B.model _ pace (B.model_works B.modes)
    hp.mem_of_within hp.of_within.tinyS
  have j : Ev (B.Joins p) :=
    eventually_all.mpr fun i => (B.works.regular i p (B.good h)).right
  have g : Ev (∀ i, (B.side i).OnCourse p pace δ) :=
    eventually_all.mpr fun i => (B.side i).onCourse (B.good h) hp.mem_of_within run pos
  exact filter_all _ => ⟨_, B.track ¡g ¡j hr⟩

lemma Run.journey [Harness.API] (R : Run) (r : ℝ) : Journey R r :=
  let ⟨B, e, l⟩ := R.outfit r
  e ▸ B.journey l

/-- Paired cap solver. -/
public theorem delivery [Harness.API] : API where
  exists_track {test G n T inner ξ r} trip _ :=
    Run.journey ⟨test, G, n, T, inner, ξ, trip⟩ r

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Seam.delivery

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
