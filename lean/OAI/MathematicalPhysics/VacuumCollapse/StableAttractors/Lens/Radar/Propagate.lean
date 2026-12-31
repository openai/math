module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Rim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Transport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth

/-!
# Profile estimates

Prove `Profile`, following L6.

* Construct raw profiles via characteristic flows (`Raw`, `Air`).
* Transport the raw profile Y to control size.
* Angular regularity via transport of the carefully corrected
  second-order unknown (`Twist.junction`); its equation uses
  splitting + commutation of angular operator (`Transport`) and its
  feedback cost uses angular ellipticity on each slice (also `Transport`).
* Transport the time derivative.
* At the small end, compare Y to its trace sent with flat propagation.
* Recover gradient and principal estimates and clip radially.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false

noncomputable section

open scoped Est Price

open ER
open scoped Accelerate FastAdditive Fly Weigh
set_option synthInstance.maxSize 512
open Corner (rad dir)
open Robust (principal)
open MeasureTheory Topology
open Filter hiding principal
open scoped ContDiff Real
open Set

/-! ## Raw transport

Flow of `velocity` on (point, accumulated integral of F). Continue
between positive radii using the speed bound and radial derivative
identity. The scalar solution formula just evaluates a boundary
datum and subtracts accumulated integral; `restart` then gives the
transport equation. Past statements use path timing and speed
against `ClockOK`. Time support and past arguments only require that
F vanish along the segment (`silent`).
-/

namespace Air

abbrev State := Pt × ℝ

structure Route (W : Twist) (F : ScalF) : Prop where
  reg : Regular W
  small (x : Pt) : W.Small x
  source : Cpt F

variable {W : Twist} {F : ScalF} (h : Route W F)

def velocity (W : Twist) (F : ScalF) (s : Bool) (_ : ℝ) (z : State) : State :=
  (W.dirV s z.1, F z.1)

variable (s : Bool)

local notation "v" => (velocity W F s)

include h

lemma smooth (t) (z : State) (hz : 0 < rad z.1) :
    CAt ⊤ (Function.uncurry v) (t, z) := by
  unfold Function.uncurry velocity; est [h.reg, smooth_cpt h.source]

section
omit h
variable {u t : ℝ} {z : State}

lemma rise {f : ℝ → ℝ} {m : ℝ} (hd : ∀ r ∈ uIcc u t, HasDerivAt f m r) :
    f t - f u = (t-u) * m := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]

lemma first (hz : Ode.Flows v u t z) :
    HasDerivAt (fun r => (Ode.flow v u r z).1)
      (W.dirV s (Ode.flow v u t z).1) t :=
  (ContinuousLinearMap.fst ℝ Pt ℝ).hasFDerivAt.comp_hasDerivAt t hz.hasDerivAt

lemma radius_on (hz : Ode.Flows v u t z) (hu : rad z.1 = u)
    (hp : ∀ r ∈ uIcc u t, 0 < rad (Ode.flow v u r z).1) :
    rad (Ode.flow v u t z).1 = t := by
  have hd (r) (hr : r ∈ uIcc u t) :
      HasDerivAt (fun r => rad (Ode.flow v u r z).1) 1 r := by
    rw [← W.gen_rad s (hp r hr), Twist.gen_fderiv]
    exact (cAt_rad (hp r hr)).diff1.hasFDerivAt.comp_hasDerivAt r (first s (hz.mono hr))
  simpa [hu] using rise hd

end

lemma route {z : State} {u t : ℝ} (hu : 0 < u) (he : rad z.1 = u) (ht : 0 < t) :
    Ode.Flows v u t z ∧ rad (Ode.flow v u t z).1 = t := by
  let δ := min u t / 2
  have hd : 0 < δ := half_pos (lt_min hu ht)
  have hd' : δ < min u t := half_lt_self (lt_min hu ht)
  let region := {p : ℝ × State | δ ≤ rad p.2.1}
  have hc : IsClosed region :=
    isClosed_le continuous_const (rad_cont.comp continuous_snd.fst)
  obtain ⟨C, hC⟩ := h.source.supp.exists_bound_of_continuous h.source.smooth.continuous
  suffices hh : Ode.Flows v u t z ∧
      ∀ r ∈ uIcc u t, δ ≤ rad (Ode.flow v u r z).1 from
    ⟨hh.1, radius_on s hh.1 he (fun _ hr => hd.trans_le (hh.2 _ hr))⟩
  refine Ode.flows_continue (B := max 4 C) hc ?_ ?_ ?_
  · exact fun q hq => Ode.regular_of_contDiffAt
      (smooth h s _ _ (hd.trans_le hq)) (by decide)
  · change δ ≤ rad z.1
    rw [he]; exact hd'.le.trans (min_le_left _ _)
  · intro r hr hz hp
    constructor
    · rw [Prod.norm_def]
      exact max_le_max ((h.small _).speed _) (hC _)
    · have eq := radius_on s hz he (fun _ ht => hd.trans_le (hp _ ht))
      apply eventually_nhdsWithin_of_eventually_nhds
      apply (rad_cont.continuousAt.comp (first s hz).continuousAt).eventually
      exact le_mem_nhds (show δ < rad (Ode.flow v u r z).1 from eq.symm ▸ hd'.trans_le hr.1)

def point (W : Twist) (F : ScalF) (s : Bool) (x : Pt) (r : ℝ) :=
  (Ode.flow (velocity W F s) (rad x) r (x, 0)).1

def tally (W : Twist) (F : ScalF) (s : Bool) (x : Pt) (r : ℝ) :=
  (Ode.flow (velocity W F s) (rad x) r (x, 0)).2

local notation "Q" => (point W F s)
local notation "I" => (tally W F s)

variable {x : Pt} {r : ℝ}

omit h in
lemma point_self (x) : Q x (rad x) = x := by simp [point]

omit h in
lemma tally_self (x) : I x (rad x) = 0 := by simp [tally]

lemma runs (hx : 0 < rad x) (hr : 0 < r) : Ode.Flows v (rad x) r (x, 0) :=
  (route h s (z := (x, 0)) hx rfl hr).1

lemma radius (hx : 0 < rad x) (hr : 0 < r) : rad (Q x r) = r :=
  (route h s (z := (x, 0)) hx rfl hr).2

lemma point_deriv (hx : 0 < rad x) (hr : 0 < r) :
    HasDerivAt (Q x) (W.dirV s (Q x r)) r :=
  first s (runs h s hx hr)

lemma tally_deriv (hx : 0 < rad x) (hr : 0 < r) :
    HasDerivAt (I x) (F (Q x r)) r :=
  (ContinuousLinearMap.snd ℝ Pt ℝ).hasFDerivAt.comp_hasDerivAt _ (runs h s hx hr).hasDerivAt

lemma restart (hx : 0 < rad x) (hr : 0 < r) {t} (ht : 0 < t) :
    Q (Q x r) t = Q x t ∧ I (Q x r) t = I x t - I x r := by
  let y := Q x r
  have he : rad y = r := radius h s hx hr
  suffices he' : Ode.flow v (rad y) t (y, 0) = (Q x t, I x t - I x r) from
    Prod.ext_iff.mp he'
  rw [he]
  apply (route h s (z := (y, 0)) hr he ht).1.flow_of_sol
    (z := fun u => (Q x u, I x u - I x r))
  · intro u hu
    have hp := (lt_min hr ht).trans_le hu.1
    exact ((point_deriv h s hx hp).prodMk
      ((tally_deriv h s hx hp).sub_const _)).hasDerivWithinAt
  · exact Prod.ext rfl (sub_self _)

lemma displacement (hx : 0 < rad x) (hr : 0 < r) :
    ‖Q x r - x‖ ≤ 4 * |r - rad x| := by
  have hb (u) (hu : u ∈ uIcc (rad x) r) := point_deriv h s hx ((lt_min hx hr).trans_le hu.1)
  simpa only [point_self, Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hb u hu).hasDerivWithinAt)
      (fun _ _ => (h.small _).speed _) left_mem_uIcc right_mem_uIcc

lemma time (hx : 0 < rad x) (hr : 0 < r) :
    x 0 - Q x r 0 = (r - rad x) * poleSign s := by
  have hd (u) (hu : u ∈ uIcc (rad x) r) :
      HasDerivAt (fun t => Q x t 0) (-poleSign s) u := by
    have he := hasDerivAt_pi.mp (point_deriv h s hx ((lt_min hx hr).trans_le hu.1)) 0
    rw [Twist.zero_coord] at he
    exact he
  have he := rise hd
  rw [point_self, mul_neg] at he
  rw [← neg_sub, he, neg_neg]

lemma past (hx : 0 < rad x) (hr : 0 < r) {M τ} (hc : ClockOK M τ)
    (he : (r - rad x) * poleSign s = |r - rad x|) :
    τ (Q x r) ≤ τ x - |r - rad x| / 2 := by
  rw [← he, ← time h s hx hr]
  apply hc.earlier
  rw [time h s hx hr, he, norm_sub_rev]
  exact displacement h s hx hr

lemma path_smooth (hx : 0 < rad x) (hr : 0 < r) :
    CAt ⊤ (fun y => Q y r) x ∧ CAt ⊤ (fun y => I y r) x := by
  have h₁ : CAt ⊤ (fun p : ℝ × ℝ × State => Ode.flow v p.1 p.2.1 p.2.2)
      (rad x, r, x, 0) := by
    apply (runs h s hx hr).contDiffAt
    intro t ht
    have hp := (lt_min hx hr).trans_le ht.1
    apply smooth h
    change 0 < rad (Q x t)
    rw [radius h s hx hp]
    exact hp
  have h₂ : CAt ⊤ (fun y => (rad y, r, y, (0 : ℝ))) x := by est
  have hc := h₁.chain (x := x) (f := fun y => (rad y, r, y, 0)) h₂
  exact ⟨hc.fst, hc.snd⟩

/-- Solve from radius a with boundary datum g. -/
def solve (W : Twist) (F : ScalF) (s : Bool) (a : ℝ) (g : ScalF) (x : Pt) :=
  g (point W F s x a) - tally W F s x a

omit h in
lemma solve_at (a : ℝ) (g : ScalF) (hx : rad x = a) :
    solve W F s a g x = g x := by
  subst a; simp [solve, point_self, tally_self]

lemma silent (hx : 0 < rad x) (hr : 0 < r) {g : ScalF}
    (he : g (Q x r) = 0) (hz : ∀ t ∈ uIcc (rad x) r, F (Q x t) = 0) :
    solve W F s r g x = 0 := by
  have hd (t) (ht : t ∈ uIcc (rad x) r) : HasDerivAt (I x) 0 t :=
    hz t ht ▸ tally_deriv h s hx ((lt_min hx hr).trans_le ht.1)
  have hi : I x r = 0 := by simpa [tally_self] using rise hd
  simp [solve, he, hi]

variable {a : ℝ} (ha : 0 < a) {g : ScalF} (hg : Halo g)
include ha hg

lemma solve_reg : Regular (solve W F s a g) := by
  intro x hx
  obtain ⟨hq, hi⟩ := path_smooth h s hx ha
  have hp : 0 < rad (Q x a) := by rwa [radius h s hx ha]
  exact ((hg.reg _ hp).chain (x := x) (f := fun y => Q y a) hq).sub hi

lemma equation (hx : 0 < rad x) : W.gen s (solve W F s a g) x = F x := by
  have hd :
      HasDerivAt (fun r => solve W F s a g (Q x r))
        (W.gen s (solve W F s a g) x) (rad x) := by
    have hv := (solve_reg h s ha hg (Q x (rad x))
      (by rwa [point_self])).diff le_top
    have he := hv.hasFDerivAt.comp_hasDerivAt (rad x) (point_deriv h s hx hx)
    rw [point_self] at he
    rw [W.gen_fderiv]; exact he
  apply hd.unique
  have ht := (tally_deriv h s hx hx).const_add (solve W F s a g x)
  rw [point_self] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with r hr
  obtain ⟨hq, hi⟩ := restart h s hx hr ha
  simp [solve, hq, hi, sub_sub_eq_add_sub, add_sub_right_comm]

lemma halo : Halo (solve W F s a g) := by
  obtain ⟨T, hT⟩ := (hg.prodMk (Halo.of_cpt h.source)).short
  refine ⟨solve_reg h s ha hg, T + 2 * a, fun x hx hlate => ?_⟩
  have off (r) (hr : r ∈ uIcc (rad x) a) : (g (Q x r), F (Q x r)) = 0 := by
    have hp := (lt_min hx ha).trans_le hr.1
    have ht := time h s hx hp
    apply hT
    · rwa [radius h s hx hp]
    · rw [radius h s hx hp]
      cases s <;> simp only [poleSign_true, poleSign_false] at ht <;>
        price! only [hr.2, hx, ha, hlate, ht]
  exact silent h s hx ha (congrArg Prod.fst (off a right_mem_uIcc))
    (fun r hr => congrArg Prod.snd (off r hr))

end Air

lemma ClockOK.sonde_axis {τ M} (hc : ClockOK M τ) (x : Pt) :
    τ x ≤ τ (X.cons (sonde true x 0) 0) ∧ τ (X.cons (sonde false x 0) 0) ≤ τ x := by
  simp only [sonde, X.cons_zero, signedTime, poleSign_true, poleSign_false]
  constructor
  · apply hc.mono
    rw [norm_sub_rev]
    refine (axis_distance _ _).trans ?_
    rw [X.cons_zero]; price! only [rad_nn x]
  · apply hc.mono
    refine (axis_distance _ _).trans ?_
    rw [X.cons_zero]; price! only [rad_nn x]

namespace Air
variable {W : Twist} {F : ScalF} (h : Route W F) {τ M} (hc : ClockOK M τ)
  (hf : Test τ F)
include h hc hf

lemma incoming {b : ℝ}
    (hs : ∀ x, rad x < 100*b ∨ 1/4 < rad x → F x = 0) {x} (hx : 0 < rad x)
    (ht : τ x < 0 ∨ (rad x = b/4 ∧ τ x < 20*b)) :
    solve W F true 1 0 x = 0 := by
  refine silent h true hx one_pos rfl fun r hr => ?_
  have hp := (lt_min hx one_pos).trans_le hr.1
  by_cases he : r < 100*b ∨ 1/4 < r
  · exact hs _ (by rwa [radius h true hx hp])
  have hh := past h true hx hp hc (by rw [poleSign_true]; price only [hr.1, he])
  have ht' : τ (point W F true x r) < 0 := by price only [ht, hh, he, hx]
  exact (hf.past _ ht').self_of_nhds

lemma outgoing {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {T : ScalF} (hd : Delay τ b T) {x} (hx : a ≤ rad x) (ht : τ x < 0) :
    solve W F false a (T ∘ sonde false) x = 0 := by
  have hp := ha.trans_le hx
  have he (r) (hr : r ∈ uIcc (rad x) a) : τ (point W F false x r) < 0 := by
    rw [uIcc_of_ge hx] at hr
    refine (past h false hp (ha.trans_le hr.1) hc ?_).trans_lt
      ((sub_le_self _ (by positivity)).trans_lt ht)
    rw [poleSign_false, mul_neg_one, abs_of_nonpos (sub_nonpos.mpr hr.2)]
  refine silent h false hp ha ?_ (fun r hr => (hf.past _ (he r hr)).self_of_nhds)
  exact hd _ (sonde_mem _ (by rwa [radius h false hp ha]))
    (((hc.sonde_axis _).2.trans_lt (he a right_mem_uIcc)).trans (by positivity))

end Air

/-! ## Joining incoming and outgoing profiles -/

lemma solve_raw {M : ℝ} {B : Plate} (o : PlateOK M B) {b : ℝ} (hb : 0 < b)
    {F : Bool → ScalF} (hf : ∀ s, Test B.tau (F s))
    (hs : ∀ x, rad x < 100*b ∨ 1/4 < rad x → F true x = 0) :
    ∃ Y T, Raw B b F Y T := by
  have route (s) : Air.Route B.W (F s) :=
    ⟨fun x _ => o.smooth_W x, o.small, (hf s).toCpt⟩
  have ha : 0 < b/4 := by positivity
  have hz : Halo (0 : ScalF) :=
    ⟨fun _ _ => CAt.const _, 0, fun _ _ _ => rfl⟩
  let Y := Air.solve B.W (F true) true 1 0
  have hy : Halo Y := Air.halo (route _) true one_pos hz
  let T := Y ∘ flight true (b/4)
  have ht : PlaneData T := hy.flight_data _ ha
  have hd : Delay B.tau b T := by
    intro z hz he
    have hr := rad_flight true ha hz
    apply Air.incoming (route _) o.clock (hf true) hs (by rwa [hr])
    right
    refine ⟨hr, (o.clock.sonde_axis _).1.trans_lt ?_⟩
    rwa [sonde_flight true ha hz]
  let Z := Air.solve B.W (F false) false (b/4) (T ∘ sonde false)
  have hg := send_halo false ht
  refine ⟨fun s => if s then Y else Z, T, ?_, ?_, ?_, ?_, hd⟩
  · intro s x hx
    cases s
    · exact Air.equation (route _) false ha hg hx
    · exact Air.equation (route _) true one_pos hz hx
  · exact ⟨one_pos, hy, hz.flight_data true one_pos,
      fun _ hz => Air.solve_at true 1 0 (rad_flight _ one_pos hz)⟩
  · intro s
    cases s
    · refine ⟨ha, Air.halo (route _) false ha hg, ht, fun _ hz => ?_⟩
      exact (Air.solve_at false _ _ (rad_flight _ ha hz)).trans
        (congrArg T (sonde_flight _ ha hz))
    · exact ⟨ha, hy, ht, fun _ _ => rfl⟩
  · intro s x hx he
    cases s
    · exact Air.outgoing (route _) o.clock (hf _) ha hb hd hx he
    · exact Air.incoming (route _) o.clock (hf _) hs (ha.trans_le hx) (.inl he)

/-! ## Corrected second-order unknown

Given Gen Y = F, we want angular derivatives of Y, so transport Section Y.
The problem term Section F in its equation is close to another generator
derivative (F satisfies a wave constraint). Thus the correction -marker,
leaving emission to estimate instead of Section F.
-/

namespace Twist
variable (W : Twist) (s : Bool)

/-- The term to subtract from `sectionOp Y`. -/
def marker (F : ScalF) (x) := rad x ^ 2 * W.gen (!s) F x

def junction (F Y : ScalF) := W.sectionOp Y - W.marker s F

/-- Part of junction derivative estimated purely from driving profile. -/
def emission (F : ScalF) := W.sectionOp F - W.gen s (W.marker s F)

variable {W} {F Y : ScalF}

lemma marker_halo (hw : Regular W) (hf : Halo F) : Halo (W.marker s F) :=
  (hf.gen hw (!s)).mul (by intro x hx; est)

lemma junction_halo (hw : Regular W) (hf : Halo F) (hy : Halo Y) :
    Halo (W.junction s F Y) :=
  (hy.section_op hw).sub (marker_halo s hw hf)

lemma emission_halo (hw : Regular W) (hf : Halo F) : Halo (W.emission s F) :=
  (hf.section_op hw).sub ((marker_halo s hw hf).gen hw s)

variable {x : Pt}

lemma section_congr (W : Twist) (h : F =ᶠ[𝓝 x] Y) :
    W.sectionOp F x = W.sectionOp Y x := by
  have ht (m) : turn m F =ᶠ[𝓝 x] turn m Y :=
    h.eventuallyEq_nhds.mono fun _ he => turn_congr m he
  simp only [sectionOp, turn_congr _ (ht _)]

lemma derivative_junction (hw : Regular W) (hf : Halo F) (hy : Halo Y)
    (hx : 0 < rad x) (he : W.gen s Y =ᶠ[𝓝 x] F) :
    W.gen s (W.junction s F Y) x = W.emission s F x +
      (W.gen s (W.sectionOp Y) x - W.sectionOp (W.gen s Y) x) := by
  rw [show W.junction s F Y = fun y => W.sectionOp Y y - W.marker s F y from rfl,
    W.gen_sub s (((hy.section_op hw).reg _ hx).lower le_top)
      (((marker_halo s hw hf).reg _ hx).lower le_top),
    emission, Pi.sub_apply, W.section_congr he]
  ring

lemma derivative_marker (hw : Regular W) (hf : Regular F) (hx : 0 < rad x) :
    W.gen s (W.marker s F) x = (rad x + rad x) * W.gen (!s) F x +
      rad x ^ 2 * W.gen s (W.gen (!s) F) x := by
  have hr : CAt 1 rad x := by est
  have hg : CAt 1 (W.gen (!s) F) x := by est
  unfold marker
  simp only [sq]
  rw [W.gen_mul s (hr.mul hr) hg, W.gen_mul s hr hr, W.gen_rad s hx, one_mul, mul_one]

end Twist

/-! ## The angular derivatives, from two slice bounds -/

variable {K : Scale} {M : ℝ} {B : ℋ Plate} {r : ℋ ℝ}
local notation "k" => (K.val)
local notation "ε" => (a K.val)

section
variable {Y : ℋ ScalF} (hy : Ev (Halo Y))
include hy

lemma turn_halo (m) : Ev (Halo (turn m Y)) := by
  evt [hy]; exact hy.turn_halo m

lemma halo_reg {x : ℋ Pt} (hx : Ev (0 < rad x)) (n) : Ev (CAt n Y x) := by
  evt [hy, hx]
  exact (hy.reg x hx).lower le_top

lemma hoop_moment {G : Gauge} {N : ℋ ℝ} (hr : Ev (0 < r))
    (h : ∀ m, G.Dom (slice (turn m Y) r) N) :
    ∀ᶠ z in hoop r, ∀ m, G.Dom (turn m Y z.x) (N * z.b) :=
  eventually_all.mpr fun m => hoop_of hr (turn_halo hy m) (h m)

lemma hoop_moment2 {G : Gauge} {N : ℋ ℝ} (hr : Ev (0 < r))
    (h : ∀ m n, G.Dom (slice (turn m (turn n Y)) r) N) :
    ∀ᶠ z in hoop r, ∀ m n, G.Dom (turn m (turn n Y) z.x) (N * z.b) :=
  eventually_all.mpr fun m => eventually_all.mpr fun n =>
    hoop_of hr (turn_halo (turn_halo hy n) m) (h m n)

end

def Turns (G : Gauge) (Y : ℋ ScalF) (x : ℋ Pt) (c : ℋ ℝ) : Prop :=
  (∀ m, G.Dom (turn m Y x) c) ∧
  (∀ m n, G.Dom (turn m (turn n Y) x) c)

namespace Table

variable (t : Table K M B) {Y : ℋ ScalF} (hy : Ev (Halo Y))
  (hr : Ev (0 < r))
include t hy hr

lemma elliptic_cost (m n) :
    ordinary.Dom (slice (turn m (turn n Y)) r) (slice (B.W.sectionOp Y) r) :=
  ⟨3, by
    evt [t.ok, t.regW, hy, hr] with o hw hy hr
    rw [Real.norm_of_nonneg (slice_nonneg ..), abs_of_nonneg (slice_nonneg ..)]
    exact (slice_second hy hr m n).trans (elliptic hy hw o.small hr)⟩

lemma first_cost (m) :
    ordinary.Dom (slice (turn m Y) r) (√(slice Y r * slice (B.W.sectionOp Y) r)) := by
  have h : Ev (slice (turn m Y) r ^ 2 ≤ slice Y r * slice (turn m (turn m Y)) r) := by
    evt [hy, hr]; exact slice_first hy hr m
  weigh [h, t.elliptic_cost hy hr m m, slice_ev Y r, slice_ev (B.W.sectionOp Y) r]

lemma turns {G : Gauge} {c : ℋ ℝ}
    (hy' : G.Dom (slice Y r) c) (he : G.Dom (slice (B.W.sectionOp Y) r) c) :
    ∀ᶠ z in hoop r, Turns G Y z.x (c * z.b) := by
  refine (hoop_moment hy hr (G := G) (N := c) ?_).and (hoop_moment2 hy hr ?_)
  · intro m
    weigh [hy', he, t.first_cost hy hr m, slice_ev Y r, slice_ev (B.W.sectionOp Y) r]
  · intro m n
    exact (Gauge.Dom.of_ordinary (t.elliptic_cost hy hr m n)).trans he

omit hr

lemma elliptic_iff (hr : Ev (k⁻¹ ≤ r ∧ r ≤ 1)) {N : ℋ ℝ} :
    K.g.Dom (slice (B.W.sectionOp Y) r) N ↔
      ∀ m n, K.g.Dom (slice (turn m (turn n Y)) r) N := by
  have hp := bulkP hr
  refine ⟨fun h m n => (Gauge.Dom.of_ordinary (t.elliptic_cost hy hp m n)).trans h,
    fun h => hoop_dom ?_⟩
  filter_upwards [hoop_rad hp, hoop_moment2 hy hp h] with z hz h
  have he : K.g.Dom (B.W.ell z.x) 1 :=
    .of_ordinary (t.ell (bulk_of hr hz)).val
  unfold Twist.sectionOp
  est
  weigh

end Table

/-! ## In then out -/

structure Stage (K : Scale) (M : ℝ) (B : ℋ Plate) (d L b : ℋ ℝ)
    (F Y : ℋ (Bool → ScalF)) (T : ℋ ScalF) : Prop where
  t : Table K M B
  drive : Drive K B d L b F
  raw : Ev (Raw B b F Y T)

namespace Stage

variable {d L b : ℋ ℝ} {F Y : ℋ (Bool → ScalF)} {T : ℋ ScalF}
  (h : Stage K M B d L b F Y T)

local notation "road" => (Icc (b/4) 1)

include h

lemma bands : Bands K d L b := h.drive.bands

lemma halo (s : Bool) : Ev (Halo (Y s)) := by
  evt [h.raw] with hr; exact (hr.transfer s).halo

lemma haloF (s : Bool) : Ev (Halo (F s)) := by
  evt [h.drive.test s] with hf; exact .of_cpt hf.toCpt

lemma equation (s : Bool) {x : ℋ Pt} (hx : Ev (0 < rad x)) :
    Ev (B.W.gen s (Y s) =ᶠ[𝓝 x] F s) := by
  evt [h.raw, hx] with hr hx
  exact (near_lt_rad hx).mono (hr.equation s)

lemma transfer (s : Bool) : Ev (Track s (b/4) (Y s) T) := by
  evt [h.raw] with hr; exact hr.transfer s

lemma plane : Ev (PlaneData T) := by
  evt [h.transfer true] with ht; exact ht.data

lemma interval : Ev (k⁻¹ ≤ b/4 ∧ (1 : ℝ) ≤ 1) :=
  Ev.and_iff.mpr ⟨by weigh [h.bands], Ev.all le_rfl⟩

lemma start_mem : Ev ((b/4) ∈ road) := by
  evt [h.bands.tiny 1] with hb
  exact left_mem_Icc.mpr (by price only [hb])

lemma region (hr : Ev (r ∈ road)) : Ev (k⁻¹ ≤ r ∧ r ≤ 1) :=
  path_bulk h.interval hr

lemma pos (hr : Ev (r ∈ road)) : Ev (0 < r) :=
  bulkP (h.region hr)

/-- Slice bound goes through the junction if it has an equivalent
criterion on tip traces at endpoints and a transport estimate. -/
lemma both_ways (f : ℋ (Bool → ScalF)) (N : ℋ ℝ) (P : (ℋ ScalF) → Prop)
    (h0 : P 0)
    (iff_trace : ∀ (s : Bool) (r : ℋ ℝ) (g : ℋ ScalF),
      Ev (r ∈ road) → Ev (r = b/4 ∨ r = 1) → Ev (Track s r (Y s) g) →
      (K.g.Dom (slice (f s) r) N ↔ P g))
    (hf : ∀ s : Bool, Ev (Halo (f s)))
    (hc : ∀ s : Bool, ∀ᶠ z in spoke K, Ev (z.x ∈ road) →
      Feedback K (slice (B.W.gen s (f s)) z.x)
        ((1 + ε / z.x) * slice (f s) z.x) (N / z.x * z.b))
    (s : Bool) (hr : Ev (r ∈ road)) :
    K.g.Dom (slice (f s) r) N := by
  have ha := h.start_mem
  have he : Ev (1 ∈ road) := by evt [ha]; exact ⟨ha.2, le_rfl⟩
  have hi {x : ℋ ℝ} (hx : Ev (x ∈ road)) :=
    h.t.convey true (hf true) h.interval he
      ((iff_trace true 1 0 he (Ev.all (Or.inr rfl))
        (by evt [h.raw] with hh; exact hh.incoming)).mpr h0)
      (hc true) hx
  have ht s := iff_trace s _ T ha (Ev.all (Or.inl rfl)) (h.transfer s)
  cases s
  · exact h.t.convey false (hf false) h.interval ha
      ((ht false).mpr ((ht true).mp (hi ha))) (hc false) hr
  · exact hi hr

lemma size (s : Bool) (hr : Ev (r ∈ road)) :
    K.g.Dom (slice (Y s) r) (d ^ 4) := by
  refine h.both_ways Y (d ^ 4) (fun g => K.g.LTwo (areaT 3) g (d ^ 4))
    (Eventually.of_forall fun _ => Gauge.Dom.zero)
    ?_ h.halo ?_ s hr
  · intro s r g _ _ hg
    exact track_dom (G := K.g) (g := g) (f := Y s) (r := r) (s := s) (N := d^4) hg
  intro t
  refine (Size.rings (h.drive.small t)).mono fun z hz hr => ?_
  apply Feedback.of_dom
  apply hoop_dom
  refine (hoop_rad (h.pos hr)).mp (hz.mono fun p hp hx => ?_)
  have hb := bulk_of (h.region hr) hx
  apply reshape
  · evt [h.equation t (bulk_pos hb)] with he
    exact he.self_of_nhds
  weigh [hp, hx, bulk hb]

/-! ## Source cost for junction -/

lemma off (s : Bool) {x : ℋ Pt}
    (hx : Ev (rad x < 100*b ∨ L < rad x ∨ 1/4 < rad x)) :
    Ev (F s =ᶠ[𝓝 x] 0) := by
  evt [h.drive.supp s, hx] with hf hx
  rcases hx with hx | hx | hx
  · exact (near_rad_lt hx).mono
      fun y hy => hf y (.inl hy)
  · exact (near_lt_rad hx).mono
      fun y hy => hf y (.inr (.inl hy))
  · exact (near_lt_rad hx).mono
      fun y hy => hf y (.inr (.inr hy))

lemma wave_price (s : Bool) :
    ∀ᶠ z in spoke K, Ev (z.x ∈ road) → ∀ᶠ p in hoop z.x,
      K.g.Dom (grad4 (F s) p.x) (L / z.x ^ 2 * z.b * p.b) ∧
      K.g.Dom (principal B.W.G (F s) p.x) (L / z.x ^ 3 * z.b * p.b) := by
  refine (Size.rings (h.drive.wave s)).mp ?_
  refine (Size.rings (h.drive.energy s).grad).mono ?_
  intro z hg hw hr
  filter_upwards [hg, hw, hoop_rad (h.pos hr)] with p hg hw he
  by_cases hx : Ev (rad p.x ≤ L)
  · have hb := bulk (bulk_of (h.region hr) he)
    exact ⟨by weigh [hg, hx, he, hb], by weigh [hw, hx, he, hb]⟩
  · have hf := h.off s (x := p.x)
      (by evt [Ev.not_iff.mpr hx] with hx; exact .inr (.inl (not_le.mp hx)))
    exact ⟨reshape (by evt [hf]; exact grad_zero hf) Gauge.Dom.zero,
      reshape (by evt [hf]; exact principal_zero _ hf) Gauge.Dom.zero⟩

/-- Use the wave price to pay for the emission. -/
lemma load (s : Bool) :
    ∀ᶠ z in spoke K, Ev (z.x ∈ road) →
      K.g.Dom (slice (B.W.marker s (F s)) z.x) (L * z.b) ∧
      K.g.Dom (slice (B.W.emission s (F s)) z.x) (L / z.x * z.b) := by
  filter_upwards [h.wave_price s] with z hz hr
  have hx := hoop_rad (h.pos hr)
  constructor
  · apply hoop_dom
    filter_upwards [hz hr, hx] with p hp he
    unfold Twist.marker
    weigh [h.t.gen (!s) hp.1, he]
  · apply hoop_dom
    filter_upwards [hz hr, hx] with p hp he
    have hb := bulk_of (h.region hr) he
    have ha := h.t.split hb s (halo_reg (h.haloF s) (bulk_pos hb) 2)
    apply reshape
    · evt [bulk_pos hb, h.t.regW, h.haloF s] with hx hw hf
      rw [Twist.emission, Pi.sub_apply, Twist.derivative_marker s hw hf.reg hx,
        sub_add_eq_sub_sub_swap]
    weigh [ha, hp, h.t.gen (!s) hp.1, he, h.pos hr]

local notation "U" s:max => (B.W.junction s (F s) (Y s))

lemma haloU (s : Bool) : Ev (Halo (U s)) := by
  evt [h.t.regW, h.haloF s, h.halo s] with hw hf hy
  exact Twist.junction_halo s hw hf hy

lemma haloMarker (s : Bool) : Ev (Halo (B.W.marker s (F s))) := by
  evt [h.t.regW, h.haloF s] with hw hf; exact Twist.marker_halo s hw hf

lemma section_link (s : Bool) (hr : Ev (0 < r)) :
    ordinary.Dom (slice (B.W.sectionOp (Y s)) r)
      (slice (U s) r + slice (B.W.marker s (F s)) r) := by
  apply hoop_dom
  filter_upwards [hoop_budget hr (h.haloU s), hoop_budget hr (h.haloMarker s)] with z hu hm
  have he : Ev (B.W.sectionOp (Y s) z.x = (U s) z.x + B.W.marker s (F s) z.x) :=
    Ev.all (sub_add_cancel _ _).symm
  weigh [hu, hm, he, slice_ev (U s) r, slice_ev (B.W.marker s (F s)) r]

/-- Junction source. The Gronwall feedback term pays for the commutator,
via elliptic control back through the section link. -/
lemma feedback (s : Bool) :
    ∀ᶠ z in spoke K, Ev (z.x ∈ road) →
      Feedback K (slice (B.W.gen s (U s)) z.x)
        ((1 + ε / z.x) * slice (U s) z.x) (L / z.x * z.b) := by
  filter_upwards [spoke_one K, h.load s] with z ho hz hr
  have hb := h.region hr
  have hp := h.pos hr
  have sy := slice_ev (Y s) z.x
  have se := slice_ev (B.W.emission s (F s)) z.x
  have sm := slice_ev (B.W.marker s (F s)) z.x
  have su := slice_ev (U s) z.x
  refine ⟨slice (B.W.emission s (F s)) z.x +
    (1 + ε / z.x) * (slice (B.W.marker s (F s)) z.x + slice (Y s) z.x), ?_, ?_⟩
  · weigh [hb, hz hr, h.size s hr, h.bands, ho (Ev.and_iff.mp hb).2]
  have he : Ev (Halo (B.W.emission s (F s))) := by
    evt [h.t.regW, h.haloF s] with hw hf; exact Twist.emission_halo s hw hf
  apply hoop_dom
  have ha : ∀ᶠ p in hoop z.x, Turns ordinary (Y s) p.x
      ((slice (Y s) z.x + slice (B.W.sectionOp (Y s)) z.x) * p.b) := by
    apply h.t.turns (h.halo s) hp <;> weigh [sy, slice_ev (B.W.sectionOp (Y s)) z.x]
  filter_upwards [hoop_rad hp, hoop_budget hp he, ha] with p hr he ha
  have hb := bulk_of hb hr
  have hx := bulk_pos hb
  apply reshape
  · evt [h.t.regW, h.haloF s, h.halo s, hx, h.equation s hx] with hw hf hy hx eq
    exact Twist.derivative_junction s hw hf hy hx eq
  have hc := h.t.comm_section hb s (halo_reg (h.halo s) hx 3) ha.1 ha.2
  weigh [hc, he, h.section_link s hp, sy, se, sm, su, hp, hr]

lemma endpoint (s : Bool) (hr : Ev (r ∈ road)) (hend : Ev (r = b/4 ∨ r = 1)) :
    Ev (slice (U s) r = slice (B.W.sectionOp (Y s)) r) := by
  have hc : Ev (∀ x, rad x = r → F s =ᶠ[𝓝 x] 0) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    apply h.off
    evt [hx, hend, h.bands.scales] with hx hend hb
    price only [hx, hend, hb.2]
  evt [h.pos hr, hc] with hr hc
  unfold slice norm2
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_areaT 3] with z hz
  have hf := hc _ (rad_scale hz hr)
  rw [Twist.junction, Pi.sub_apply, Twist.marker, B.W.gen_congr _ hf, Twist.gen_fderiv]
  simp

/-- Uniform slice bound for the junction. -/
lemma angular (s : Bool) (hr : Ev (r ∈ road)) :
    K.g.Dom (slice (U s) r) L := by
  refine h.both_ways (fun s => U s) L
    (fun g => ∀ m n, K.g.LTwo (areaT 3) (turn m (turn n g)) L)
    ?_ ?_ h.haloU h.feedback s hr
  · intro m n
    refine Eventually.of_forall fun z => ?_
    apply reshape
    · evt []
      have he : turn n (0 : ScalF) = fun _ => 0 := funext fun _ => turn_const ..
      rw [he, turn_const]
    exact .zero
  · intro s r g hr he ht
    change K.g.Dom (slice (U s) r) L ↔ _
    have e := h.endpoint s hr he
    refine Iff.trans (b := K.g.Dom (slice (B.W.sectionOp (Y s)) r) L)
      ⟨fun hu => hu.congr e, fun hu => reshape e hu⟩ ?_
    rw [h.t.elliptic_iff (h.halo s) (h.region hr)]
    refine forall_congr' fun m => forall_congr' fun n => ?_
    apply track_dom (s := s)
    evt [ht]
    exact (ht.angular n).angular m

lemma angle_load (s : Bool) :
    ∀ᶠ z in spoke K, Ev (z.x ∈ road) →
      ∀ᶠ p in hoop z.x, Turns K.g (Y s) p.x (L * z.b * p.b) := by
  filter_upwards [h.load s, spoke_one K] with z hz ho hr
  have ho := ho (by evt [hr]; exact hr.2)
  have hp := h.pos hr
  apply h.t.turns (h.halo s) hp
  · weigh [h.size s hr, ho, h.bands]
  · weigh [h.section_link s hp, (hz hr).1, h.angular s hr, ho]

lemma tip_norm : TipNorm K d L T := by
  have hr := h.start_mem
  have hp := h.pos hr
  have hv := h.size true hr
  have hang := (h.angular true hr).congr (h.endpoint true hr (Ev.all (Or.inl rfl)))
  have ht := h.transfer true
  refine ⟨(track_dom ht).mp hv, fun m => ?_, fun m n => ?_⟩
  · have he : Ev (Track true (b/4) (turn m (Y true)) (turn m T)) := by
      evt [ht]; exact ht.angular m
    apply (track_dom he).mp
    weigh [h.t.first_cost (h.halo true) hp m, hv, hang, h.bands,
      slice_ev (Y true) (b/4), slice_ev (B.W.sectionOp (Y true)) (b/4)]
  · have he : Ev (Track true (b/4) (turn m (turn n (Y true))) (turn m (turn n T))) := by
      evt [ht]; exact (ht.angular n).angular m
    exact (track_dom he).mp
      ((h.t.elliptic_iff (h.halo true) (h.region hr)).mp hang m n)

/-! ## Time derivative -/

lemma halo_time (s : Bool) : Ev (Halo (pd 0 (Y s))) := by
  evt [h.halo s] with hy; exact hy.pd_halo _

lemma time (s : Bool) (hr : Ev (r ∈ road)) :
    K.g.Dom (slice (pd 0 (Y s)) r) 1 := by
  refine h.both_ways (fun s => pd 0 (Y s)) 1
    (fun g => K.g.LTwo (areaT 3) (pd 0 g) 1)
    (Eventually.of_forall fun z => reshape (Ev.all (pd_const ..)) Gauge.Dom.zero)
    ?_ h.halo_time ?_ s hr
  · intro s r g _ _ hg
    apply track_dom (s := s)
    evt [hg]; exact hg.time
  intro s
  refine (h.angle_load s).mp ((Size.rings ((h.drive.energy s).pd 0)).mono ?_)
  intro z hd hz hr
  apply Feedback.of_dom
  apply hoop_dom
  have hb := h.region hr
  filter_upwards [hd, hoop_rad (h.pos hr), hz hr] with p hd he ha
  have hx := bulk_of hb he
  have e : Ev (pd 0 (B.W.gen s (Y s)) p.x = pd 0 (F s) p.x) := by
    evt [h.equation s (bulk_pos hx)] with eq; exact pd_congr 0 eq
  have hc := h.t.comm_time hx s (halo_reg (h.halo s) (bulk_pos hx) 2) ha.1
  weigh! [hc, e, hd, h.bands, hb, he, bulk hx]

lemma tip_time : K.g.LTwo (areaT 3) (pd 0 T) 1 := by
  have he : Ev (Track true (b/4) (pd 0 (Y true)) (pd 0 T)) := by
    evt [h.transfer true] with ht; exact ht.time
  exact (track_dom he).mp (h.time true h.start_mem)

/-! ## Gradient and wave -/

variable (K) in
def TameAt (B : ℋ Plate) (d L : ℋ ℝ)
    (f : ℋ ScalF) (x : ℋ Pt) (c : ℋ ℝ) :=
  K.g.Dom (f x) (d ^ 4 * c) ∧
  K.g.Dom (grad4 f x) ((L + rho k x) / rho k x * c) ∧
  K.g.Dom (principal B.W.G f x) ((L + rho k x) / rho k x ^ 2 * c)

lemma tame_raw (s : Bool) :
    ∀ᶠ z in spoke K, Ev (z.x ∈ road) →
      ∀ᶠ p in hoop z.x, TameAt K B d L (Y s) p.x (z.b * p.b) := by
  refine (h.angle_load s).mp ((spoke_one K).mp
    ((Size.rings (h.drive.energy s).val).mp
      ((Size.rings (h.drive.energy s).grad).mono ?_)))
  intro z hd hf ho hz hr
  have hp := h.pos hr
  have hb := h.region hr
  have ho := ho (Ev.and_iff.mp hb).2
  have hv := h.size s hr
  have hs := hz hr
  have hy := h.halo s
  filter_upwards [hs, hoop_of hp hy hv, hoop_of hp (h.halo_time s) (h.time s hr),
    hoop_rad hp, hf, hd] with p ha hv ht he hf hd
  refine ⟨by weigh [hv, ho], ?_⟩
  have hx := bulk_of hb he
  have eq := h.equation s (bulk_pos hx)
  have rb := bulk hx
  have hL := (Ev.and_iff.mp h.bands.scales).1
  have hg : K.g.Dom (grad4 (Y s) p.x)
      ((L + rho k p.x) * (z.b * p.b) / rad p.x) := by
    apply h.t.gradient_from_motion hx s
    · intro m; weigh [ha.1 m, hL, rb]
    · weigh! [ht, hL, rb, ho]
    · apply reshape
      · evt [eq]; exact eq.self_of_nhds
      weigh [hf, hL, rb]
  refine ⟨hg.trans (by weigh [rb]),
    (h.t.principal_from_motion hx s (halo_reg hy (bulk_pos hx) 2) ?_ hg ?_).trans
      (by weigh [rb])⟩
  · intro m n; weigh [ha.2 m n, hL, rb]
  · apply reshape
    · evt [eq]; exact grad_congr eq
    weigh [hd, hL, rb]

/-! ## Comparison to the tip trace -/

lemma send (s : Bool) : Ev (Halo (T ∘ sonde s)) := by
  evt [h.plane] with ht; exact send_halo s ht

lemma turn_tip (s : Bool) (hp : Ev (0 < r)) :
    ∀ᶠ p in hoop r, ∀ m,
      K.g.Dom (turn m (T ∘ sonde s) p.x) (d ^ 2 * p.b) := by
  apply hoop_moment (h.send s) hp
  intro m
  have he : Ev (Track s r (turn m (T ∘ sonde s)) (turn m T)) := by
    evt [hp, h.plane] with hp ht
    exact (send_track _ hp ht).angular m
  exact (track_dom he).mpr (h.tip_norm.first m)

/-- Develop a little from the transfer end. Since F vanishes here, compare
to flat transport: the cost is just the (small) angular drift applied
to the (controlled) angular derivative of the sent trace. -/
lemma compare (s : Bool) (hr : Ev (r ∈ Icc (b/4) (2*b))) :
    K.g.Dom (slice (fun x => Y s x - (T ∘ sonde s) x) r) (d * ε ^ 2) := by
  have hb : Ev (k⁻¹ ≤ b/4 ∧ 2*b ≤ 1) := by
    evt [h.interval, h.bands.tiny 2] with he ht; exact ⟨he.1, ht.le⟩
  refine h.t.convey_hoop s ?_ hb (start := b/4) ?_ ?_ ?_ hr
  · evt [h.halo s, h.send s] with hy ht; exact hy.sub ht
  · evt [hr]; exact ⟨le_rfl, hr.1.trans hr.2⟩
  · apply hoop_dom
    filter_upwards [hoop_rad (h.pos h.start_mem)] with z hz
    apply reshape
    · evt [hz, h.transfer s] with hz ht
      exact sub_eq_zero.mpr (ht.at_radius hz)
    exact .zero
  refine (spoke_one K).mono ?_
  intro z ho hz
  have hw := path_bulk hb hz
  have hp := bulkP hw
  have ho := ho (Ev.and_iff.mp hw).2
  filter_upwards [hoop_rad hp, h.turn_tip s hp] with p he ha
  have hx := bulk_of hw he
  have hp := bulk_pos hx
  have hf := h.off s (x := p.x) (by
    evt [hz, he, h.bands.scales] with hz he hs
    left; price only [hz.2, he, hs.2])
  apply reshape
  · evt [h.halo s, h.equation s hp, h.send s, h.plane, hp, hf] with hy eq hu ht hp hf
    rw [B.W.gen_sub s ((hy.reg _ hp).lower le_top) ((hu.reg _ hp).lower le_top),
      eq.self_of_nhds, hf.self_of_nhds, Pi.zero_apply, zero_sub, gen_send _ _ ht hp]
  est [(h.t.v_sharp hx s).val]
  have hb' : Ev (z.x ≤ 2*b) := by evt [hz]; exact hz.2
  weigh [h.bands, hb', he, ho, hp]

/-! ## Restricting to the useful annulus -/

def clipped (b : ℝ) (f : ScalF) := belt (b/2) (1/2) f

omit h in
lemma clip_zero {b : ℝ} (hb : 0 < b) (f : ScalF) {x : Pt}
    (hx : rad x ∉ Icc (b/4) 1) : clipped b f =ᶠ[𝓝 x] 0 := by
  rw [mem_Icc] at hx
  exact belt_zero (by positivity) (by norm_num) f (by price only [hx, hb])

omit h in
lemma clip_eq {b : ℝ} (hb : 0 < b) (f : ScalF) {x : Pt}
    (hx : 3/4*b ≤ rad x) (hx' : rad x ≤ 2/5) :
    clipped b f =ᶠ[𝓝 x] f := by
  exact belt_open (by positivity) (by norm_num) f (by price only [hx, hb]) (by price only [hx'])

lemma clip_cost (s : Bool) {x : ℋ Pt} {c : ℋ ℝ} (hx : Ev (0 < rad x))
    (ht : TameAt K B d L (Y s) x c) :
    TameAt K B d L (clipped b (Y s)) x c := by
  have h₁ : Ev (k⁻¹ ≤ b/2 ∧ b/2 ≤ 1) :=
    Ev.and_iff.mpr ⟨by weigh [h.bands], by weigh [h.bands]⟩
  have h₂ : Ev (k⁻¹ ≤ 1/2 ∧ (1 : ℝ)/2 ≤ 1) :=
    Ev.and_iff.mpr ⟨by weigh, Ev.all (by norm_num)⟩
  have hs : K.g.Sym ⊤ (band (b/2) (1/2)) x (con k x) 1 := by
    exact sym_band h₁ h₂ x
  have hv := hs.val
  have hg := hs.con_grad.val
  have hh := hs.con_hes.val
  have hG : K.g.Dom (B.W.G x) 1 := .of_ordinary (h.t.G x).val
  obtain ⟨hy, hd, hp⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · unfold clipped
    exact (hv.smul hy).trans (by weigh)
  · apply reshape
    · evt [halo_reg (h.halo s) hx 1] with hy
      exact funext fun i => pd_smul i ((band_smooth _ _ _).diff le_top) hy.diff1
    est
    weigh [h.bands, radial K x]
  · apply reshape
    · evt [halo_reg (h.halo s) hx 2] with hy
      exact principal_smul _ ((band_smooth _ _ _).lower le_top) hy
    est
    weigh [h.bands, radial K x]

lemma clipped_tame (s : Bool) :
    ∀ᶠ z in spoke K, ∀ᶠ p in hoop z.x,
      TameAt K B d L (clipped b (Y s)) p.x (z.b * p.b) := by
  refine (h.tame_raw s).mp ((spoke_pos K).mono ?_)
  intro z hz ht
  by_cases hr : Ev (z.x ∈ road)
  · refine (ht hr).mp ((hoop_rad hz).mono fun p he ht => h.clip_cost _ ?_ ht)
    evt [he, hz]; rwa [he]
  · refine (hoop_rad hz).mono fun p he => ?_
    have he : Ev (clipped b (Y s) =ᶠ[𝓝 p.x] 0) := by
      evt [he, Ev.not_iff.mpr hr, h.bands.scales] with he hr hb
      apply clip_zero hb.2
      rwa [he]
    exact ⟨reshape (by evt [he]; exact he.self_of_nhds) Gauge.Dom.zero,
      reshape (by evt [he]; exact grad_zero he) Gauge.Dom.zero,
      reshape (by evt [he]; exact principal_zero _ he) Gauge.Dom.zero⟩

lemma clip_test (s : Bool) : Ev (Test B.tau (clipped b (Y s))) := by
  evt [h.halo s, h.bands.scales, h.raw, h.t.ok] with hy hb hr ok
  refine ⟨hy.belt_cpt (half_pos hb.2) (by norm_num), fun x hx => ?_⟩
  filter_upwards [ok.clock.continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hτ
  by_cases hy : rad y ∈ Icc (b/4) 1
  · rw [clipped, belt, hr.past s y hy.1 hτ]; exact smul_zero _
  · exact (clip_zero hb.2 _ hy).self_of_nhds

lemma clip_reg (s : Bool) : Ev (Regular (clipped b (Y s))) := by
  evt [h.clip_test s] with ht
  exact (Halo.of_cpt ht.toCpt).reg

lemma profile : Profile K B d L b F (fun s => clipped b (Y s)) T where
  test := h.clip_test
  equation s := by
    evt [h.raw, h.bands.scales] with hr hb
    intro x hx hx'
    rw [B.W.gen_congr s (clip_eq hb.2 (Y s) hx hx')]
    exact hr.equation _ _ ((mul_pos (by norm_num) hb.2).trans_le hx)
  size s :=
    size_rings (h.clip_reg s) (Ev.all continuous_const)
      ((h.clipped_tame s).mono fun _ ht => ht.mono fun _ hu => hu.1)
  grad s := by
    refine size_rings ?_ ?_
      ((h.clipped_tame s).mono fun _ ht => ht.mono fun _ hu => hu.2.1)
    · evt [h.clip_reg s] with hf; intro x hx; unfold grad4; est
    · evt []
      exact (continuous_const.add (rho_cont k)).div (rho_cont k)
        (fun x => (rho_pos K.pos x).ne')
  wave s := by
    refine size_rings ?_ ?_
      ((h.clipped_tame s).mono fun _ ht => ht.mono fun _ hu => hu.2.2)
    · evt [h.clip_reg s, h.t.regW] with hf hw; intro x hx; unfold Robust.principal; est
    · evt []
      exact (continuous_const.add (rho_cont k)).div ((rho_cont k).pow _)
        (fun x => pow_ne_zero _ (rho_pos K.pos x).ne')
  tip := h.plane
  delay := by evt [h.raw] with hr; exact hr.delay
  angle := h.tip_norm
  time := h.tip_time
  join s {r} hr := by
    have hb := h.bands.scales
    have hp : Ev (0 < r) := by weigh [hr, hb]
    have cmp := h.compare s (r := r) (by
      evt [hr, hb]
      exact ⟨by price only [hr, hb], hr.2⟩)
    refine (hoop_of hp ?_ cmp).mp ((hoop_rad hp).mono ?_)
    · evt [h.halo s, h.send s] with hy ht; exact hy.sub ht
    · intro p he hc
      refine reshape ?_ hc
      evt [hr, h.bands.tiny 5, hb, he] with hr hn hb he
      rw [(clip_eq (x := p.x) hb.2 _
        (by price only [he, hr, hb]) (by price only [he, hr, hn])).self_of_nhds]
      rfl

end Stage

/-- Profiles for incoming and outgoing corrections, clipped outside
useful radii but not yet mollified. -/
public theorem Table.profiles (t : Table K M B) {d L b : ℋ ℝ}
    {F : ℋ (Bool → ScalF)} (h : Drive K B d L b F) :
    ∃ (Y : ℋ (Bool → ScalF)) (T : ℋ ScalF), Profile K B d L b F Y T := by
  have hs : Ev (∃ Y T, Raw B b F Y T) := by
    evt [t.ok, h.bands.scales, ev_bool h.test, h.supp true] with o hb ht hs
    exact solve_raw o hb.2 ht fun x hx => hs x (hx.imp_right Or.inr)
  obtain ⟨Y, hY⟩ := Ev.exists_iff.mp hs
  obtain ⟨T, hT⟩ := Ev.exists_iff.mp hY
  have he : Stage K M B d L b F Y T := ⟨t, h, hT⟩
  exact ⟨_, T, he.profile⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
