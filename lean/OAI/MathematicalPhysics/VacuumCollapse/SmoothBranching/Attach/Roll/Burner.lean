module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Expansion repair on the plateau

In support of splicing onto an expanding connector, we have to repair
the splice region, propagating independently into both chambers away
from the rim. This is the part of that repair using expansion stability:
start a long way back and propagate at least until time zero, with
errors becoming very small. We do this with the high-order stable
reduction systems (Ha); for I we run in reverse time.

* Prepare the inverse: `ready_west`, `ready_east`.
* Recover the vacuum equations when using it.
* Estimates and assembly, giving `Ready.turns`.

See also Id2, Ir, Ak.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Burner

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Ha EAlg
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "W" => Ground PDE.Ein.Settings

section

/-!
## Getting a burner

Start with the expansion equipment on a chamber, including linear
stability (east: Guard, west: GuardR). We specialize nonlinear stability
to the following situation:
* tests near this periodic system, with field, local settings and
  allocator input perturbed;
* correct for an acceleration forcing, short in time;
* preserve a homogeneous inflow strip of selected width, so that we'll
  be able to keep the metric unchanged up through the rim.

For any such strip, `Entry` lets us use the nonlinear reactor. To get
all constants and decay rates, we test with data at positive
infinitesimal distance and a sufficiently slow exponential decay.

See Id2, Ir.
-/

open Micro Ultra Ground Ha.Reactor

variable {b : Burner} {s : Side} {m k γ : ℕ} {D P σ r : ℝ}

private def shop (s : Side) (r σ : ℝ) :=
  match s with
  | .east => shopEAt r (rim + σ)
  | .west => shopR (rim - σ)

private def area (s : Side) : Set (V 3) :=
  match s with
  | .east => ke 0.192
  | .west => ki

private theorem inner_static (s : Side) (r σ t : ℝ) :
    (shop s r σ).inner t = (shop s r σ).inner 0 := by cases s <;> rfl

private theorem inner_open (s : Side) (r σ : ℝ) :
    IsOpen ((shop s r σ).inner 0) := by
  cases s
  · exact (tor_outer _).isOpen
  · exact (tor_ball _).isOpen

private theorem inner_cube {z : V 4} (hz : sp z ∈ cube) (s : Side) (r σ : ℝ) :
    sp z ∈ (shop s r σ).inner (z 0) ↔ s.dist z < σ := by
  cases s
  · change sp z ∈ outer _ ↔ rim - rad (sp z) < σ
    rw [mem_outer, torRad_eq hz, sub_lt_comm]
  · change sp z ∈ ball _ ↔ rad (sp z) - rim < σ
    rw [mem_ball, torRad_eq hz, sub_lt_iff_lt_add']

private theorem inner_per {x : V 3} {t : ℝ} (hx : x ∈ (shop s r σ).inner t) (n) :
    x + Micro.grid n ∈ (shop s r σ).inner t := by
  cases s
  · change _ ∈ outer _; rw [mem_outer, torRad_per]; exact mem_outer.mp hx
  · change _ ∈ ball _; rw [mem_ball, torRad_per]; exact mem_ball.mp hx

private theorem shop_safe {u : U} (hu : ∀ t, TPer (u t)) (r : ℝ) :
    (∀ t, (shop b.side r σ).Safe t (u t)) ↔ b.Safe σ u := by
  constructor
  · exact fun h _ hz hlt => h _ _ ((inner_cube hz _ _ _).mpr hlt)
  intro h t x hx
  obtain ⟨n, hn⟩ := exists_grid_cube x
  rw [← hu t x n]
  have hz : sp (tx t (x + Micro.grid n)) ∈ cube := by simpa using hn
  simpa using h _ hz ((inner_cube hz _ r _).mp (by simpa using inner_per hx n))

private theorem area_deck {z : V 4} (hz : z ∈ b.deck) : sp z ∈ area b.side := by
  have hd := hz.1
  cases he : b.side <;> simp only [he, Side.dist, R] at hd <;> unfold rim at hd
  · change rad _ ≤ _; linarith only [hd]
  · exact ⟨by linarith only [hd], hz.2⟩

private theorem area_out {x : V 3} (hx : x ∈ area s) (hr : 0.192 < r) (σ : ℝ) :
    x ∈ (shop s r σ).out := by
  cases s
  · trivial
  · exact mem_ball.mpr (((torRad_le _).trans hx.2).trans_lt hr)

/-- Equipment robust against small perturbations with shop fixed. -/
private structure Hearth (b : Burner) (m γ : ℕ) (P r σ η : ℝ) : Prop where
  pos : 0 < η
  rad : 0.192 < r
  work : Working γ P ⟨shop b.side r σ, b.setup.expand b.xi, b.q⟩ (high m)
  sensors : ∀ z ∈ b.setup.sensors, sp z ∈ area b.side
  ready (v : U) : (∀ t x, ‖v t x - b.q t x‖ < η) → Ha.Ready γ (area b.side) v
  strip (v : U) : (∀ t x, ‖v t x - b.q t x‖ < η) → (∀ t, TPer (v t)) →
    Shop.Past (optic γ v) univ (shop b.side r σ).inner

private structure Trial where
  S : W
  χ : Slots ℝ
  u : U
  δ : ℝ
  a : ℝ
  f : U
  deriving Inhabited

private structure Placed (b : Burner) (m : ℕ) (D σ ε : ℝ) (p : Trial) : Prop where
  reg : Profile (high m) p.S
  settings : Iso (high m) univ (p.S - b.setup.localS) ε
  slots (n i) : ‖p.χ n i - b.xi n i‖ ≤ ε
  per (t) : TPer (p.u t)
  close : Iso (high m) univ (p.u - b.q) ε
  delta : p.δ ∈ Ioc 0 ε
  source (t) : TPer (p.f t)
  bound : Iso (high m) univ p.f p.δ
  safe : b.Safe σ p.f
  time (t) : t ∉ Icc p.a (p.a + D) → p.f t = 0

variable {p : Trial} {η ε : ℝ}

private theorem placed_shape (h : Shape (high m) (b.setup.expand b.xi))
    (hp : Placed b m D σ ε p) : Shape (high m) (b.scene p.S p.χ) := by
  obtain ⟨pad, hpad, ht⟩ := h.timed
  exact ⟨⟨{ h.smooth.setup with localS := hp.reg }, h.smooth.paint⟩,
    ⟨pad, hpad, ⟨{ht.setup with}, ht.recv, ht.send⟩⟩, h.span_pos⟩

private theorem iso_prod {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Ground (E × F)} :
    Iso k univ (fun t x => (u t x).1) ε → Iso k univ (fun t x => (u t x).2) ε → Iso k univ u ε := by
  simp only [← IsoOn_univ, IsoOn_prod_iff]; exact fun h h' => ⟨h, h'⟩

set_option synthInstance.maxSize 512 in
private theorem placed_sheet (hp : Placed b m D σ ε p) :
    Score (high m) ((b.scene p.S p.χ).sheet - (b.setup.expand b.xi).sheet) ε := by
  have he : 0 ≤ ε := hp.delta.1.le.trans hp.delta.2
  refine ⟨⟨he, fun i => iso_prod hp.settings ?_⟩, ?_,
    ⟨he, fun i => ?_⟩, ⟨he, fun n => ⟨he, hp.slots n⟩⟩⟩
  · apply Iso_congr (Iso_valid.zero_of_nonneg he)
    intro t _
    funext x
    exact (sub_self _).symm
  · apply Iso_congr (Iso_valid.zero_of_nonneg he)
    intro t _
    exact (sub_self _).symm
  · change ‖(0 : ℝ) - 0‖ ≤ ε
    simpa using he

private def unit (b : Burner) (r σ : ℝ) (p : Trial) : Cell :=
  ⟨shop b.side r σ, b.scene p.S p.χ, p.u⟩

set_option synthInstance.maxSize 512 in
private theorem lit {e : Hy ℝ} {p : Hy Trial} (h : Hearth b m γ P r σ η) (he : e ≺₀ 1)
    (hp : Ev (Placed b m D σ e p)) :
    Lit γ P ⟨shop b.side r σ, b.setup.expand b.xi, b.q⟩ (high m) (unit b r σ p) := by
  constructor
  · constructor
    · refine ⟨.of_forall rfl, fun x hx y hy n => ?_⟩
      have hy' : Ev (y ∈ (shop b.side r σ).inner 0) :=
        hy.ev ((inner_open b.side r σ).mem_nhds hx)
      filter_upwards [hy'] with i hyi
      exact (inner_static _ _ _ (n * P)).symm ▸ hyi
    · filter_upwards [hp] with _ hi using placed_shape h.work.hub.shape hi
    · exact .of_forall ⟨rfl, rfl, rfl, rfl⟩
    · filter_upwards [hp] with _ hi using fun t _ => hi.per t
    · refine ⟨e, ?_, Budget.little_base.mpr he⟩
      filter_upwards [hp] with _ hi using placed_sheet hi
    · refine ⟨e, ?_, Budget.little_base.mpr he⟩
      filter_upwards [hp] with _ hi using hi.close
  · filter_upwards [hp, he (half_pos h.pos)] with _ hi hei
    rw [abs_one, mul_one] at hei
    have slt := (le_abs_self e).trans hei |>.trans_lt (half_lt_self h.pos)
    have q := h.work.hub.equipped
    exact ⟨q.good,
      h.strip _ (fun _ x => (Iso_eval hi.close trivial x).trans_lt slt) hi.per, q.quiet⟩

private def tail (D N t : ℝ) :=
  N * min 1 (Real.exp (N⁻¹ * (D+1-t)))

private theorem tail_range {N : ℝ} (h : 0 ≤ N) (t) : tail D N t ∈ Icc 0 N := by
  unfold tail
  exact ⟨by positivity, mul_le_of_le_one_right h (min_le_left ..)⟩

private theorem tail_decay {N : ℝ} (h : 0 < N) : Tendsto (tail D N) atTop (𝓝 0) := by
  unfold tail
  have ht : Tendsto (fun t => N⁻¹ * (D+1-t)) atTop atBot :=
    (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot).const_mul_atBot (by positivity)
  simpa using
    (tendsto_const_nhds (x := (1 : ℝ)) |>.min (Real.tendsto_exp_atBot.comp ht)).const_mul N

private theorem ev_tail {N a δ : Hy ℝ} {w : Hy U} {c : ℝ}
    (hN : Near atTop N) (hd : Ev (0 ≤ δ)) (hc : 0 < c)
    (hu : w ≲g[Iso k univ] δ)
    (hv : ∀ y : Hy ℝ, w ≲g[Iso k (Ici y)] (δ * Real.exp (c * (a+D+1-y)))) :
    Ev (∀ y, Iso k (Ici y) w (tail D N (y - a) * δ)) := by
  refine ev_forall.mpr fun y => ?_
  obtain ⟨s, hs, hsu⟩ := hu
  obtain ⟨t, ht, htv⟩ := hv y
  obtain ⟨C, Cpos, hc'⟩ := Budget.bound_base.mp hsu
  obtain ⟨L, _, hl'⟩ := Budget.bound_base.mp htv
  have big := near_atTop.mp hN
  filter_upwards [hd, hs, ht, hc', hl', big C, big L, big c⁻¹]
    with _ di si ti cs lt CN LN cN
  have iN : 0 ≤ N := (Cpos.trans_le CN).le
  have ci : _ ≤ c := (inv_le_inv₀ (Cpos.trans_le CN) (inv_pos.mpr hc)).mpr cN |>.trans
    (inv_inv c).le
  rw [abs_of_nonneg di] at cs
  rw [abs_of_nonneg (mul_nonneg di (Real.exp_pos _).le)] at lt
  rw [tail, show D+1 - (y-a) = a+D+1-y by ring]
  rcases le_total 0 (a+D+1-y) with h|h
  · rw [min_eq_left (Real.one_le_exp (mul_nonneg (inv_nonneg.mpr iN) h)), mul_one]
    exact Iso_valid.mono (Iso_mono si (subset_univ _))
      ((le_abs_self s).trans (cs.trans (mul_le_mul_of_nonneg_right CN di)))
  · rw [min_eq_right (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr iN) h))]
    apply Iso_valid.mono ti
    rw [mul_right_comm, mul_assoc]
    exact (le_abs_self t).trans (lt.trans (mul_le_mul LN
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ci h)) di)
      (mul_nonneg di (Real.exp_pos _).le) iN))

private structure Win (b : Burner) (m : ℕ) (D P σ N : ℝ) (p : Trial) (v : U) : Prop where
  profile : Profile (firm m) v
  safe : b.Safe σ v
  early : ∀ t < p.a - P, v t = 0
  bound (z) : jnorm (firm m) v.uncurry z ≤ tail D N (z 0 - p.a) * p.δ
  solves : EqOn ((b.scene p.S p.χ).F (p.u + v)).uncurry
    ((b.scene p.S p.χ).F p.u + p.f).uncurry b.deck

private theorem win [ClipAPI] {v : U} {N : ℝ} (h : Hearth b m γ P r σ η)
    (hp : Placed b m D σ ε p) (he : ε < η/2)
    (hv : Corr γ (unit b r σ p) p.f v)
    (ht : Retarded P p.f v)
    (hv₀ : Iso (high m - 100) univ v (η/2))
    (hv₁ : ∀ y, Iso (high m - 100) (Ici y) v (tail D N (y - p.a) * p.δ)) :
    Win b m D P σ N p v := by
  have km : firm m + 1 ≤ high m - 100 := by
    have := h.work.level
    unfold firm high at *; omega
  have vc := Iso_class (Iso_of_le hv₀ km) isOpen_univ
  have vp (t) := hv.per t trivial
  have hP : 0 < P := lt_of_lt_of_le zero_lt_one h.work.hub.one
  refine ⟨⟨contDiff_iff_contDiffAt.mpr ?_, vp⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    simpa using vc (z 0) trivial (sp z)
  · exact (shop_safe vp r).mp fun t => (hv.fits t trivial).1.2
  · intro t hit
    refine ht ⌈t/P⌉ (fun t' hi => hp.time t' ?_) _ ((div_le_iff₀ hP).mp (Int.le_ceil _))
    intro hi'
    have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (t/P)) hP
    rw [add_mul, div_mul_cancel₀ _ hP.ne', one_mul] at this
    exact not_lt_of_ge (hi'.1.trans hi) (this.trans ((lt_sub_iff_add_lt).mp hit))
  · intro z
    have hs : Span (Ici (z 0)) := ⟨convex_Ici _, by
      obtain ⟨u, hu⟩ := exists_gt (z 0)
      exact ⟨_, self_mem_Ici, u, hu.le, hu.ne⟩⟩
    have cd : v.Class (firm m) (Ici (z 0)) := fun t _ => vc t trivial
    exact ((Iso_jnorm_iff hs cd).mp (Iso_of_le (hv₁ _) (by omega))).2 z self_mem_Ici
  · intro z hz
    have close (t x) : ‖p.u t x - b.q t x‖ < η/2 := (Iso_eval hp.close trivial x).trans_lt he
    have ru := h.ready _ (fun t x => (close t x).trans (half_lt_self h.pos))
    have rv : Ha.Ready γ (area b.side) (p.u + v) := by
      refine h.ready _ (fun t x => ?_)
      rw [Pi.add_apply, Pi.add_apply, add_sub_right_comm]
      exact (norm_add_le ..).trans_lt ((add_lt_add_of_lt_of_le
        (close t x) (Iso_eval hv₀ trivial x)).trans_eq (add_halves η))
    have hz' := area_deck hz
    let s := b.scene p.S p.χ
    have es : (clip γ).eval s (p.u + v) (z 0) (sp z) -
        (clip γ).eval s p.u (z 0) (sp z) = p.f (z 0) (sp z) :=
      hv.solves _ (area_out hz' h.rad σ)
    rw [(ClipAPI.match_ready (s := s) rv h.sensors).eval (rv (z 0) _ hz'),
      (ClipAPI.match_ready (s := s) ru h.sensors).eval (ru (z 0) _ hz')] at es
    exact sub_eq_iff_eq_add'.mp es

private theorem uniform [ClipAPI] [Reactor.API] (h : Hearth b m γ P r σ η) (D : ℝ) :
    ∀ᶠ N in atTop, ∀ p, Placed b m D σ N⁻¹ p → ∃ v, Win b m D P σ N p v := by
  refine eventually_iff_near.mpr fun N hN => ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  have inv : N⁻¹ ≺₀ 1 := by
    intro c hc
    refine hN.ev (p := fun n => |n⁻¹| ≤ c * |1|) ?_
    filter_upwards [eventually_ge_atTop c⁻¹] with n hn
    have hn' := (inv_pos.mpr hc).trans_le hn
    rw [abs_of_pos (inv_pos.mpr hn'), abs_one, mul_one]
    exact (inv_le_inv₀ hn' (inv_pos.mpr hc)).mpr hn |>.trans (inv_inv c).le
  have force : SmallForce (high m) (unit b r σ p) p.f := by
    constructor
    · filter_upwards [hp] with _ hi using
        ⟨fun t _ => hi.source t, (shop_safe hi.source r).mpr hi.safe⟩
    · refine ⟨N⁻¹, ?_, Budget.little_base.mpr inv⟩
      filter_upwards [hp] with _ hi using Iso_valid.mono hi.bound hi.delta.2
  let v : Hy U := solve γ (high m) (unit b r σ p) p.f
  have hv : SolvesWell γ P (high m) (unit b r σ p) p.f v :=
    Reactor.API.solves h.work (lit h inv hp) force
  have bd : p.f ≲g[Iso (high m) univ] p.δ :=
    ⟨p.δ, by filter_upwards [hp] with _ hi using hi.bound, Budget.bound_base.mpr (Bound.refl _)⟩
  obtain ⟨c, hc, decay⟩ := hv.decay _ bd
  have hd : Ev (0 ≤ p.δ) := by filter_upwards [hp] with _ hi using hi.delta.1.le
  have after : Ev (∀ t ≥ p.a + D + 1, p.f t = 0) := by
    filter_upwards [hp] with _ hi using fun _ ht =>
      hi.time _ (fun hj => not_lt_of_ge hj.2 ((lt_add_one _).trans_le ht))
  have tail' := ev_tail (a := p.a) (D := D) hN hd hc (hv.bound _ bd) (fun _ => decay _ _ after)
  obtain ⟨s, hs, hs'⟩ := hv.tiny
  have η2 := half_pos h.pos
  filter_upwards [hp, hv.corr, hv.retarded, tail', hs,
    Budget.little_base.mp hs' η2, inv (half_pos η2)] with _ hi hh ht htail si se ei
  rw [abs_one, mul_one] at se ei
  exact ⟨_, win h hi (((le_abs_self _).trans ei).trans_lt (half_lt_self η2))
    hh ht (Iso_valid.mono si ((le_abs_self _).trans se)) htail⟩

private theorem iso_cball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} (h : PDE.CBall k univ u.uncurry ε) : Iso k univ u ε :=
  (Iso_jnorm_iff Span.univ (fun _ _ _ => h.contDiffAt _ trivial)).mpr
    ⟨h.nonneg, fun z _ => h.bound z trivial⟩

private theorem burns [Reactor.API] [ClipAPI]
    (he : ∀ σ ∈ Ioc (0:ℝ) 0.001, ∃ γ P r η, Hearth b m γ P r σ η) : b.Burns m := by
  intro D _ σ hs
  obtain ⟨γ, P, r, η, h⟩ := he σ hs
  obtain ⟨N, hN, hN'⟩ := ((eventually_gt_atTop 0).and (uniform h D)).exists
  refine ⟨_, inv_pos.mpr hN, P, zero_le_one.trans h.work.hub.one, N, hN, tail D N,
    tail_range hN.le, tail_decay hN, ?_⟩
  intro S χ u hr hc hl _ hp hu δ hd a f hfp hb safe time
  obtain ⟨v, hv⟩ := hN' ⟨S, χ, u, δ, a, f⟩
    ⟨hr, iso_cball hc, hl, hp.per, iso_cball hu, hd, hfp.per, iso_cball hb, safe, time⟩
  exact ⟨v, hv.profile, hv.safe, hv.early, hv.bound, hv.solves⟩

public theorem ball_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} (hu : Profile k u) (hp : Function.Periodic u P) (hP : 0 < P) :
    ∃ C, PDE.CBall k univ u.uncurry C := by
  have cd : ContDiff ℝ k u.uncurry := hu.cd
  have box := (((isCompact_Icc (a := 0) (b := P)).prod isCompact_cube).image
    (txCLE 3).continuous)
  obtain ⟨C, hC⟩ := PDE.exists_cBall box (fun _ _ => cd.contDiffAt)
  refine ⟨C, hC.nonneg, fun _ _ => cd.contDiffAt, fun z _ => ?_⟩
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hP (z 0) 0).exists
  rw [zero_add] at hn
  obtain ⟨a, ha⟩ := exists_grid_cube (sp z)
  let v := tx (n • P) (Micro.grid a)
  have e : (fun y => u.uncurry (y + v)) = u.uncurry := by
    funext y
    simp [Ground.uncurry, sp_add, v, -zsmul_eq_mul]
    rw [hp.zsmul n _, hu.per _ _ a]
  rw [← e, jnorm_comp_add_right]
  exact hC.bound _ ⟨((z+v) 0, sp (z+v)), ⟨by simpa [v] using Ico_subset_Icc_self hn,
    by simpa [v, sp_add] using ha⟩, tx_sp (z+v)⟩

public theorem iso_period {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} (hu : Profile k u) (hp : Function.Periodic u P) (hP : 0 < P) :
    (Iso k univ).mem u :=
  (ball_period hu hp hP).imp fun _ h => iso_cball h

private def orient : Side → ℝ
  | .east => 1
  | .west => -1

private def window (s : Side) (σ : ℝ) : ℝ :=
  match s with
  | .east => rim + σ
  | .west => rim - σ

private theorem window_bounds (s : Side) (hs : σ ∈ Ioc (0:ℝ) 0.001) :
    window s σ ∈ Icc 0.124 0.126 := by
  cases s <;> constructor <;> simp only [window, rim] <;> linarith only [hs.1, hs.2]

private theorem pack [ClipAPI] [PanelAPI] (hr : 0.192 < r)
    (work : Working γ P ⟨shop b.side r σ, b.setup.expand b.xi, b.q⟩ (high m))
    (hs : σ ∈ Ioc (0:ℝ) 0.001)
    (sensor : ∀ z ∈ b.setup.sensors, sp z ∈ area b.side)
    (hc : Continuous b.q.uncurry)
    (hrd : Ha.Ready γ (area b.side) b.q)
    (rim_flux : ∀ z, rad (sp z) ∈ Icc 0.124 0.126 →
      (Cone.ofSlice (met b.q z)).temporal (orient b.side • grad R z)) :
    ∃ η, Hearth b m γ P r σ η := by
  have hP := lt_of_lt_of_le zero_lt_one work.hub.one
  have box : IsCompact (area b.side) := by
    cases b.side
    · exact isCompact_ki
    · exact isCompact_ke _
  have hp : Function.Periodic b.q P := work.hub.period.u
  obtain ⟨d, hd, ready⟩ := ClipAPI.ready_open box hc hP hp hrd
  have hb := window_bounds b.side hs
  have lo : 0 < window b.side σ := lt_of_lt_of_le (by norm_num) hb.1
  have hi : window b.side σ < 1/2 := lt_of_le_of_lt hb.2 (by norm_num)
  have sub {x} (hx : rad x ∈ ({window b.side σ} : Set ℝ)) : x ∈ area b.side := by
    have bd : rad x ∈ Icc 0.124 0.126 := (mem_singleton_iff.mp hx).symm ▸ hb
    cases b.side
    · exact le_trans bd.2 (by norm_num)
    · exact ⟨le_trans (by norm_num) bd.1, le_trans bd.2 (by norm_num)⟩
  have fe : Efflux (met b.q) (orient b.side) {window b.side σ} :=
    ⟨fun z hz => (Reduced.sliced_decode _).mpr (ClipAPI.safe_good (hrd (z 0) _ (sub hz))),
      fun z hz => rim_flux z ((mem_singleton_iff.mp hz).symm ▸ hb)⟩
  obtain ⟨e, he, efflux⟩ := PanelAPI.efflux_open isCompact_singleton
    (singleton_subset_iff.mpr lo) hc hP hp fe
  have rd : ∀ v : U, (∀ t x, ‖v t x - b.q t x‖ < min d e) → Ha.Ready γ (area b.side) v :=
    fun v hv => ready v (fun t x _ => lt_of_lt_of_le (hv t x) (min_le_left ..))
  refine ⟨_, lt_min hd he, hr, work, sensor, rd, fun v hv vp => ?_⟩
  have f := PanelAPI.efflux_panel (γ := γ) (fun t x hx => rd v hv t x (sub hx))
    (efflux v (fun t x _ => lt_of_lt_of_le (hv t x) (min_le_right ..)))
  have fp (t) : TPer (fun x => optic γ v (tx t x)) := by
    intro x n
    simp [optic, Ground.uncurry, vp t x n]
  revert lo hi f
  cases b.side <;> intro lo hi f
  · exact PanelAPI.past_outer lo hi fp f
  · exact PanelAPI.past_ball lo hi fp f

private theorem order_le (m : ℕ) :
    (high m : ℕ∞) ≤ ((20 * m : ℕ) : ℕ∞) := by
  exact_mod_cast (show high m ≤ 20*m by unfold high; omega)

variable {g₀ : Glass} {obstacle : Set (V 4)} {θ : Turf}
variable [ClipAPI] [PanelAPI] [Entry] [Reactor.API]

public theorem ready_west (hs : b.side = .west) (hx : b.xi = 0)
    (hk : 600000 ≤ high m) (hk' : 2 * high m ≤ θ.S)
    (st : StudioR b.setup b.q (20 * m : ℕ) P)
    (guard : GuardR θ b.setup b.q P)
    (prof : Profile (20 * m : ℕ) b.q)
    (hp : Function.Periodic b.q P)
    (dec : EqOn (met b.q) g₀ b.deck)
    (vac : ∀ z ∈ interior b.deck, Coord.ricci (phys (met b.q)) z = 0)
    (gauge : EqOn ((b.setup.expand b.xi).C b.q).uncurry 0 b.deck) :
    b.Ready m g₀ obstacle P := by
  refine ⟨st.setup.periodic, st.setup.smooth, st.setup.timed, ?_, .inl st.setup.no_alloc,
    prof, hp, ?_, dec, vac, ?_, gauge, ?_, burns ?_⟩
  · rw [hs]
    intro z hz
    have hi : R z < 0.120 := st.setup.supp hz
    constructor
    · change _ ≤ rim - _
      unfold rim
      linarith only [hi]
    · linarith only [hi]
  · intro z hz
    have ha := area_deck hz
    rw [hs] at ha
    exact st.good (z 0) _ ha
  · intro z hz he
    have ha := area_deck hz
    rw [hs] at ha
    change R z ≤ 0.133 at ha
    linarith only [ha, he]
  · change b.setup.readA b.q + b.xi = 0
    rw [hx, add_zero]
    obtain ⟨_, _, ht⟩ := st.setup.timed
    funext n i
    exact ht.readA_zero _ _ (by rw [st.setup.no_alloc]; exact Nat.zero_le i)
  intro σ hσ
  have pos := st.setup.periodic.pos
  obtain ⟨γ, hg⟩ := (ClipAPI.eventually_ready isCompact_ki prof.cd.continuous pos hp st.good).exists
  refine ⟨γ, P, 1, pack (by norm_num) ?_ hσ ?_ prof.cd.continuous (by rw [hs]; exact hg) ?_⟩
  · rw [hs, hx]
    exact Entry.west hk hk' { st with setup := st.setup.of_le (order_le _) } guard
      (iso_period (prof.of_le (order_le _)) hp pos) (fun t _ => prof.per t) hp hg
      (Icc_subset_Icc (by norm_num) (by norm_num) (window_bounds .west hσ))
  · rw [hs]
    intro z hz
    have hi : rad (sp z) < 0.120 := st.setup.supp (.inl hz)
    exact le_trans hi.le (by norm_num)
  · intro z hz
    rw [hs, orient, neg_one_smul]
    exact st.rim z (Icc_subset_Icc (by norm_num) (by norm_num) hz)

public theorem ready_east (hs : b.side = .east)
    (hk : 600000 ≤ high m) (hk' : 50 * high m ≤ 51 * θ.S)
    (st : StudioE b.setup b.xi r b.q (20 * m : ℕ) P)
    (guard : Guard θ b.setup b.xi r b.q P)
    (prof : Profile (20 * m : ℕ) b.q)
    (hp : Function.Periodic b.q P)
    (dec : EqOn (met b.q) g₀ b.deck)
    (vac : ∀ z ∈ interior b.deck, Coord.ricci (phys (met b.q)) z = 0)
    (out : (b.setup.expand b.xi).output b.q = 0)
    (no_alloc : b.setup.na = 0 ∨ ∀ z ∈ b.setup.senders, z 0 ≤ 0 → z ∈ obstacle)
    (gauge : EqOn ((b.setup.expand b.xi).C b.q).uncurry 0 b.deck) :
    b.Ready m g₀ obstacle P := by
  have hr : 0.192 < r := lt_of_lt_of_le (by norm_num) st.radius.1
  have sub : area b.side ⊆ ke r := by
    rw [hs]
    exact fun _ hz => ⟨hz.1, hz.2.trans hr.le⟩
  have good (z) (hz : z ∈ b.deck) := st.good (z 0) _ (sub (area_deck hz))
  refine ⟨st.setup.periodic, st.setup.smooth, st.setup.timed, ?_, no_alloc,
    prof, hp, good, dec, vac, ?_, gauge, out, burns ?_⟩
  · rw [hs]
    intro z hz
    have hi : R z ∈ Ioo 0.138 0.184 := st.setup.supp hz
    refine ⟨?_, hi.2.le⟩
    change _ ≤ _ - rim
    unfold rim
    linarith only [hi.1]
  · intro z hz he v hv hb hne
    have hz' : R z ∈ Icc 0.182 r := by
      rw [he]; exact ⟨by norm_num, le_trans (by norm_num) hr.le⟩
    have sl : Sliced (met b.q z) := (Reduced.sliced_decode _).mpr (good z hz)
    rw [← grad_dot]
    exact st.edge z hz' v (sl.causal_iff.mpr ⟨hb, hv⟩) hne
  intro σ hσ
  have pos := st.setup.periodic.pos
  obtain ⟨γ, hg⟩ :=
    (ClipAPI.eventually_ready (isCompact_ke _) prof.cd.continuous pos hp st.good).exists
  refine ⟨γ, P, r, pack hr ?_ hσ ?_ prof.cd.continuous (fun t x h => hg t x (sub h)) ?_⟩
  · rw [hs]
    exact Entry.east hk hk' { st with setup := st.setup.of_le (order_le _) } guard
      (iso_period (prof.of_le (order_le _)) hp pos) (fun t _ => prof.per t) hp hg
      (Icc_subset_Icc (by norm_num) (by norm_num) (window_bounds .east hσ))
  · rw [hs]
    intro z hz
    have hi : rad (sp z) ∈ Ioo 0.138 0.184 := st.setup.supp (.inl hz)
    exact Icc_subset_Icc (by norm_num) (by norm_num) (Ioo_subset_Icc_self hi)
  · intro z hz
    rw [hs, orient, one_smul]
    exact st.rim z (Icc_subset_Icc (by norm_num) (by norm_num) hz)

end

section

/-!
## Restoring the vacuum equations on the plateau

Here we handle the exact identities in using a burner. We arrange:
* Before correction, allocator output zero and effective constraint
  fit everywhere on the deck. Thus there's no actual stress and
  the residual has a local formula.
* After correction, the reduced equation with feedback holds through
  time zero on the region of use.
* Therefore vacuum, either throughout (no allocator) or through domains
  avoiding actuators. In the case without allocator we use delay in
  reading constraint violations.

This is also the place where we pass between normalized and physical
variables, for systems with expansion in either chamber. See Id, Ha.
-/

open WJ PDE

variable {b : Burner} {m k γ : ℕ} {g₀ : Glass} {obstacle : Set (V 4)} {P pad : ℝ}
variable {S : W} {χ : Slots ℝ} {u : U} {z : V 4}

section
variable (b : Burner)

def rise : V 4 → ℝ := fun z => 2 * z 0

/-- Environment without stress, using a specified setting field. -/
def dry (S : W) (z : V 4) : Reduced.Param :=
  (j1 S.uncurry z, j1 (grad rise) z, 0)

def effective (S : W) (u : U) : W := S + b.flick u

/-- Stress. -/
def spray (m : Signals ℝ) (z : V 4) : G :=
  (∑ i ∈ Finset.range b.setup.nc, m.c (b.mark z) i • -(b.setup.sendC i).uncurry z) +
    ∑ i ∈ Finset.range b.setup.na, m.a (b.mark z) i • (b.setup.sendA i).uncurry z

/-- Regularized local settings fit (relative to unactuated settings).
Only used as a fit where clipping is inactive. -/
def fitted (γ : ℕ) (u : U) : W :=
  b.setup.localS - Ground.curry (fun z =>
    Ein.target ((clip γ).C (dry b.setup.localS z, j1 u.uncurry z)))

/-- Regularized residual for fit in the absence of stress. -/
def plain (γ : ℕ) (u : U) : U :=
  Ground.curry (fun z =>
    (clip γ).form.resid (dry (b.fitted γ u) z, j2 u.uncurry z))

/-- Put in the fit, accounting for X actuation. -/
def tune (γ : ℕ) (u : U) : W :=
  b.setup.localS + ((b.fitted γ u - b.fitted γ b.q) - (b.flick u - b.flick b.q))

def bias (u : U) : Slots ℝ := -b.setup.readA u

abbrev ink (γ : ℕ) (u : U) : Scene := b.scene (b.tune γ u) (b.bias u)

end

private theorem sum_zero {x y : G} (hx : x = 0) (hy : y = 0) : x + y = 0 := by rw [hx, hy, add_zero]

namespace Conducts

variable (h : b.Conducts pad)
include h

theorem spray_zero (hz : z ∉ b.gate pad) (x) : b.spray x z = 0 := by
  refine sum_zero (Finset.sum_eq_zero fun i _ => ?_) (Finset.sum_eq_zero fun i _ => ?_)
  · rw [show (b.setup.sendC i).uncurry z = 0 from
      not_ne_iff.mp fun hn => hz (h.timed.sendC i _ _ hn), neg_zero, smul_zero]
  · rw [show (b.setup.sendA i).uncurry z = 0 from
      not_ne_iff.mp fun hn => hz (h.timed.sendA i _ _ hn), smul_zero]

theorem flick_germ (u) (z : V 4) :
    (b.flick u).uncurry =ᶠ[𝓝 z] b.flickAt (b.setup.readX u (b.mark z)) := by
  by_cases hz : z ∈ b.gate pad
  · have e : ∀ᶠ y in 𝓝 z, b.mark y = b.mark z :=
      (ct.continuousAt (x := z)).eventually (eventually_slabNo h.span (by
        have := hz.1
        unfold mark at this
        linarith only [this, h.span, h.pos]))
    rw [flick, Ground.uncurry_curry]
    exact e.mono fun _ ey => by simp only [ey]
  filter_upwards [h.closed_gate.isOpen_compl.mem_nhds hz] with y hy
  rw [h.flick_zero hy, h.flickAt_zero hy]

theorem flick_cd {n : ℕ∞ω} (hd : ∀ i, ContDiff ℝ n (b.setup.sendX i).uncurry) (u) :
    ContDiff ℝ n (b.flick u).uncurry := by
  refine contDiff_iff_contDiffAt.mpr (fun z =>
    ContDiffAt.congr_of_eventuallyEq ?_ (h.flick_germ u z))
  apply ContDiff.contDiffAt
  exact ContDiff.sum fun i _ => contDiff_const.fun_smul ((hd i).prodMk contDiff_const)

end Conducts

theorem flick_out (hz : sp z ∈ Ha.cube) (ho : z ∉ b.setup.senders) (u) :
    (b.flick u).uncurry z = 0 := by
  rw [flick, Ground.uncurry_curry]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show (b.setup.sendX i).uncurry z = 0 from
    not_ne_iff.mp fun hn => ho (b.setup.sendX_subset i (mem_footprint hz hn))]
  exact smul_zero _

theorem spray_out (hz : sp z ∈ Ha.cube) (ho : z ∉ b.setup.senders) (x) :
    b.spray x z = 0 := by
  refine sum_zero (Finset.sum_eq_zero fun i _ => ?_) (Finset.sum_eq_zero fun i _ => ?_)
  · rw [show (b.setup.sendC i).uncurry z = 0 from
      not_ne_iff.mp fun hn => ho (b.setup.sendC_subset i (mem_footprint hz hn)),
      neg_zero, smul_zero]
  · rw [show (b.setup.sendA i).uncurry z = 0 from
      not_ne_iff.mp fun hn => ho (b.setup.sendA_subset i (mem_footprint hz hn)), smul_zero]

/-! ## Local formulas -/

private theorem j_flick (h : b.Conducts pad)
    (hd : ∀ i, DifferentiableAt ℝ (b.setup.sendX i).uncurry z) (u) :
    j1 (b.flick u).uncurry z =
    ∑ i ∈ Finset.range b.setup.nx, b.setup.readX u (b.mark z) i •
      (Ein.target ((b.setup.sendX i).j1.uncurry z).1,
        fun k => Ein.target (((b.setup.sendX i).j1.uncurry z).2 k)) := by
  rw [j1_congr (h.flick_germ u z)]
  simp only [Ground.uncurry_j1]
  apply Prod.ext
  · rw [Prod.fst_sum]; rfl
  · funext k
    rw [Prod.snd_sum, Finset.sum_apply]
    unfold j1 grad flickAt Ein.target
    dsimp only
    rw [pd_fun_sum (fun i _ =>
      differentiableAt_const _ |>.fun_smul ((hd i).prodMk (differentiableAt_const _)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_fun_const_smul, pd_prodMk (hd i) (differentiableAt_const _), pd_const]
    rfl

theorem cd_rise {n : ℕ∞ω} : ContDiff ℝ n rise :=
  contDiff_const.mul (contDiff_apply ℝ ℝ 0)

private theorem rise_grad : (Paint.basic 1).dell.uncurry = grad rise := by
  funext z i
  change (Pi.single 0 (2 * 1) : Vec ℝ) i = pd i _ _
  unfold rise
  rw [pd_const_mul, pd_proj, mul_one]
  by_cases e : i = 0
  · simp [e]
  · simp [e, Ne.symm e]

theorem j_rise : j1 (grad rise) =
    fun _ => ((Pi.single 0 (2 * 1) : Vec ℝ), 0) := by
  rw [← rise_grad]
  exact funext fun _ => Prod.ext rfl (funext fun _ => pd_const _)

private theorem base_eq :
    (b.scene S χ).envBase.uncurry z = dry S z := by
  rw [dry, ← rise_grad, ← Ground.uncurry_j1, ← Ground.uncurry_j1]
  rfl

private theorem left_sum {E F : Type} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (s : Finset ℕ) (f : ℕ → E) (x : ℕ → ℝ) :
    (∑ i ∈ s, x i • (f i, (0:F))) = ((∑ i ∈ s, x i • f i), (0:F)) :=
  Prod.ext (by rw [Prod.fst_sum]; rfl) (by simp [Prod.snd_sum])

private theorem spray_sum (s : Finset ℕ) (f : ℕ → G) (x : ℕ → ℝ) :
    (∑ i ∈ s, x i • ((0, 0, f i, 0) : Reduced.Param)) =
    (0, 0, (∑ i ∈ s, x i • f i), 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [Prod.fst_sum, Prod.snd_sum]

private theorem act_eq (h : b.Conducts pad)
    (hd : ∀ i, DifferentiableAt ℝ (b.setup.sendX i).uncurry z)
    (x : Signals ℝ) (hx : x.x = b.setup.readX u) :
    ((b.scene S χ).act x).uncurry z =
    (j1 (b.flick u).uncurry z, 0, b.spray x z, 0) := by
  have ex :
      (push b.setup.span b.setup.nx (b.scene S χ).XWire x.x).uncurry z =
      (j1 (b.flick u).uncurry z, 0) := by
    rw [j_flick h hd, hx, ← left_sum]
    rfl
  have ec :
      (push b.setup.span b.setup.nc (b.scene S χ).CWire x.c).uncurry z =
      (0, 0, (∑ i ∈ Finset.range b.setup.nc,
        x.c (b.mark z) i • -(b.setup.sendC i).uncurry z), 0) := by
    rw [← spray_sum]; rfl
  have ea :
      (push b.setup.span b.setup.na (b.scene S χ).AWire x.a).uncurry z =
      (0, 0, (∑ i ∈ Finset.range b.setup.na,
        x.a (b.mark z) i • (b.setup.sendA i).uncurry z), 0) := by
    rw [← spray_sum]; rfl
  have es : (b.scene S χ).scaleWire.uncurry z = 0 := by
    change (0, (0 : Ground (Vec ℝ)).j1.uncurry z, 0) = (0 : Reduced.Param)
    have e : (0 : Ground (Vec ℝ)).j1.uncurry z = 0 := by
      rw [Ground.uncurry_j1]
      exact Prod.ext rfl (funext fun _ => pd_zero)
    rw [e]; rfl
  change (push b.setup.span b.setup.nx (b.scene S χ).XWire x.x).uncurry z +
    (push b.setup.span b.setup.nc (b.scene S χ).CWire x.c).uncurry z +
    (push b.setup.span b.setup.na (b.scene S χ).AWire x.a).uncurry z +
    x.scale (b.mark z) • (b.scene S χ).scaleWire.uncurry z = _
  rw [ex, ec, ea, es, smul_zero, add_zero, add_assoc]
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  rfl

structure Running (b : Burner) (pad : ℝ) : Prop extends b.Conducts pad where
  cd (i) : ContDiff ℝ 1 (b.setup.sendX i).uncurry

namespace Running

variable (h : b.Running pad)
include h

private theorem env_eq (hd : DifferentiableAt ℝ S.uncurry z) :
    ((b.scene S χ).env u).uncurry z =
    (j1 (b.effective S u).uncurry z, j1 (grad rise) z,
      b.spray ((b.scene S χ).signals u) z, 0) := by
  have df := (h.flick_cd h.cd u).differentiable one_ne_zero z
  change (b.scene S χ).envBase.uncurry z +
    ((b.scene S χ).act ((b.scene S χ).signals u)).uncurry z = _
  rw [base_eq, act_eq (u := u) h.toConducts
    (fun i => (h.cd i).differentiable one_ne_zero z) _ (by rfl), dry]
  have e : j1 (b.effective S u).uncurry z = j1 S.uncurry z + j1 (b.flick u).uncurry z :=
    Prod.ext rfl (funext fun _ => pd_add hd df)
  rw [e]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

end Running

theorem physical (u : U) :
    (fun z => mat (Reduced.phys (rise z) (u.uncurry z))) = phys (met u) := by
  funext z
  simp only [Reduced.phys, Reduced.theta, phys, met, rise, map_smul,
    Reduced.decode, Real.exp_add, mul_smul]

private theorem C_eq [Reduced.ReducedAPI] {p : Reduced.Param}
    (hp : p.1.1 = S.uncurry z) (hg : p.2.1.1 = grad rise z)
    (hu : DifferentiableAt ℝ u.uncurry z) (good : Reduced.Good (u.uncurry z)) :
    Reduced.C (p, j1 u.uncurry z) = Ein.C S.uncurry (phys (met u)) z := by
  rw [← physical]
  exact Reduced.C_phys hp hg ((cd_rise (n := 1)).differentiable one_ne_zero z) hu good

private theorem resid_iff [Reduced.ReducedAPI]
    (hu : ContDiffAt ℝ 2 u.uncurry z) (good : Reduced.Good (u.uncurry z)) :
    Reduced.form.resid (dry S z, j2 u.uncurry z) = 0 ↔
    Ein.FΛ 0 S.uncurry (phys (met u)) z = 0 := by
  have e : dry S z = Reduced.params S.uncurry rise 0 0 z := by
    rw [Reduced.params, zero_mul]; rfl
  have et := Reduced.ten_FΛ e cd_rise.contDiffAt hu good
  rw [← physical]
  constructor
  · intro he
    rw [← mat_ten_of_isSymm (Ein.FΛ_symm _ _ (.of_forall fun _ => isSymm_mat _)), et,
      he, Matrix.mulVec_zero, smul_zero, map_zero]
  intro he
  rw [he, map_zero] at et
  apply mv_inj (Reduced.lift_det _)
  rw [Matrix.mulVec_zero]
  exact (smul_eq_zero.mp et.symm).resolve_left (neg_ne_zero.mpr good.den_pos.ne')

namespace Running

variable (h : b.Running pad)
include h

theorem C_eff [Reduced.ReducedAPI]
    (hd : DifferentiableAt ℝ S.uncurry z) (hu : DifferentiableAt ℝ u.uncurry z)
    (good : Reduced.Good (u.uncurry z)) :
    ((b.scene S χ).C u).uncurry z =
      Ein.C (b.effective S u).uncurry (phys (met u)) z := by
  change Reduced.C (((b.scene S χ).env u).uncurry z, u.j1.uncurry z) = _
  rw [h.env_eq hd, Ground.uncurry_j1]
  exact C_eq rfl rfl hu good

private theorem F_eq (hd : DifferentiableAt ℝ S.uncurry z)
    (hdry : b.spray ((b.scene S χ).signals u) z = 0) :
    ((b.scene S χ).F u).uncurry z =
      Reduced.form.resid (dry (b.effective S u) z, j2 u.uncurry z) := by
  change Reduced.form.resid (((b.scene S χ).env u).uncurry z, u.j2.uncurry z) = _
  rw [h.env_eq hd, hdry, Ground.uncurry_j2]; rfl
end Running

theorem fitted_eq [Reduced.ReducedAPI] [ClipAPI] (safe : Ha.Safe γ (u.uncurry z))
    (hu : DifferentiableAt ℝ u.uncurry z) :
    (b.fitted γ u).uncurry z = b.retune (met u) z := by
  unfold fitted
  change b.setup.localS.uncurry z - (Ground.curry _).uncurry z = _
  rw [Ground.uncurry_curry, retune,
    (ClipAPI.C_eq (z := (dry b.setup.localS z, j1 u.uncurry z)) safe).self_of_nhds,
    C_eq rfl rfl hu (ClipAPI.safe_good safe)]

private theorem plain_eq [ClipAPI] (safe : Ha.Safe γ (u.uncurry z)) :
    (b.plain γ u).uncurry z = Reduced.form.resid (dry (b.fitted γ u) z, j2 u.uncurry z) := by
  rw [plain, Ground.uncurry_curry]
  exact (ClipAPI.resid_eq (z := (_, j2 u.uncurry z)) safe).self_of_nhds

theorem plain_zero [ClipAPI] [Ein.Reduction] [Reduced.ReducedAPI]
    (hS : ContDiffAt ℝ 1 b.setup.localS.uncurry z)
    (hu : ContDiffAt ℝ 2 u.uncurry z)
    (safe : Ha.Safe γ (u.uncurry z))
    (hv : Vac (met u) z) :
    (b.plain γ u).uncurry z = 0 := by
  rw [plain_eq safe, resid_iff hu (ClipAPI.safe_good safe)]
  have es : ∀ᶠ y in 𝓝 z, Ha.Safe γ (u.uncurry y) :=
    hu.continuousAt ((ClipAPI.isOpen_safe γ).mem_nhds safe)
  have e : (b.fitted γ u).uncurry =ᶠ[𝓝 z] b.retune (met u) := by
    filter_upwards [es, hu.eventually (by decide)] with y hy hd using
      fitted_eq hy (hd.differentiableAt (by decide))
  rw [Ein.FΛ_congr _ e .rfl]
  exact (retune_vac hS (Reduced.decode_cd hu) (es.mono fun _ hy =>
    (Reduced.sliced_decode _).mpr (ClipAPI.safe_good hy)) hv).self_of_nhds

/-! ## Delay and sensor readings -/

def Unlit (b : Burner) (z : V 4) : Prop := ∃ n, z 0 ∈ first b.setup.span n

private theorem C_sensor [Reduced.ReducedAPI] (h : b.Conducts pad)
    (hu : ContDiff ℝ 1 u.uncurry) (n : ℤ)
    (hs : ∀ z ∈ b.setup.sensors, z 0 ∈ first b.setup.span n →
      Reduced.Good (u.uncurry z) ∧
      Ein.C (b.effective S u).uncurry (phys (met u)) z = 0) :
    ((b.scene S χ).signals u).c n = 0 := by
  funext i
  change sample b.setup.span n
    (fun t x => b.setup.recvC i t x ⬝ᵥ (b.scene S χ).localC u t x) = 0
  refine Eq.trans (sample_dot_congr (u' := 0) ?_) (by simp [sample])
  intro z hz hz'
  have ht : z 0 ∈ first b.setup.span n := hz.1
  obtain ⟨hgood, eq⟩ := hs z (b.setup.recvC_subset i hz') ht
  change Reduced.C ((b.scene S χ).envBase.uncurry z, u.j1.uncurry z) = 0
  rw [base_eq, Ground.uncurry_j1, ← eq]
  refine C_eq ?_ rfl (hu.differentiable one_ne_zero z) hgood
  change S.uncurry z = S.uncurry z + (b.flick u).uncurry z
  rw [h.flick_zero (h.out_gate ht), add_zero]

private theorem spray_of_c {x : Signals ℝ}
    (hc : x.c (b.mark z) = 0) (ha : b.setup.na = 0 ∨ x.a = 0) :
    b.spray x z = 0 := by
  rcases ha with ha|ha <;> simp [spray, hc, ha]

private theorem effective_snd :
    ((b.effective S u).uncurry z).2 = (S.uncurry z).2 := by
  change (S.uncurry z).2 + ((b.flick u).uncurry z).2 = _
  rw [flick, Ground.uncurry_curry, flickAt]
  simp [Prod.snd_sum, Ein.target]

private theorem kick_met : b.kick (met u) = (b.flick u).uncurry := by
  have e : Reduced.encode ∘ met u = u.uncurry := funext fun _ => Reduced.encode_decode _
  rw [kick, e, Ground.curry_uncurry]

/-- Approximate state loaded for correction. -/
structure Loaded (b : Burner) (m : ℕ) (g₀ : Glass) (obstacle : Set (V 4))
    (P pad : ℝ) (γ : ℕ) (u : U) : Prop where
  ready : b.Ready m g₀ obstacle P
  run : b.Running pad
  order : 1 ≤ m
  q_safe (z : V 4) : z ∈ b.deck → Ha.Safe γ (b.q.uncurry z)
  u_safe (z : V 4) : z ∈ b.deck → Ha.Safe γ (u.uncurry z)
  cd : ContDiff ℝ 3 u.uncurry
  tune_cd : ContDiff ℝ 2 (b.tune γ u).uncurry

namespace Loaded

variable (h : Loaded b m g₀ obstacle P pad γ u)
include h

theorem sensor_work (hz : z ∈ b.setup.sensors) {t : ℝ} (ht : z 0 ≤ t) :
    z ∈ b.side.work t := by
  have hz' := h.ready.locus (.inl hz)
  exact ⟨ht, le_trans (by norm_num) hz'.1, le_trans hz'.2 (by norm_num)⟩

private theorem wires : b.setup.Smooth 2 :=
  h.ready.regular.of_le (by exact_mod_cast show 2 ≤ 20 * m by have := h.order; omega)

variable [Reduced.ReducedAPI] [ClipAPI]

private theorem tune_fit (hz : z ∈ b.deck) :
    (b.effective (b.tune γ u) u).uncurry z = (b.fitted γ u).uncurry z := by
  have hd : DifferentiableAt ℝ b.setup.localS.uncurry z :=
    h.wires.localS.cd.differentiable (by decide) z
  have hq : DifferentiableAt ℝ b.q.uncurry z :=
    (h.ready.profile.of_le (j := 2)
      (by exact_mod_cast show 2 ≤ 20 * m by have := h.order; omega)).cd.differentiable
        (by decide) z
  have e := h.run.C_eff (χ := b.xi) hd hq (h.ready.good _ hz)
  have e' := retune_eq_of_C (e.symm.trans (h.ready.gauge hz)) effective_snd
  change b.setup.localS.uncurry z + (((b.fitted γ u).uncurry z - (b.fitted γ b.q).uncurry z) -
    ((b.flick u).uncurry z - (b.flick b.q).uncurry z)) + (b.flick u).uncurry z = _
  change _ = b.setup.localS.uncurry z + (b.flick b.q).uncurry z at e'
  rw [fitted_eq (h.q_safe _ hz) hq, e', ← add_sub_assoc, sub_add_eq_sub_sub,
    ← add_sub_assoc, ← add_sub_assoc, add_sub_cancel_left, sub_sub_sub_cancel_right, sub_add_cancel]

theorem fit (hd : b.deck ∈ 𝓝 z) :
    (b.effective (b.tune γ u) u).uncurry =ᶠ[𝓝 z] b.retune (met u) := by
  filter_upwards [hd] with y hy
  exact (h.tune_fit hy).trans (fitted_eq (h.u_safe y hy) (h.cd.differentiable (by decide) y))

private theorem unsprayed (z : V 4) : b.spray ((b.ink γ u).signals u) z = 0 := by
  have a : ((b.ink γ u).signals u).a = 0 := add_neg_cancel _
  refine spray_of_c (C_sensor h.run.toConducts (h.cd.of_le (by decide)) _ ?_) (.inr a)
  intro y hy _
  have hd := work_deck _ (h.sensor_work hy le_rfl)
  exact ⟨ClipAPI.safe_good (h.u_safe y (mem_of_mem_nhds hd)),
    (Ein.C_congr (h.fit hd) .rfl).trans (congrFun (retune_C _ _) y)⟩

/-- Local formula for the residual before correction. -/
theorem F_plain (hd : b.deck ∈ 𝓝 z) :
    ((b.ink γ u).F u).uncurry z = (b.plain γ u).uncurry z := by
  have e : (b.effective (b.tune γ u) u).uncurry =ᶠ[𝓝 z] (b.fitted γ u).uncurry := by
    filter_upwards [hd] with y hy using h.tune_fit hy
  rw [h.run.F_eq (h.tune_cd.differentiable (by decide) z) (h.unsprayed z),
    plain_eq (h.u_safe z (mem_of_mem_nhds hd)), dry, dry, j1_congr e]

end Loaded

/-! ## Restoring vacuum -/

/-- Corrected field `w`, in the settings of `u`, through time zero. -/
structure Spark (b : Burner) (m : ℕ) (g₀ : Glass) (obstacle : Set (V 4))
    (P pad : ℝ) (γ : ℕ) (u w : U) (e : ℝ) : Prop
    extends Loaded b m g₀ obstacle P pad γ u where
  w_cd : ContDiff ℝ 3 w.uncurry
  good (z : V 4) : z ∈ b.side.work 0 → Reduced.Good (w.uncurry z)
  stop (z : V 4) : z ∈ b.side.work 0 → R z = 0.19 → Rises (met w z) (fderiv ℝ R z)
  intact (z : V 4) : z ∈ b.side.work 0 → z 0 < e ∨ b.side.dist z = 0 →
    w.uncurry =ᶠ[𝓝 z] u.uncurry
  solves (z : V 4) : z ∈ b.side.work 0 → ((b.ink γ u).F w).uncurry =ᶠ[𝓝 z] 0

variable {w : U} {e t : ℝ}

namespace Spark

variable (h : Spark b m g₀ obstacle P pad γ u w e)
include h

theorem good_near (hz : z ∈ b.side.work 0) : ∀ᶠ y in 𝓝 z, Reduced.Good (w.uncurry y) :=
  h.w_cd.continuous.continuousAt (Reduced.isOpen_good.mem_nhds (h.good z hz))

theorem slices (hz : z ∈ b.side.work 0) : ∀ᶠ y in 𝓝 z, Sliced (met w y) :=
  (h.good_near hz).mono fun _ hy => (Reduced.sliced_decode _).mpr hy

local notation "A" => Ground.uncurry (effective b (tune b γ u) w)
local notation "sprayed" => spray b (Scene.signals (ink b γ u) w)

private theorem cd_eff : ContDiff ℝ 2 A :=
  h.tune_cd.add (h.run.flick_cd (fun i => (h.toLoaded.wires.sendX i).cd) _)

private theorem exits (hz : z ∈ b.side.work 0)
    (ho : z ∉ b.gate pad ∨ z ∉ b.setup.senders) :
    sprayed =ᶠ[𝓝 z] 0 ∧ A =ᶠ[𝓝 z] (b.effective (b.tune γ u) u).uncurry := by
  suffices ∀ᶠ y in 𝓝 z, sprayed y = 0 ∧ ∀ v, (b.flick v).uncurry y = 0 from
    ⟨this.mono fun _ => And.left, this.mono fun y hy => congrArg
      (fun a => (b.tune γ u).uncurry y + a) ((hy.2 w).trans (hy.2 u).symm)⟩
  rcases ho with ho|ho
  · filter_upwards [h.run.closed_gate.isOpen_compl.mem_nhds ho] with y hy using
      ⟨h.run.spray_zero hy _, h.run.flick_zero hy⟩
  filter_upwards [h.run.timed.isClosed_senders.isOpen_compl.mem_nhds ho,
    work_buffer_nhds hz] with y hy hb using
      ⟨spray_out (buffer_cube hb) hy _, flick_out (buffer_cube hb) hy⟩

private theorem unlit_zero (ht : z 0 = 0) : b.Unlit z := by
  refine ⟨0, ?_⟩
  simpa [ht, first] using (half_pos h.run.span).le

variable [Reduced.ReducedAPI]

private theorem clean (hz : z ∈ b.side.work 0) (hs : sprayed =ᶠ[𝓝 z] 0) :
    Ein.FΛ 0 A (phys (met w)) =ᶠ[𝓝 z] 0 := by
  filter_upwards [h.solves _ hz, h.good_near hz, hs] with y hy hg he
  exact (resid_iff (h.w_cd.of_le (by decide)).contDiffAt hg).mp
    ((h.run.F_eq (h.tune_cd.differentiable (by decide) y) he).symm.trans hy)

private def probes (b : Burner) (γ : ℕ) (u w : U) (t : ℝ) : Prop :=
  ∀ z ∈ b.setup.sensors, b.Unlit z → z 0 ≤ t → z 0 ≤ 0 →
    Ein.C (b.effective (b.tune γ u) w).uncurry (phys (met w)) z = 0

private theorem lag (hna : b.setup.na = 0) (ht : probes b γ u w t)
    (hz : z ∈ b.side.work 0) (hle : z 0 ≤ t + pad/2) :
    sprayed =ᶠ[𝓝 z] 0 := by
  filter_upwards [ct.continuousAt (Iic_mem_nhds (lt_add_of_pos_right (z 0)
    (half_pos h.run.pos)))] with y hy
  change y 0 ≤ _ at hy
  by_cases hi : y ∈ b.gate pad
  · refine spray_of_c (C_sensor h.run.toConducts (h.w_cd.of_le (by decide)) _ ?_) (.inl hna)
    intro v hv hf
    have hlag : v 0 ≤ z 0 - pad/2 := by linarith only [hi.1, hf.2, hy]
    have vle := hlag.trans ((sub_le_self _ (half_pos h.run.pos).le).trans hz.1)
    exact ⟨h.good v (h.sensor_work hv vle),
      ht v hv ⟨_, hf⟩ (by linarith only [hlag, hle]) vle⟩
  exact h.run.spray_zero hi _

variable [ClipAPI]

private theorem seed (hz : z ∈ b.side.work 0)
    (hs : (z 0 < e ∧ b.Unlit z) ∨ b.side.dist z = 0) :
    Ein.C A (phys (met w)) =ᶠ[𝓝 z] 0 := by
  have ho : z ∉ b.gate pad ∨ z ∉ b.setup.senders := by
    rcases hs with ⟨-, n, hn⟩|hd
    · exact .inl (h.run.out_gate hn)
    · exact .inr (fun hs =>
        (ne_of_lt (lt_of_lt_of_le (by norm_num) (h.ready.locus (.inr hs)).1)) hd.symm)
  have a := (h.exits hz ho).2.trans (h.toLoaded.fit (work_deck _ hz))
  have em : met w =ᶠ[𝓝 z] met u :=
    (h.intact z hz (hs.imp And.left id)).mono fun _ hy => congrArg _ hy
  filter_upwards [a.eventually_nhds, (phys_congr em).eventually_nhds] with y ay ey using
    (Ein.C_congr ay ey).trans (congrFun (retune_C b _) y)

theorem at_seam (hz : z ∈ b.side.work 0) (ht : z 0 = 0) :
    A =ᶠ[𝓝 z] b.retune (met u) ∧ Ein.FΛ 0 A (phys (met w)) =ᶠ[𝓝 z] 0 := by
  obtain ⟨_, hn⟩ := h.unlit_zero ht
  have ho := h.exits hz (.inl (h.run.out_gate hn))
  exact ⟨ho.2.trans (h.toLoaded.fit (work_deck _ hz)), h.clean hz ho.1⟩

/-- Gauge vanishing identifies the delayed retune. -/
private theorem pitch_eq (hz : z ∈ b.side.work 0)
    (hc : Ein.C A (phys (met w)) =ᶠ[𝓝 z] 0) :
    b.pitch (met w) =ᶠ[𝓝 z] b.pitch (met u) := by
  have early (v) : b.pitch (met v) =ᶠ[𝓝 z] b.retune (met v) - (b.flick v).uncurry := by
    rcases hz.1.lt_or_eq with ht|ht
    · filter_upwards [ct.continuousAt (Iio_mem_nhds ht)] with x hx
      change x 0 < 0 at hx
      rw [pitch, ite_eq_left hx, kick_met]; rfl
    obtain ⟨n,hn⟩ := h.unlit_zero ht
    filter_upwards [h.run.closed_gate.isOpen_compl.mem_nhds (h.run.out_gate hn)] with y hy
    simp [pitch, kick_met, h.run.flick_zero hy]
  refine (early w).trans (EventuallyEq.trans ?_ (early u).symm)
  filter_upwards [hc, h.fit (work_deck _ hz)] with x hx he
  have e : (A x).2 = (b.setup.localS.uncurry x).2 := by
    rw [effective_snd, ← effective_snd (u := u), he, retune_snd]
  rw [Pi.sub_apply, Pi.sub_apply, retune_eq_of_C hx e, ← he]
  exact (add_sub_cancel_right _ _).trans (add_sub_cancel_right _ _).symm

variable [Ein.Evolution] {K : Set (V 4)}

private theorem through (ht : t ≤ 0) (hK : IsClosed K)
    (hlocal : ∀ z ∈ K ∩ b.side.work t, PastStep (met w) K z ∧ sprayed =ᶠ[𝓝 z] 0)
    (hz : z ∈ K ∩ b.side.work t) :
    Vac (met w) z ∧ Ein.C A (phys (met w)) =ᶠ[𝓝 z] 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-(min e (z 0)) / b.setup.span)
  let a := ((-(n:ℤ) : ℤ):ℝ) * b.setup.span
  have ha : a < min e (z 0) := by
    unfold a
    push_cast
    rw [neg_mul, neg_lt]
    exact (div_lt_iff₀ h.run.span).mp hn
  have sub : K ∩ b.side.work t ⊆ b.side.work 0 :=
    fun _ hx => ⟨hx.2.1.trans ht, hx.2.2⟩
  refine propagate hK (fun x hx _ => ⟨h.cd_eff.contDiffAt,
    phys_cd (Reduced.decode_cd h.w_cd.contDiffAt),
    (h.slices (sub hx)).mono fun _ hs => phys_slice.mpr hs⟩)
    (fun x hx _ => (hlocal x hx).1)
    (fun x hx _ => h.stop x (sub hx))
    (fun x hx _ => h.clean (sub hx) (hlocal x hx).2)
    ?_ hz (lt_min_iff.mp ha).2.le
  intro x hx _ hb
  refine h.seed (sub hx) (hb.imp (fun he => ⟨he.trans_lt (lt_min_iff.mp ha).1, ?_⟩) id)
  exact ⟨-(n:ℤ), by rw [he]; exact ⟨le_rfl, le_add_of_nonneg_right (half_pos h.run.span).le⟩⟩

private theorem ahead (hna : b.setup.na = 0) (ht : probes b γ u w t)
    (hz : z ∈ b.side.work 0) (hle : z 0 ≤ t + pad/2) :
    Vac (met w) z ∧ Ein.C A (phys (met w)) =ᶠ[𝓝 z] 0 :=
  h.through hz.1 isClosed_univ
    (fun _ hx => ⟨.of_mem_nhds univ_mem, h.lag hna ht
      ⟨hx.2.1.trans hz.1, hx.2.2⟩ (hx.2.1.trans hle)⟩)
    ⟨trivial, le_rfl, hz.2⟩

theorem secure (hK : IsClosed K)
    (hs : ∀ z ∈ K ∩ b.side.work 0, z ∉ obstacle ∧ PastStep (met w) K z)
    (hz : z ∈ K ∩ b.side.work 0) :
    Vac (met w) z ∧ Ein.C A (phys (met w)) =ᶠ[𝓝 z] 0 := by
  rcases h.ready.no_alloc with hn|ho
  · obtain ⟨d, hd⟩ := exists_lt e
    have claim (n : ℕ) : probes b γ u w (d + n * (pad/2)) := by
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_mul, add_zero]
        exact fun _ hx hu ht ht' =>
          (h.seed (h.sensor_work hx ht') (.inl ⟨ht.trans_lt hd, hu⟩)).self_of_nhds
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact fun _ hx _ ht ht' => (h.ahead hn ih (h.sensor_work hx ht') ht).2.self_of_nhds
    obtain ⟨n, hn'⟩ := exists_nat_gt ((z 0 - d) / (pad/2))
    exact h.ahead hn (claim n) hz.2
      ((sub_lt_iff_lt_add'.mp ((div_lt_iff₀ (half_pos h.run.pos)).mp hn')).trans
        (lt_add_of_pos_right _ (half_pos h.run.pos))).le
  · exact h.through le_rfl hK (fun x hx => ⟨(hs x hx).2, (h.exits hx.2
      (.inr fun he => (hs x hx).1 (ho x he hx.2.1))).1⟩) hz

end Spark

variable [Reduced.ReducedAPI] [ClipAPI] [Ein.Evolution]

theorem Loaded.starts (h : Loaded b m g₀ obstacle P pad γ u)
    {σ δ a lag : ℝ} {ρ : ℝ → ℝ} {v : U} {g : Glass}
    (hs : 0 < σ)
    (rep : ∀ z ∈ b.side.work 0,
      met u =ᶠ[𝓝 z] g ∧ met (u + v) =ᶠ[𝓝 z] update g v)
    (field : Ha.Profile (firm m) v)
    (bound : ∀ z, jnorm (firm m) v.uncurry z ≤ ρ (z 0 - a) * δ)
    (safe : b.Safe (σ / 2) v)
    (early : ∀ t < a - lag, v t = 0)
    (est : ∀ z ∈ b.side.work 0,
      Reduced.Good ((u + v).uncurry z) ∧
      (R z = 0.19 → Rises (met (u + v) z) (fderiv ℝ R z)) ∧
      jnorm m (met (u + v) - met u) z ≤ ρ (z 0 - a) * δ)
    (solves : ∀ z ∈ b.side.work 0, ((b.ink γ u).F (u + v)).uncurry =ᶠ[𝓝 z] 0) :
    b.Starts m obstacle ρ σ δ lag a g v := by
  have hw : Spark b m g₀ obstacle P pad γ u (u + v) (a - lag) := by
    have hk : (3 : ℕ∞) ≤ (firm m : ℕ∞) := by
      exact_mod_cast (show 3 ≤ firm m by have := h.order; unfold firm; omega)
    refine ⟨h, h.cd.add (field.of_le hk).cd, fun z hz => (est z hz).1,
      fun z hz => (est z hz).2.1, ?_, solves⟩
    intro z hz he
    suffices v.uncurry =ᶠ[𝓝 z] 0 from
      (show u.uncurry + v.uncurry =ᶠ[𝓝 z] u.uncurry by
        simpa using (.rfl : u.uncurry =ᶠ[𝓝 z] _).add this)
    rcases he with he|he
    · filter_upwards [ct.continuousAt (Iio_mem_nhds he)] with y hy using
        congrFun (early _ hy) (sp y)
    · filter_upwards [b.side.continuous_dist.continuousAt
        (Iio_mem_nhds (he.trans_lt (half_pos hs))), work_buffer_nhds hz] with y hy hb using
        safe y (buffer_cube hb) hy
  have et (z) (hz : z ∈ b.side.work 0) (ht : z 0 = 0) :=
    ((hw.at_seam hz ht).1.trans (retune_congr (rep z hz).1)).symm
  refine ⟨field, bound, safe, early, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    filter_upwards [(rep z hz).2, hw.slices hz] with y ey hys using ey ▸ hys
  · intro z hz
    rw [jnorm_congr ((rep z hz).2.symm.sub (rep z hz).1.symm)]
    exact (est z hz).2.2
  · intro z hz ht
    filter_upwards [(et z hz ht).eventually_nhds,
      (phys_congr (rep z hz).2.symm).eventually_nhds, (hw.at_seam hz ht).2] with y es eg ey
    exact (Ein.FΛ_congr _ es eg).trans ey
  · intro z hz
    rw [← (rep z hz).2.eq_of_nhds]
    exact hw.stop z hz
  · intro K hK hp z hz
    have q := hw.secure hK (fun x hx => ⟨(hp x hx).1,
      (hp x hx).2.congr (rep x hx.2).2.symm.self_of_nhds⟩) hz
    refine ⟨q.1.congr (rep z hz.2).2.symm, ?_⟩
    have d := h.run.toConducts
    exact (d.pitch_congr (rep z hz.2).2
      (fun y hy ht => (rep y (h.sensor_work hy ht.le)).2.eq_of_nhds)).symm.trans
        ((hw.pitch_eq hz.2 q.2).trans (d.pitch_congr (rep z hz.2).1
          (fun y hy ht => (rep y (h.sensor_work hy ht.le)).1.eq_of_nhds)))

end

section
open SmoothBranching.Extensions

/-!
## Estimates when loading the burner

Fixed high-order, uniform-in-time jet estimates on torus fields. We
use smooth finite-dimensional composition and the separation of
activation intervals for feedback.

The output `tempered` gives Lipschitz control in terms of the input
distance in metric variables. In particular it controls the local
residual that will give our forcing.
-/

open WJ PDE

variable {b : Burner} {m k γ : ℕ} {g₀ : Glass} {obstacle : Set (V 4)} {P pad : ℝ}
variable {S : W} {χ : Slots ℝ} {u : U} {z : V 4}

open Micro

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] {M N C d e δ : ℝ}

/-- Bound for multiplication by cutoff. -/
theorem mask_ball {a : V 4 → ℝ} {f : V 4 → E} {s : Set (V 4)}
    (ha : CBall k s a M) (hf : CBall k s f d) :
    CBall k s (a • f) (2^k * M * d) := by
  have hp : 0 ≤ 2^k * M := mul_nonneg (by positivity) ha.nonneg
  exact ⟨mul_nonneg hp hf.nonneg,
    fun _ hx => (ha.contDiffAt _ hx).smul (hf.contDiffAt _ hx),
    fun _ hx => (jnorm_smul (ha.contDiffAt _ hx) (hf.contDiffAt _ hx)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (ha.bound _ hx) (by positivity))
        (hf.bound _ hx) (jnorm_nonneg ..) hp)⟩

theorem comp_ball [FiniteDimensional ℝ E] {p : E → F} (hp : ContDiff ℝ ∞ p) (k) (M : ℝ) :
    ∃ C ≥ 0, ∀ {s} {f : V 4 → E}, CBall k s f M → CBall k s (p ∘ f) C := by
  have h := hp.of_le (finite_le k)
  obtain ⟨C, hC⟩ := exists_cBall (isCompact_closedBall (0:E) M) (fun _ _ => h.contDiffAt)
  have nn := hC.nonneg
  have nn' : 0 ≤ (k.factorial:ℝ) * C * max 1 M ^ k := by positivity
  refine ⟨_, nn', fun hf =>
    ⟨nn', fun _ hx => h.contDiffAt.comp _ (hf.contDiffAt _ hx), fun _ hx =>
      (jnorm_comp h.contDiffAt (hf.contDiffAt _ hx)).trans ?_⟩⟩
  gcongr
  · exact hC.bound _ (mem_closedBall_zero_iff.mpr (hf.norm_le hx))
  · exact hf.bound _ hx

theorem lip_ball [FiniteDimensional ℝ E] [CompleteSpace F]
    {p : E → F} (hp : ContDiff ℝ ∞ p) (k) (M : ℝ) :
    ∃ C ≥ 0, ∀ {s} {f g : V 4 → E} {d},
      CBall k s f M → CBall k s g M → CBall k s (f - g) d →
      CBall k s (p ∘ f - p ∘ g) (C * d) := by
  obtain ⟨l, hl, e, -⟩ := exists_secant_on (f := p) (n := ⊤) isClosed_univ isOpen_univ
    subset_rfl (by simpa using hp.contDiffOn)
  obtain ⟨C, nn, bound⟩ := comp_ball hl k M
  have nn' : 0 ≤ (2:ℝ)^k * C := by positivity
  refine ⟨_, nn', fun {s f g _} hf hg hd => ?_⟩
  let a := l ∘ (fun z => (f z, g z))
  have ha : CBall k s a C := bound ((hf.prodMk hg).mono (max_le le_rfl le_rfl))
  rw [show p ∘ f - p ∘ g = (fun z => a z ((f-g) z)) from funext fun _ =>
    e _ trivial _ trivial]
  exact ⟨mul_nonneg nn' hd.nonneg,
    fun _ hx => (ha.contDiffAt _ hx).clm_apply (hd.contDiffAt _ hx),
    fun _ hx => (jnorm_clm_apply (ha.contDiffAt _ hx) (hd.contDiffAt _ hx)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (ha.bound _ hx) (by positivity))
        (hd.bound _ hx) (jnorm_nonneg ..) nn')⟩

variable {f g : V 4 → E}

structure Solid (k : ℕ) (f : V 4 → E) (M : ℝ) : Prop where
  ball : CBall k univ f M
  per : ∀ n, Function.Periodic f (tx 0 (Micro.grid n))

theorem Solid.mono (h : Solid k f M) (le : M ≤ N) : Solid k f N :=
  ⟨h.ball.mono le, h.per⟩

theorem Solid.lower (h : Solid m f M) (le : k ≤ m) : Solid k f M :=
  ⟨h.ball.lower le, h.per⟩

theorem Solid.add (h : Solid k f M) (h' : Solid k g N) : Solid k (f + g) (M + N) :=
  ⟨h.ball.add h'.ball, fun n => (h.per n).add (h'.per n)⟩

theorem Solid.sub (h : Solid k f M) (h' : Solid k g N) : Solid k (f - g) (M + N) :=
  ⟨h.ball.sub h'.ball, fun n => (h.per n).sub (h'.per n)⟩

theorem Solid.zero : Solid k (0 : V 4 → E) 0 :=
  ⟨.zero, fun _ _ => rfl⟩

theorem Solid.prod {g : V 4 → F} (hf : Solid k f M) (hg : Solid k g N) :
    Solid k (fun z => (f z, g z)) (max M N) :=
  ⟨hf.ball.prodMk hg.ball, fun n z => Prod.ext (hf.per n z) (hg.per n z)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem per_iff {q : Ground E} :
    (∀ n, Function.Periodic q.uncurry (tx 0 (Micro.grid n))) ↔ ∀ t, TPer (q t) := by
  constructor
  · intro h t x n
    simpa [Ground.uncurry, sp_add] using h n (tx t x)
  · intro h n z
    simpa [Ground.uncurry, sp_add] using h (z 0) (sp z) n

theorem Solid.prof {q : Ground E} (h : Solid k q.uncurry M) : Ha.Profile k q :=
  ⟨h.ball.contDiff, per_iff.mp h.per⟩

theorem solid_period {q : Ground E} (h : Ha.Profile k q) (hp : Function.Periodic q P)
    (hP : 0 < P) : ∃ C, Solid k q.uncurry C :=
  (ball_period h hp hP).imp fun _ hc => ⟨hc, per_iff.mpr h.per⟩

theorem Solid.grad (hf : Solid (k+1) f M) : Solid k (grad f) M := by
  have cd (z) : ContDiffAt ℝ ((k:ℕ∞ω)+1) f z := by
    simpa using hf.ball.contDiffAt z trivial
  refine ⟨.pi (fun i => ⟨hf.ball.nonneg, fun z _ => (cd z).pd i le_rfl,
    fun z _ => (jnorm_pd (cd z) i).trans (hf.ball.bound _ trivial)⟩), ?_⟩
  intro n z
  funext i
  unfold SmoothBranching.grad pd
  rw [← fderiv_comp_add_right, funext (hf.per n)]

structure Twin (k : ℕ) (f g : V 4 → E) (M d : ℝ) : Prop where
  left : Solid k f M
  right : Solid k g M
  diff : Solid k (f - g) d

namespace Twin

private theorem refl (h : Solid k f M) (hd : 0 ≤ d) : Twin k f f M d :=
  ⟨h, h, by rw [sub_self]; exact Solid.zero.mono hd⟩

private theorem lower (h : Twin m f g M d) (le : k ≤ m) : Twin k f g M d :=
  ⟨h.left.lower le, h.right.lower le, h.diff.lower le⟩

private theorem mono (h : Twin k f g M d) (le : M ≤ N) (de : d ≤ e) :
    Twin k f g N e :=
  ⟨h.left.mono le, h.right.mono le, h.diff.mono de⟩

private theorem prod {a b : V 4 → F} (h : Twin k f g M d) (h' : Twin k a b N d) :
    Twin k (fun z => (f z, a z)) (fun z => (g z, b z)) (max M N) d :=
  ⟨h.left.prod h'.left, h.right.prod h'.right,
    (h.diff.prod h'.diff).mono (max_le le_rfl le_rfl)⟩

private theorem comp [FiniteDimensional ℝ E] [CompleteSpace F] (k) (M : ℝ) {p : E → F}
    (hp : ContDiff ℝ ∞ p) :
    ∃ N C, 1 ≤ C ∧ ∀ {f g : V 4 → E} {d}, Twin k f g M d →
      Twin k (p ∘ f) (p ∘ g) N (C * d) := by
  obtain ⟨N, _, hN⟩ := comp_ball hp k M
  obtain ⟨C, _, hC⟩ := lip_ball hp k M
  refine ⟨N, max C 1, le_max_right .., fun {f g d} h => ?_⟩
  have mapped {a} (ha : Solid k a M) : Solid k (p ∘ a) N :=
    ⟨hN ha.ball, fun n z => congrArg p (ha.per n z)⟩
  exact ⟨mapped h.left, mapped h.right,
    (hC h.left.ball h.right.ball h.diff.ball).mono
      (mul_le_mul_of_nonneg_right (le_max_left ..) h.diff.ball.nonneg),
    (Solid.sub (mapped h.left) (mapped h.right)).per⟩

private theorem grad (h : Twin (k+1) f g M d) : Twin k (grad f) (grad g) M d := by
  refine ⟨h.left.grad, h.right.grad, ?_⟩
  have hk : (↑(k+1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  rw [show SmoothBranching.grad f - SmoothBranching.grad g = SmoothBranching.grad (f - g) from
    funext fun z => funext fun _ => (pd_sub
      (h.left.ball.contDiff.differentiable hk z)
      (h.right.ball.contDiff.differentiable hk z)).symm]
  exact h.diff.grad

private theorem j1 (h : Twin (k+1) f g M d) : Twin k (j1 f) (j1 g) M d :=
  ((h.lower (by omega : k ≤ k+1)).prod h.grad).mono (max_le le_rfl le_rfl) le_rfl

private theorem j2 (h : Twin (k+2) f g M d) : Twin k (j2 f) (j2 g) M d := by
  have hk : (2 : ℕ∞ω) ≤ ↑(k+2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k+2)
  have e {a : V 4 → E} (ha : Solid (k+2) a M) :
      WJ.j2 a = (fun z => (WJ.j1 a z, SmoothBranching.grad (SmoothBranching.grad a) z)) :=
    funext fun _ => Prod.ext rfl (hess_grad (ha.ball.contDiff.of_le hk).contDiffAt)
  rw [e h.left, e h.right]
  exact ((h.j1.lower (by omega : k ≤ k+1)).prod h.grad.grad).mono
    (max_le le_rfl le_rfl) le_rfl

end Twin

private theorem local_twin [ClipAPI] (γ : ℕ)
    (hs : Solid (k+2) b.setup.localS.uncurry N) (M : ℝ) :
    ∃ C ≥ 0, ∀ {u v : U} {d}, Twin (k+2) u.uncurry v.uncurry M d →
      Solid k ((b.fitted γ u).uncurry - (b.fitted γ v).uncurry) (C * d) ∧
      Solid k ((b.plain γ u).uncurry - (b.plain γ v).uncurry) (C * d) := by
  let r : Jet1 (Vec ℝ) := (Pi.single 0 (2 * 1), 0)
  let pack1 : (Jet1 Ein.Settings × Jet1 G) → (Reduced.Param × Jet1 G) :=
    fun q => ((q.1, r, 0), q.2)
  let pack2 : (Jet1 Ein.Settings × Jet2 G) → (Reduced.Param × Jet2 G) :=
    fun q => ((q.1, r, 0), q.2)
  let p := fun q : Jet1 Ein.Settings × Jet1 G =>
    (q.1 : Jet1 Ein.Settings).1 - Ein.target ((clip γ).C (pack1 q))
  let r2 := (clip γ).form.resid ∘ pack2
  have hp : ContDiff ℝ ∞ p := by
    have h1 : ContDiff ℝ ∞ pack1 :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    exact (contDiff_fst.comp contDiff_fst).sub
      (((ClipAPI.C_cd γ).comp h1).prodMk contDiff_const)
  have hr : ContDiff ℝ ∞ r2 := (ClipAPI.resid_cd γ).comp
    ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  obtain ⟨Q, C, c1, h1⟩ := Twin.comp (k+1) (max N M) hp
  obtain ⟨_, D, d1, h2⟩ := Twin.comp k (max Q M) hr
  have ef (u : U) : (b.fitted γ u).uncurry =
      p ∘ (fun z => (j1 b.setup.localS.uncurry z, j1 u.uncurry z)) := by
    unfold fitted dry
    rw [j_rise]
    funext z
    change b.setup.localS.uncurry z - (Ground.curry _ : W).uncurry z = _
    rw [Ground.uncurry_curry]
    rfl
  have ep (u : U) : (b.plain γ u).uncurry =
      r2 ∘ (fun z => (j1 (b.fitted γ u).uncurry z, j2 u.uncurry z)) := by
    unfold plain dry
    rw [j_rise, Ground.uncurry_curry]
    rfl
  refine ⟨D*C, mul_nonneg (zero_le_one.trans d1) (zero_le_one.trans c1),
    fun {u v d} ht => ?_⟩
  have hd := ht.diff.ball.nonneg
  have hf : Twin (k+1) (b.fitted γ u).uncurry (b.fitted γ v).uncurry Q (C*d) := by
    rw [ef, ef]
    exact h1 ((Twin.refl hs hd).j1.prod ht.j1)
  rw [ep, ep, mul_assoc]
  exact ⟨(hf.diff.lower (Nat.le_succ k)).mono (le_mul_of_one_le_left hf.diff.ball.nonneg d1),
    (h2 (hf.j1.prod (ht.j2.mono le_rfl (le_mul_of_one_le_left hd c1)))).diff⟩

private theorem sense_est {span : ℝ} (hs : 0 < span) (hp : 0 < P) (w : ℕ → U)
    (hw : ∀ i, Profile k (w i)) (per : ∀ i, Function.Periodic (w i) P)
    (c : ℕ) (zero : ∀ i ≥ c, w i = 0) :
    ∃ C ≥ 0, ∀ {u v : U} {M d}, Twin k u.uncurry v.uncurry M d →
      ∀ n i, ‖senses span w u n i - senses span w v n i‖ ≤ C * d := by
  choose L hL using (fun i => ball_period (hw i) (per i) hp)
  let K := ∑ i ∈ Finset.range c, L i
  have nn : 0 ≤ K := Finset.sum_nonneg fun i _ => (hL i).nonneg
  have bound (i : ℕ) (t x) : ‖w i t x‖ ≤ K := by
    by_cases hi : i < c
    · rw [← Ground.uncurry_tx (w i)]
      exact le_trans ((hL i).norm_le trivial) (Finset.single_le_sum
        (fun j _ => (hL j).nonneg) (Finset.mem_range.mpr hi))
    · rw [zero i (le_of_not_gt hi), Pi.zero_apply, Pi.zero_apply, norm_zero]
      exact nn
  refine ⟨10 * K * (span/2), by positivity, fun {u v _ d} h n i => ?_⟩
  unfold senses
  have wi := (hw i).cd.continuous
  rw [← sample_sub (sampleCont_dot wi
      (fun _ _ _ => h.left.ball.contDiff.continuous.continuousAt))
      (sampleCont_dot wi (fun _ _ _ => h.right.ball.contDiff.continuous.continuousAt)),
    mul_right_comm _ _ d]
  refine sample_bound hs (fun t _ x _ => ?_)
  rw [Pi.sub_apply, Pi.sub_apply, ← dotProduct_sub]
  have hd : ‖u t x - v t x‖ ≤ d := by
    rw [← Ground.uncurry_tx u, ← Ground.uncurry_tx v]
    exact h.diff.ball.norm_le trivial
  apply le_trans (norm_dotProduct_le ..)
  norm_num
  gcongr
  · exact bound _ _ _

private theorem solid_sum (s : Finset ℕ) (p : ℕ → V 4 → E) (L : ℕ → ℝ)
    (h : ∀ i, Solid k (p i) (L i)) :
    Solid k (fun z => ∑ i ∈ s, p i z) (∑ i ∈ s, L i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Solid.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem target_solid {a : V 4 → Vec ℝ} (ha : Solid k a M) :
    Solid k (fun z => Ein.target (a z)) M :=
  (ha.prod Solid.zero).mono (max_le le_rfl ha.ball.nonneg)

private theorem Solid.smul_const (h : Solid k f M) (c : ℝ) :
    Solid k (fun z => c • f z) (|c| * M) :=
  ⟨h.ball.smul c, fun n z => congrArg _ (h.per n z)⟩

private theorem flick_est (h : b.Conducts pad) (reg : b.setup.Smooth k)
    (per : b.setup.Periodic P) :
    ∃ C ≥ 0, ∀ {u v : U} {M d}, Twin k u.uncurry v.uncurry M d →
      Solid k ((b.flick u).uncurry - (b.flick v).uncurry) (C * d) := by
  obtain ⟨B, bn, hb⟩ := sense_est h.span per.pos _ reg.recvX per.recvX _
    (fun i hi => (h.timed.zeroX i hi).1)
  choose L hL using (fun i => solid_period (reg.sendX i) (per.sendX i) per.pos)
  let C := ∑ i ∈ Finset.range b.setup.nx, B * L i
  have cn : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg bn (hL i).ball.nonneg
  refine ⟨C, cn, fun {u v _ d} ht => ?_⟩
  let atSlab (n) := b.flickAt (b.setup.readX u n) - b.flickAt (b.setup.readX v n)
  have bound (n) : Solid k (atSlab n) (C * d) := by
    unfold C
    let r i := b.setup.readX u n i - b.setup.readX v n i
    rw [Finset.sum_mul, show atSlab n = (fun z => ∑ i ∈ Finset.range b.setup.nx,
      r i • Ein.target ((b.setup.sendX i).uncurry z)) by
        simp only [r, sub_smul, Finset.sum_sub_distrib]; rfl]
    refine solid_sum _ _ _ (fun i => ?_)
    rw [mul_right_comm _ _ d]
    exact ((target_solid (hL i)).smul_const _).mono
      (mul_le_mul_of_nonneg_right (hb ht n i) (hL i).ball.nonneg)
  have germ (z : V 4) : (b.flick u).uncurry - (b.flick v).uncurry =ᶠ[𝓝 z] atSlab (b.mark z) :=
    (h.flick_germ u z).sub (h.flick_germ v z)
  refine ⟨CBall.of_singleton (mul_nonneg cn ht.diff.ball.nonneg) ?_, fun n z => ?_⟩
  · exact fun z _ => ((bound (b.mark z)).ball.singleton trivial).congr_nhds
      (by rintro _ rfl; exact germ _)
  · rw [(germ _).self_of_nhds, (germ z).self_of_nhds,
      show b.mark (z + tx 0 (Micro.grid n)) = b.mark z by simp [mark]]
    exact (bound _).per n z

/-- Estimates with two derivatives spent, global, for torus input. -/
theorem tempered [ClipAPI] (h : b.Ready m g₀ obstacle P) (hm : 1 ≤ m) (γ : ℕ) :
    ∃ C ≥ 0, ∀ {u : U} {d}, d ≤ 1 →
      Solid (high m + 2) (u.uncurry - b.q.uncurry) d →
      Profile (high m) u ∧
      Profile (high m) (b.tune γ u) ∧
      Solid (high m) ((b.plain γ u).uncurry - (b.plain γ b.q).uncurry) (C * d) ∧
      Solid (high m) ((b.tune γ u).uncurry - b.setup.localS.uncurry) (C * d) ∧
      (∀ n i, ‖b.bias u n i - b.xi n i‖ ≤ C * d) ∧
      (∀ n i, b.setup.na ≤ i → b.bias u n i = 0) := by
  have hk : ((high m + 2 : ℕ) : ℕ∞) ≤ ((20 * m : ℕ) : ℕ∞) := by
    exact_mod_cast show high m + 2 ≤ 20 * m by unfold high; omega
  have reg := h.regular.of_le hk
  obtain ⟨_, hc⟩ := h.conducts
  obtain ⟨M, hM⟩ := solid_period (h.profile.of_le hk) h.period h.scene.pos
  obtain ⟨_, hS⟩ := solid_period reg.localS h.scene.localS h.scene.pos
  obtain ⟨X, xn, ex⟩ := flick_est hc reg h.scene
  obtain ⟨F, fn, ef⟩ := local_twin γ hS (1 + M)
  obtain ⟨A, _, ea⟩ := sense_est hc.span h.scene.pos _ reg.recvA h.scene.recvA _
    (fun i hi => (hc.timed.zeroA i hi).1)
  refine ⟨max (F+X) A, le_max_of_le_left (add_nonneg fn xn), fun {u d} hd hu => ?_⟩
  have dn := hu.ball.nonneg
  have le : high m ≤ high m + 2 := by omega
  have t : Twin (high m + 2) u.uncurry b.q.uncurry (1+M) d :=
    ⟨by simpa using (hu.mono hd).add hM, hM.mono (le_add_of_nonneg_left zero_le_one), hu⟩
  obtain ⟨fit, pl⟩ := ef t
  have dt : Solid (high m) ((b.tune γ u).uncurry - b.setup.localS.uncurry)
      (max (F + X) A * d) := by
    refine Solid.mono ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) dn)
    rw [add_mul, show (b.tune γ u).uncurry = b.setup.localS.uncurry +
      (((b.fitted γ u).uncurry - (b.fitted γ b.q).uncurry) -
        ((b.flick u).uncurry - (b.flick b.q).uncurry)) by rfl, add_sub_cancel_left]
    exact fit.sub ((ex t).lower le)
  have ht := dt.add (hS.lower le)
  rw [sub_add_cancel] at ht
  refine ⟨(t.left.lower le).prof, ht.prof,
    pl.mono (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_add_of_nonneg_right xn)) dn),
    dt, fun n i => ?_, fun n i hi => ?_⟩
  · have e : b.xi = -b.setup.readA b.q := eq_neg_of_add_eq_zero_left ((add_comm ..).trans h.output)
    rw [bias, e]
    simp only [Pi.neg_apply, ← neg_sub', norm_neg]
    exact le_trans (ea t n i) (mul_le_mul_of_nonneg_right (le_max_right ..) dn)
  · simp only [bias, Pi.neg_apply, hc.timed.readA_zero u n hi, neg_zero]

/-! ## Making the loads -/

private theorem torus (hf : CBall k univ f d) (hs : ∀ z, 0.25 < R z → f z = 0) :
    ∃ g, Solid k g d ∧ ∀ z, sp z ∈ Ha.cube → g =ᶠ[𝓝 z] f := by
  let g := f ∘ reduce4
  have per (n) : Function.Periodic g (tx 0 (Micro.grid n)) :=
    fun z => congrArg f (reduce4_add_latt4 z n)
  have eq (z : V 4) (hz : sp z ∈ Ha.cube) : g =ᶠ[𝓝 z] f := by
    by_cases h : ‖sp z‖ < 1/2
    · filter_upwards [continuous_sp.norm.continuousAt (Iio_mem_nhds h)] with y hy using
        congrArg f (reduce4_eq hy)
    have h' : 0.25 < torRad (sp z) := by
      rw [torRad_eq hz]
      exact lt_of_lt_of_le (by norm_num) ((not_lt.mp h).trans (norm_le_rad _))
    filter_upwards [(continuous_torRad.comp continuous_sp).continuousAt (Ioi_mem_nhds h')]
      with y hy
    obtain ⟨n, hn⟩ := exists_reduce4 y
    change 0.25 < torRad (sp y) at hy
    change f (reduce4 y) = _
    rw [hs _ (hy.trans_le (torRad_le _))] -- RHS
    rw [hn]
    exact hs _ (hy.trans_le (by rw [R, sp_add, latt4, sp_tx]; exact torRad_min (sp y) n))
  refine ⟨g, ⟨CBall.of_translates hf (fun z _ => ?_), per⟩, eq⟩
  obtain ⟨n, hn⟩ := exists_grid_cube (sp z)
  have h := eq (z + tx 0 (Micro.grid n)) (by simpa [sp_add] using hn)
  refine ⟨tx 0 (Micro.grid n), trivial, ?_⟩
  filter_upwards [(tendsto_id.add tendsto_const_nhds).eventually h] with y hy using
    (per n y).symm.trans hy

private def zone (b : Burner) (r : ℝ) : Set (V 4) :=
  {z | -r ≤ b.side.dist z ∧ R z ≤ 0.19+r}

private def tube (b : Burner) (r : ℝ) : Set (V 4) := {z | z 0 ≤ r ∧ z ∈ b.zone r}

private theorem work_tube {r : ℝ} (hr : 0 ≤ r) (hz : z ∈ b.side.work 0) : z ∈ b.tube r :=
  ⟨hz.1.trans hr, (neg_nonpos_of_nonneg hr).trans hz.2.1, hz.2.2.trans (le_add_of_nonneg_right hr)⟩

private theorem bump {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {K L : Set Y} (hk : IsClosed K)
    (h : K ⊆ interior L) :
    ∃ p : Y → ℝ, ContDiff ℝ ∞ p ∧ (∀ y ∈ K, p =ᶠ[𝓝 y] 1) ∧
      (∀ y, y ∉ L → p =ᶠ[𝓝 y] 0) := by
  obtain ⟨p, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ Y) (n := ⊤) isOpen_interior.isClosed_compl hk
      (disjoint_compl_left.mono_right h)
  exact ⟨_, contMDiff_iff_contDiff.mp p.contMDiff,
    fun y hy => nhds_le_nhdsSet hy h1, fun y hy => nhds_le_nhdsSet
      (show y ∈ (interior L)ᶜ from fun he => hy (interior_subset he)) h0⟩

private theorem masks (b : Burner) {r s : ℝ} (hrs : r < s) (k : ℕ) :
    ∃ a : V 4 → ℝ, (∃ C, CBall k (b.tube s) a C) ∧
      (∀ z ∈ b.tube r, a =ᶠ[𝓝 z] 1) ∧ (∀ z, z ∉ b.tube s → a =ᶠ[𝓝 z] 0) := by
  have Z : IsClosed (b.zone r) :=
    (isClosed_le continuous_const b.side.continuous_dist).inter
      (isClosed_le continuous_R continuous_const)
  obtain ⟨p, hp, p1, p0⟩ := bump (L := b.zone s) Z (fun z hz =>
    mem_interior_iff_mem_nhds.mpr (inter_mem
      (b.side.continuous_dist.continuousAt (Ici_mem_nhds
        (lt_of_lt_of_le (neg_lt_neg hrs) hz.1)))
      (continuous_R.continuousAt (Iic_mem_nhds (hz.2.trans_lt (by gcongr))))))
  obtain ⟨q, hq, q1, q0⟩ := bump (L := Iic s) (K := Iic r) isClosed_Iic (by
    rw [interior_Iic]; exact fun _ hz => lt_of_le_of_lt hz hrs)
  let axis (z : V 4) := tx 0 (sp z)
  let a (z : V 4) := p (axis z) * q (z 0)
  have cd : ContDiff ℝ ∞ axis := (txCLE 3).contDiff.comp
    ((contDiff_const (c := (0:ℝ))).prodMk (txCLE 3).symm.contDiff.snd)
  have mem {z t} : axis z ∈ b.zone t ↔ z ∈ b.zone t := by
    unfold axis zone
    cases b.side <;> simp [Side.dist, R]
  refine ⟨a, ?_, ?_, ?_⟩
  · have ca : ContDiff ℝ k a :=
      ((hp.comp cd).mul (hq.comp (contDiff_apply ℝ ℝ 0))).of_le (finite_le k)
    obtain ⟨C, hc⟩ := exists_cBall (compact_box r s (0.19+s))
      (fun _ _ => ca.contDiffAt)
    refine ⟨C, hc.of_translates (fun z hz => ?_)⟩
    rcases le_total r (z 0) with h|h
    · exact ⟨0, by rw [add_zero]; exact ⟨⟨h, hz.1⟩, hz.2.2⟩,
        .of_forall (fun _ => by simp)⟩
    let v := tx (r - z 0) (0 : V 3)
    have e : (z + v) 0 = r := by simp [v]
    have spv : sp v = 0 := sp_tx _ _
    refine ⟨v, ⟨by rw [e]; exact left_mem_Icc.mpr hrs.le,
      by rw [R, sp_add, spv, add_zero]; exact hz.2.2⟩, ?_⟩
    filter_upwards [ct.continuousAt.eventually (q1 _ h),
      ((continuous_id.add continuous_const).continuousAt).eventually
        (ct.continuousAt.eventually (q1 _ (show (z+v) 0 ≤ _ from e.le)))] with y hy hv
    change q ((y+v) 0) = 1 at hv
    simp only [a, axis, sp_add, spv, add_zero, hv, hy, Pi.one_apply]
  · intro z hz
    filter_upwards [cd.continuous.continuousAt.eventually (p1 _ (mem.mpr hz.2)),
      ct.continuousAt.eventually (q1 _ hz.1)] with y hp' hq' using
      (congrArg₂ (· * ·) hp' hq').trans (one_mul _)
  · intro z hz
    rcases not_and_or.mp hz with h|h
    · filter_upwards [ct.continuousAt.eventually (q0 _ h)] with y hy using
        mul_eq_zero_of_right _ hy
    · filter_upwards [cd.continuous.continuousAt.eventually (p0 _ (mem.not.mpr h))] with y hy
        using mul_eq_zero_of_left hy _

private theorem surface (b : Burner) (k : ℕ) {r s : ℝ} (hrs : r < s) (hs : s < 0.001) :
    ∃ C ≥ 0, ∀ f : V 4 → E, ∀ d, CBall k (b.tube s) f d →
      ∃ p, Solid k p (C*d) ∧ (∀ z ∈ b.tube r, p =ᶠ[𝓝 z] f) ∧
        ∀ z, sp z ∈ Ha.cube → (z ∈ b.tube s → f z = 0) → p z = 0 := by
  obtain ⟨a, ⟨A, ha⟩, inside, off⟩ := masks b hrs k
  have low {t} (ht : t < 0.001) {z} (hz : z ∈ b.tube t) : R z ≤ 0.25 :=
    hz.2.2.trans (by linarith only [ht])
  refine ⟨_, mul_nonneg (by positivity : (0:ℝ) ≤ 2^k) ha.nonneg, fun f d hf => ?_⟩
  have w := mask_ball ha hf
  have hz0 {z} (hz : z ∉ b.tube s) : a • f =ᶠ[𝓝 z] 0 :=
    (off z hz).mono fun _ hy => (congrArg (· • _) hy).trans (zero_smul _ _)
  have hg : CBall k univ (a • f) (2^k * A * d) := by
    refine CBall.of_singleton w.nonneg (fun z _ => ?_)
    by_cases hz : z ∈ b.tube s
    · exact w.singleton hz
    · exact (CBall.zero.mono w.nonneg).congr_nhds (by rintro _ rfl; exact hz0 hz)
  obtain ⟨p, hp, he⟩ := torus hg (fun _ hz =>
    (hz0 (fun hy => not_lt_of_ge (low hs hy) hz)).self_of_nhds)
  refine ⟨p, hp, fun z hz => ?_, fun z hc hz => ?_⟩
  · exact (he z (mem_cube_of_rad
      ((low (hrs.trans hs) hz).trans (by norm_num)))).trans
        ((inside z hz).mono fun _ hy => (congrArg (· • _) hy).trans (one_smul _ _))
  · rw [(he z hc).self_of_nhds]
    by_cases hi : z ∈ b.tube s
    · change a z • f z = _
      rw [hz hi, smul_zero]
    · exact (hz0 hi).self_of_nhds

private theorem cd_decode : ContDiff ℝ ∞ Reduced.decode :=
  contDiff_iff_contDiffAt.mpr fun _ => Reduced.decode_cd contDiffAt_id

/-- Perturb encoded field on a set, Lipschitz at fixed high order. -/
private theorem encoder {u : U} (hu : CBall k univ u.uncurry M) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ {s} {g : Glass} {d}, d ≤ ε →
      CBall k s (g - met u) d →
      CBall k s (Reduced.encode ∘ g - u.uncurry) (C*d) := by
  obtain ⟨L, _, hL⟩ := comp_ball cd_decode k M
  let V := {g : Mat 4 4 | g 1 1 ≠ 0}
  have ho : IsOpen V := isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨r, hr, hs⟩ := ((isCompact_closedBall (0 : G) M).image cd_decode.continuous)
    |>.exists_cthickening_subset_open ho (by
      rintro _ ⟨y, _, rfl⟩
      change Reduced.decode y 1 1 ≠ 0
      rw [Reduced.decode_entry]
      exact Real.exp_ne_zero _)
  obtain ⟨p, hp, e⟩ := exists_global_contDiff (f := Reduced.encode) le_rfl
    Metric.isClosed_cthickening ho hs
    (fun _ hx => (Reduced.encode_cd contDiffAt_id hx).contDiffWithinAt)
  obtain ⟨C, nn, hc⟩ := lip_ball hp k (r+L)
  refine ⟨_, hr, C, nn, fun {s g d} hd h => ?_⟩
  have hm : CBall k s (met u) L := (hL hu).restrict (subset_univ _)
  have hg : CBall k s g (r+L) := by simpa using (h.mono hd).add hm
  have near (z) (x) (hx : dist x (met u z) ≤ r) : p =ᶠ[𝓝 x] Reduced.encode :=
    e _ (Metric.mem_cthickening_of_dist_le _ _ _ _
      ⟨u.uncurry z, mem_closedBall_zero_iff.mpr (hu.norm_le trivial), rfl⟩ hx)
  have eq : p ∘ met u = u.uncurry :=
    funext fun z => (near z _ (by simpa using hr.le)).self_of_nhds.trans (Reduced.encode_decode _)
  refine (hc hg (hm.mono (le_add_of_nonneg_left hr.le)) h).congr_nhds (fun z hz => ?_)
  rw [eq]
  exact ((near z _ (by rw [dist_eq_norm]; exact (h.norm_le hz).trans hd)).symm.comp_tendsto
    (hg.contDiffAt z hz).continuousAt).sub .rfl

private def Room (b : Burner) (γ : ℕ) (r : ℝ) : Prop :=
  ∀ z ∈ b.deck, ∀ x, ‖x - b.q.uncurry z‖ ≤ r →
    Ha.Safe γ x ∧ (R z = 0.19 → Rises (Reduced.decode x) (fderiv ℝ R z))

private theorem space [ClipAPI] (h : b.Ready m g₀ obstacle P) :
    ∃ γ, ∃ r > 0, Room b γ r := by
  let K := b.deck ∩ {z | z 0 ∈ Icc 0 P}
  have kc : IsCompact K :=
    (compact_box 0 P 0.192).of_isClosed_subset
      (((isClosed_le continuous_const b.side.continuous_dist).inter
        (isClosed_le continuous_R continuous_const)).inter (isClosed_Icc.preimage ct))
      (fun _ hz => ⟨hz.2, hz.1.2⟩)
  have cq := h.profile.cd.continuous
  obtain ⟨γ, hg⟩ := (ClipAPI.eventually_safe (kc.image cq)
    (by rintro _ ⟨z,hz,rfl⟩; exact h.good z hz.1)).exists
  have room : ∀ᶠ v in 𝓝 (0:G), ∀ z ∈ K, Ha.Safe γ (b.q.uncurry z + v) ∧
      (R z = 0.19 → Rises (Reduced.decode (b.q.uncurry z + v)) (fderiv ℝ R z)) := by
    refine kc.eventually_forall_of_forall_eventually (fun z hz => ?_)
    have cq' : Tendsto (fun p : G × V 4 => b.q.uncurry p.2 + p.1) (𝓝 (0,z))
        (𝓝 (b.q.uncurry z)) := by
      simpa [ContinuousAt, Pi.add_def, Function.comp_def] using
        ((cq.comp continuous_snd).add continuous_fst).continuousAt (x := ((0:G), z))
    refine Eventually.and (cq' ((ClipAPI.isOpen_safe γ).mem_nhds (hg _ ⟨z,hz,rfl⟩))) ?_
    by_cases he : R z = 0.19
    · have cd := cd_R (by rw [he]; norm_num : 0 < R z)
      have c := (cd.continuousAt_fderiv (by simp)).comp
        (continuous_snd.continuousAt (x := ((0:G), z)))
      exact (((cd_decode.continuous.continuousAt.tendsto.comp cq').prodMk_nhds
        c).eventually (open_rises (h.stop z hz.1 he))).mono fun _ hx _ => hx
    exact ((((continuous_R.comp continuous_snd).continuousAt (x := ((0:G), z))).eventually
      (eventually_ne_nhds he))).mono fun _ hx e => (hx e).elim
  obtain ⟨r, hr, all⟩ := Metric.mem_nhds_iff.mp room
  refine ⟨γ, _, half_pos hr, fun z hz x hx => ?_⟩
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico h.scene.pos (z 0) 0).exists
  rw [zero_add] at hn
  let v := tx (n • P) (0 : V 3)
  have spv (y) : sp (y + v) = sp y := by rw [sp_add]; simp [v]
  have rv : (fun y => R (y + v)) = R := funext fun _ => by simp [R, spv]
  have d : b.side.dist (z + v) = b.side.dist z := by cases b.side <;> simp [Side.dist, R, spv]
  have add : (z+v) 0 = z 0 + n • P := by simp [v]
  have he : b.q.uncurry (z+v) = b.q.uncurry z := by
    unfold Ground.uncurry; rw [add, spv, h.period.zsmul n _]
  have hrv : R (z + v) = R z := congrFun rv z
  have hk : z + v ∈ K :=
    ⟨⟨d.trans_ge hz.1, hrv.trans_le hz.2⟩,
      show (z+v) 0 ∈ Icc 0 P by rw [add]; exact Ico_subset_Icc_self hn⟩
  have result := all (mem_ball_zero_iff.mpr (hx.trans_lt (half_lt_self hr))) _ hk
  rwa [he, add_sub_cancel, hrv, ← fderiv_comp_add_right, rv] at result

private theorem tube_deck {r : ℝ} (hr : r < 0.001) (hz : z ∈ b.tube r) :
    b.deck ∈ 𝓝 z :=
  inter_mem (b.side.continuous_dist.continuousAt
    (Ici_mem_nhds ((neg_lt_neg hr).trans_le hz.2.1)))
    (continuous_R.continuousAt (Iic_mem_nhds (hz.2.2.trans_lt (by linarith only [hr]))))

private def Represents (b : Burner) (σ : ℝ) (g : Glass) (u : U) : Prop :=
  ∀ z ∈ b.tube (σ/4), met u =ᶠ[𝓝 z] g ∧ ∀ v : U, met (u + v) =ᶠ[𝓝 z] update g v

private theorem represent (dec : EqOn (met b.q) g₀ b.deck)
    (hq : Solid k b.q.uncurry M) (hi : k ≤ input m)
    {σ : ℝ} (hs : σ ∈ Ioc (0:ℝ) 0.001) (D : ℝ) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ {δ fixed a g}, δ ≤ ε →
      Comparison b.side (input m) D σ g₀ δ fixed a g →
      ∃ u, Represents b σ g u ∧ Solid k (u.uncurry - b.q.uncurry) (C*δ) := by
  have hs' := (half_lt_self hs.1).trans_le hs.2
  have hv : σ/4 < σ/2 := by linarith only [hs.1]
  obtain ⟨_, hr, _, hc, encode⟩ := encoder hq.ball
  obtain ⟨_, hl, patch⟩ := surface (E := G) b k hv hs'
  refine ⟨_, hr, _, mul_nonneg hl hc, fun {δ _ _ g} hd cmp => ?_⟩
  have buf {z} (hz : z ∈ b.deck) := buffer_nhds hz.1 hz.2
  have hd' : CBall k (b.tube (σ/2)) (g - met b.q) δ := by
    refine ((cmp.close.lower hi).restrict (fun z hz => ⟨mem_of_mem_nhds (buf
      (mem_of_mem_nhds (tube_deck hs' hz))), hz.1.trans (le_trans hs'.le (by norm_num))⟩)).congr_nhds
      (fun z hz => EventuallyEq.sub .rfl ?_)
    filter_upwards [tube_deck hs' hz] with y hy using dec hy
  obtain ⟨f, hf, eq, -⟩ := patch _ _ (encode hd hd')
  let u := Ground.curry (f + b.q.uncurry)
  refine ⟨u, fun z hz => ?_, by unfold u; rwa [Ground.uncurry_curry,
    add_sub_cancel_right, mul_assoc]⟩
  have eu : u.uncurry =ᶠ[𝓝 z] Reduced.encode ∘ g := by
    rw [show u.uncurry = _ from Ground.uncurry_curry _]
    exact (eq z hz).mono fun _ hy =>
      (congrArg (· + _) hy).trans (sub_add_cancel _ _)
  constructor
  · filter_upwards [eu, buf (mem_of_mem_nhds (tube_deck (hv.trans hs') hz))]
      with y he hy using (congrArg Reduced.decode he).trans
        (Reduced.decode_encode_sliced (cmp.geometry.sliced _ hy))
  · intro v
    exact eu.mono fun y hy => congrArg (fun x => Reduced.decode (x + v.uncurry y)) hy

variable [Reduced.ReducedAPI] [ClipAPI] [Ein.Reduction]

/-- The forcing is the negative of the local residual on the work set
plus a margin. It vanishes through an inflow strip, and before and
after the splice window. -/
private theorem force (b : Burner) (m γ : ℕ)
    {σ : ℝ} (hs : σ ∈ Ioc (0:ℝ) 0.001) :
    ∃ L ≥ 0, ∀ {g₀ ob P pad u M D δ fixed a g},
      Loaded b m g₀ ob P pad γ u →
      Represents b σ g u →
      CBall (high m) univ ((b.plain γ u).uncurry - (b.plain γ b.q).uncurry) M →
      Comparison b.side (input m) D σ g₀ δ fixed a g →
      ∃ f : U, Solid (high m) f.uncurry (L*M) ∧ b.Safe (σ/2) f ∧
        (∀ t, t ∉ Icc a (a+D) → f t = 0) ∧
        (∀ z ∈ b.side.work 0, (((b.ink γ u).F u) + f).uncurry =ᶠ[𝓝 z] 0) := by
  have hs' : σ/4 < 0.001 := by linarith only [hs.1, hs.2]
  obtain ⟨_, nn, patch⟩ := surface (E := G) b (high m) (by
    linarith only [hs.1] : 0 < σ/4) hs'
  refine ⟨_, nn, fun {g₀ ob P pad u M D δ fixed a g} h rep hd cmp => ?_⟩
  have hm := h.order
  have hk : (2 : ℕ∞) ≤ ((20*m : ℕ) : ℕ∞) := by
    exact_mod_cast show 2 ≤ 20*m by omega
  have cd : ContDiff ℝ 2 b.q.uncurry := (h.ready.profile.of_le hk).cd
  have hs0 : ContDiff ℝ 1 b.setup.localS.uncurry :=
    (h.ready.regular.localS.of_le (le_trans (by decide) hk)).cd
  have q0 (z) (hz : b.deck ∈ 𝓝 z) : (b.plain γ b.q).uncurry z = 0 := by
    refine plain_zero hs0.contDiffAt cd.contDiffAt (h.q_safe z (mem_of_mem_nhds hz)) ?_
    filter_upwards [interior_mem_nhds.mpr hz] with y hy using h.ready.vac _ hy
  obtain ⟨p, hp, he, off⟩ := patch _ _ (hd.neg.restrict (subset_univ _))
  have clear (z) (hc : sp z ∈ Ha.cube)
      (ho : b.side.dist z < σ/2 ∨ z 0 ∉ Icc a (a+D)) : p z = 0 := by
    refine off z hc (fun hz => ?_)
    have vac : Vac g z := by
      rcases lt_or_ge (b.side.dist z) (σ/2) with hl|hl
      · exact cmp.collar _ (abs_le.mpr
          ⟨le_trans (by linarith only [hs.1]) hz.2.1, hl.le.trans (half_le_self hs.1.le)⟩)
      · exact cmp.intact _ ((half_pos hs.1).le.trans hl)
          (hz.2.2.trans_lt (by linarith only [hs'])) (ho.resolve_left (not_lt.mpr hl))
    have d := tube_deck hs' hz
    rw [Pi.neg_apply, Pi.sub_apply, q0 z d,
      plain_zero hs0.contDiffAt (h.cd.of_le (by decide)).contDiffAt
        (h.u_safe z (mem_of_mem_nhds d)) (vac.congr (rep z hz).1),
      sub_zero, neg_zero]
  refine ⟨Ground.curry p, by rwa [Ground.uncurry_curry], ?_, ?_, ?_⟩
  · intro z hc he
    rw [Ground.uncurry_curry]
    exact clear z hc (.inl he)
  · intro t ht
    funext x
    obtain ⟨n, hn⟩ := exists_grid_cube x
    exact (hp.per n (tx t x)).symm.trans (clear _
      (by simpa [sp_add] using hn) (.inr (by simpa using ht)))
  · intro z hz
    filter_upwards [he _ (work_tube le_rfl hz),
      eventually_eventually_nhds.mpr (work_deck _ hz)] with y ey dy
    change ((b.ink γ u).F u).uncurry y + (Ground.curry p).uncurry y = 0
    rw [Ground.uncurry_curry, ey, Pi.neg_apply, Pi.sub_apply, q0 y dy,
      sub_zero, h.F_plain dy, add_neg_cancel]

variable [Ein.Evolution]

/-- Start the chamber repair, lasting through time zero. -/
private theorem spin (h : b.Ready m g₀ obstacle P) (hm : 10 ≤ m) :
    b.Spins m g₀ obstacle := by
  intro D hD σ hs
  have hk : ((high m + 2 : ℕ) : ℕ∞) ≤ ((20*m : ℕ) : ℕ∞) := by
    exact_mod_cast show high m + 2 ≤ 20*m by unfold high; omega
  obtain ⟨γ, r, hr, room⟩ := space h
  obtain ⟨η, hη, lag, hl, B, hp, ρ, hρ, decay, burns⟩ :=
    h.burns D hD (σ/2) ⟨half_pos hs.1, (half_le_self hs.1.le).trans hs.2⟩
  obtain ⟨pad, hc⟩ := h.conducts
  obtain ⟨M, hM⟩ := solid_period (h.profile.of_le hk) h.period h.scene.pos
  obtain ⟨ε, he, C, c0, repr⟩ := represent (m := m) h.decodes hM
    (by unfold high input; omega) hs D
  obtain ⟨E', e0, build⟩ := tempered h (by omega) γ
  obtain ⟨L, l0, forge⟩ := force b m γ hs
  obtain ⟨N, n0, lip⟩ := lip_ball cd_decode m (r+M)
  let R₀ := L * (E' * C) + 1
  have rp : 0 < R₀ := add_pos_of_nonneg_of_pos
    (mul_nonneg l0 (mul_nonneg e0 c0)) zero_lt_one
  let J := (N + 1) * R₀
  have jp : 0 < J := mul_pos (add_pos_of_nonneg_of_pos n0 zero_lt_one) rp
  have tiny : ∀ᶠ δ in 𝓝 (0:ℝ), δ ≤ ε ∧ C*δ ≤ 1 ∧ C*δ ≤ η ∧ E'*(C*δ) ≤ η ∧
      R₀*δ ≤ η ∧ C*δ + B*(R₀*δ) ≤ r := by
    have mul {f : ℝ → ℝ} (hf : Tendsto f (𝓝 0) (𝓝 0)) (a : ℝ) :
        Tendsto (fun δ => a*f δ) (𝓝 0) (𝓝 0) := by simpa using hf.const_mul a
    have hC := mul tendsto_id C
    have last : Tendsto (fun δ => C*δ + B*(R₀*δ)) (𝓝 0) (𝓝 0) := by
      simpa using hC.add (mul (mul tendsto_id R₀) B)
    exact Eventually.and (ge_mem_nhds he)
      ((hC.eventually (ge_mem_nhds zero_lt_one)).and ((hC.eventually (ge_mem_nhds hη)).and
        (((mul hC E').eventually (ge_mem_nhds hη)).and
          (((mul tendsto_id R₀).eventually (ge_mem_nhds hη)).and
            (last.eventually (ge_mem_nhds hr))))))
  obtain ⟨d, hd, wear⟩ := Metric.mem_nhds_iff.mp tiny
  refine ⟨_, half_pos hd, J*B, mul_pos jp hp, lag, hl, fun t => J*ρ t,
    fun t => ⟨mul_nonneg jp.le (hρ t).1, mul_le_mul_of_nonneg_left (hρ t).2 jp.le⟩,
    by simpa using decay.const_mul J, ?_⟩
  rintro δ ⟨dp, dt⟩ a _ g fixed cmp
  obtain ⟨dε,d1,dη,eη,fη,dr⟩ := wear (mem_ball_zero_iff.mpr
    (show ‖δ‖ < d from (Real.norm_of_nonneg dp.le).trans_lt (dt.trans_lt (half_lt_self hd))))
  have fpos := mul_pos rp dp
  have cr := le_trans (le_add_of_nonneg_right (mul_pos hp fpos).le) dr
  obtain ⟨u, rep, ub⟩ := repr dε cmp
  obtain ⟨up, tp, plain, st, χ, bias⟩ := build d1 ub
  have loaded : Loaded b m g₀ obstacle P pad γ u := by
    have wle : (1 : ℕ∞) ≤ ((20*m : ℕ) : ℕ∞) := by
      exact_mod_cast show 1 ≤ 20*m by omega
    have high3 : (3 : ℕ∞) ≤ (high m : ℕ∞) := by
      exact_mod_cast show 3 ≤ high m by unfold high; omega
    exact ⟨h, ⟨hc, fun i => ((h.regular.sendX i).of_le wle).cd⟩, by omega,
      fun z hz => (room z hz _ (by simpa using hr.le)).1,
      fun z hz => (room z hz _ ((ub.ball.norm_le (mem_univ z)).trans cr)).1,
      (up.of_le high3).cd, (tp.of_le (le_trans (by decide) high3)).cd⟩
  obtain ⟨f, fs, safe, time, blank⟩ := forge loaded rep plain.ball cmp
  have ff := fs.ball.mono (show _ ≤ R₀*δ by
    unfold R₀
    rw [add_mul, one_mul, mul_assoc, mul_assoc]
    exact le_add_of_nonneg_right dp.le)
  obtain ⟨v, vp, vs, early, vb, solves⟩ := burns _ _ _ tp (st.ball.mono eη)
    (fun n i => le_trans (χ n i) eη) bias up
    ((ub.ball.lower (by omega)).mono dη) _ ⟨fpos, fη⟩ _ f fs.prof ff safe time
  have product (t) : J * ρ t * δ = (N+1) * (ρ t * (R₀*δ)) := by
    unfold J
    rw [mul_assoc (N+1), mul_assoc, mul_assoc, mul_left_comm R₀]
  have nn (t) := mul_nonneg (hρ t).1 fpos.le
  refine ⟨v, loaded.starts hs.1 ?_ vp ?_ vs early ?_ ?_⟩
  · intro z hz
    have he := rep z (work_tube (by have := hs.1; positivity) hz)
    exact ⟨he.1, he.2 v⟩
  · intro z
    rw [product]
    exact (vb z).trans (le_mul_of_one_le_left (nn _) (le_add_of_nonneg_left n0))
  · intro z hz
    have km : m ≤ firm m := by unfold firm; omega
    have tv : CBall m {z} v.uncurry (ρ (z 0-a) * (R₀*δ)) :=
      CBall.lower (k := firm m) ⟨nn _, fun _ _ => vp.cd.contDiffAt, by rintro _ rfl; exact vb _⟩ km
    have km' : m ≤ high m + 2 := by unfold high; omega
    have uq := (ub.ball.lower km').singleton (mem_univ z)
    have q := (hM.ball.lower km').singleton (mem_univ z)
    have wq : CBall m {z} ((u+v).uncurry - b.q.uncurry) r := by
      change CBall m {z} ((u.uncurry + v.uncurry) - b.q.uncurry) r
      rw [add_sub_right_comm]
      exact (uq.add (tv.mono (mul_le_mul_of_nonneg_right (hρ _).2 fpos.le))).mono dr
    obtain ⟨safeW, rises⟩ := room z (mem_of_mem_nhds (work_deck _ hz)) _
      (wq.norm_le (mem_singleton _))
    refine ⟨ClipAPI.safe_good safeW, rises, ?_⟩
    have w := wq.add q
    have u' := (uq.mono cr).add q
    rw [sub_add_cancel] at w u'
    have cv := lip w u' (d := _) (by
      change CBall _ _ ((u.uncurry + v.uncurry) - u.uncurry) _
      simpa using tv)
    rw [product]
    exact le_trans (cv.bound _ (mem_singleton _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (nn _))
  · intro z hz
    filter_upwards [work_deck _ hz, blank z hz] with y hy he using (solves hy).trans he

public theorem Ready.turns (h : b.Ready m g₀ obstacle P) (hm : 10 ≤ m) :
    Turns b.side m g₀ obstacle :=
  toTurns h hm (spin h hm)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Burner
