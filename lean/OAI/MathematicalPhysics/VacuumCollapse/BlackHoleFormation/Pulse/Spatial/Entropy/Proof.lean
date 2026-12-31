module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.EntropyAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Sobolev
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Global
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Assembling the conormal energy estimate

This file combines the following three ingredients.

* `Local`: estimates from pointwise hypotheses `Plan`;
* `Global`: a bootstrap turning pointwise into integrated estimates;
* `Sobolev`: turning integrated into pointwise estimates and
  translating between probes and conormal jets.

The estimate is assembled as follows:

1. organize availability of a `Plan`, given two tiers of
   bounds and compatible scales (`plan_levels`);
2. get boundary estimates in probe format;
3. verify the bootstrap hypotheses and deduce pointwise
   estimates, so far with some loss in the bad component;
4. on the past wing, remove this loss by the transport estimate
   at a maximum;
5. translate back.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
section
namespace Pulse.Spatial.Entropy

open SmoothBranching.Ultra
open Set Filter Topology
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section
open scoped SmoothBranching.Ultra.Grow

variable {U Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : System U Z} {b : Hy Box} {f : Hy (Data U Z)}
    {d A η M : Hy ℝ} {n : ℕ} {p : Hy Pt} {i : Probe}

/-! ## Probe bounds at two levels -/

/-- Bounds on u, good v, full v at one probe. -/
structure Triple (f : Hy (Data U Z)) (d : Hy ℝ) (p : Hy Pt) (i : Probe)
    (R L B : Hy ℝ) : Prop where
  u : i.eval d f.u p ◁ R
  g : Gproj (i.eval d f.v p) ◁ L
  v : i.eval d f.v p ◁ B

variable {R L B : Hy ℝ}

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem Triple.mono {R' L' B' : Hy ℝ} (h : Triple f d p i R L B)
    (hr : R ≲ R') (hl : L ≲ L') (hb : B ≲ B') :
    Triple f d p i R' L' B' :=
  ⟨h.u.mono hr, h.g.mono hl, h.v.mono hb⟩

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem Triple.raise {X Y : Hy ℝ} (h : Triple f d p i X (L*X) (B*X)) (r : X ≲ Y) :
    Triple f d p i Y (L*Y) (B*Y) :=
  h.mono r (.mul .rfl r) (.mul .rfl r)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem Triple.same
    (hu : i.eval d f.u p ◁ R) (hv : i.eval d f.v p ◁ R) :
    Triple f d p i R R R :=
  ⟨hu, hv.map Gproj, hv⟩

/-- A common smallness threshold. Squared, it suffices for A. -/
def small (A η : ℝ) := √A + |η|

namespace Input
open SmoothBranching.Ultra.Extensions

variable (h : Input S b f d A η M n)
include h

theorem M_pos : Ev (0 < M) := (h.A_pos.and h.major).mono fun hh => hh.1.trans_le hh.2
theorem A_bound : A ≲ M := .of_le (h.A_pos.mono le_of_lt) h.major

theorem depth (hp : Here S.wing b p) : Ev (p.x ∈ Icc (0:ℝ) (7/5)) :=
  (h.box.and hp).mono fun hh => hh.1.1.depth_mem hh.2.1.1

theorem depth_bound (hp : Here S.wing b p) : p.x ≲ 1 :=
  bound_one_iff.mpr ⟨_, (h.depth hp).mono fun hx =>
    by rw [abs_of_nonneg hx.1]; exact hx.2⟩

theorem round_u : Ev (Round S.wing b f.u) :=
  h.law.mono fun h => ⟨fun hp t => (h t _ hp).cu, fun hp t => (h t _ hp).hu⟩

theorem round_v : Ev (Round S.wing b f.v) :=
  h.law.mono fun h => ⟨fun hp t => (h t _ hp).cv, fun hp t => (h t _ hp).hv⟩

theorem σ_bound (hp : Here S.wing b p) : σ p.t ≲ 1 :=
  .of_le (.of_forall (σ_pos _).le)
    ((h.box.and hp).mono fun hh => σ_le_one (hh.1.2.trans hh.2.1.2.1.1))

theorem law_at (hp : Here S.wing b p) : Ev (∀ t, S.Law (f t) p) :=
  (h.law.and hp).mono fun hh t => hh.1 t p hh.2.1

theorem smooth_u (hp : Here S.wing b p) : Smooth f.u p :=
  (h.law_at hp).mono fun h t => (h t).cu

theorem smooth_v (hp : Here S.wing b p) : Smooth f.v p :=
  (h.law_at hp).mono fun h t => (h t).cv

/-! ## Changing the scale for low orders -/

private theorem extend_base {E : Type} [NormedAddCommGroup E]
    (w : S.wing = .past) (hp : Here S.wing b p)
    {g : Hy (Pt → E)} (hc : Ev (ContinuousAt g p))
    (cost : ∀ q : Hy Pt, Here S.wing b q → Ev (0 < q.x) → g q ◁ A) :
    g p ◁ A := by
  have hb := h.box.left
  rw [w] at hb hp cost
  have ex : Ev (∃ q, (b.Within .past q ∧ q.Regular) ∧ 0 < q.x ∧ ‖g p - g q‖ ≤ A) := by
    filter_upwards [hb, hp, hc, h.A_pos] with _ hb hp hc ha
    let r (x : ℝ) : Pt := ((p.t, x), p.q)
    have near : ContinuousAt (g ∘ r) p.x :=
      ContinuousAt.comp (f := r) hc (by unfold r; fun_prop)
    have hx : p.x ∈ closure (Ioc 0 b.stop) := by
      rw [closure_Ioc hb.1.ne, ← hb.past_depths]
      exact hp.1.1
    obtain ⟨x, hg, h₁, h₂⟩ := mem_closure_iff_nhds.mp hx _ (near (Metric.ball_mem_nhds _ ha))
    have hr : x ∈ b.depths .past := hb.past_depths.symm ▸ (show x ∈ Icc 0 b.stop from ⟨h₁.le, h₂⟩)
    exact ⟨r x, ⟨⟨hr, hp.1.2⟩, hp.2⟩, h₁, le_of_lt (by rw [← dist_eq_norm, dist_comm]; exact hg)⟩
  obtain ⟨q, hq⟩ := ev_exists.mp ex
  exact (Costs.of_le hq.right.right).via (cost q hq.left hq.right.left)

theorem low_at (hp : Here S.wing b p) (hi : i.cost ≤ n/2+1) :
    Ev (M = A) ∨ Triple f d p i A A A := by
  rcases h.low with eq|⟨w, low⟩
  · exact .inl eq
  right
  apply Triple.same
  · refine h.extend_base w hp
      (Ev.mono (h.smooth_u hp) fun c => (i.eval_smooth c).continuousAt) fun q hq hx =>
      cost_of_zoom h.d_ne hq.right (h.smooth_u hq)
        (low q (hq.left.and (hq.right.and hx))).1 hi
  · refine h.extend_base w hp
      (Ev.mono (h.smooth_v hp) fun c => (i.eval_smooth c).continuousAt) ?_
    intro q hq hx
    have hv := (low q (hq.left.and (hq.right.and hx))).2
    simp only [w, Wing.maxVPower, Real.rpow_zero, mul_one] at hv
    exact cost_of_zoom h.d_ne hq.right (h.smooth_v hq) hv hi

local notation "ε" => small A η

theorem eps_pos : Ev (0 < ε) := by unfold small; ugrow [h.A_pos]
theorem eps_tiny : ε ≺ 1 := by unfold small; ugrow [h.A_pos, h.A_small, h.η_small]
private theorem eps_big : A ≲ ε^2 ∧ A ≲ ε ∧ η ≲ ε := by
  unfold small; ugrow [h.A_pos, h.A_small]

omit h in
private theorem split_levels (X Y : Hy ℝ) (hy : Ev (0 < Y)) :
    ∃ ρ P : Hy ℝ, 1 ≲ P ∧ ρ*P ≐ X ∧ ρ ≲ Y ∧ (X ≲ ρ ∨ Y ≲ ρ) :=
  (bound_total X Y).elim
    (fun h => ⟨X, 1, .rfl, .of_ev_eq (.of_forall (mul_one _)), h, .inl .rfl⟩)
    (fun h => ⟨Y, X/Y, by ugrow [h, hy], by ugrow [hy], .rfl, .inr .rfl⟩)

/-- The pointwise hypotheses, from two groups of triple bounds.

All triples are priced in the ratios 1 : H : K·H. For the probes through
order k we ask bounds at price F, and for low orders additionally at the
bootstrap price M/ε (where ε = √A + |η|). This second price can be reduced
to ε: in the ordinary case M = A, while the persistence hypothesis gives
a cheap low price directly in the other case.

This yields a plan. Use essentially the smaller (in magnitude) of ε and F as low scale r,
and a multiplier P such that r·P ≈ F to make up the difference for high
orders. The tolerance δ = ε + 1/K absorbs x, small parameters, and the
relative cost of good vs. bad components. -/
theorem plan_levels (hp : Here S.wing b p) {k : ℕ} (hk : k ≤ n) {K H F : Hy ℝ}
    (kp : Ev (0 < K)) (kl : 1 ≲ K) (xk : p.x * K ≲ 1) (hl : 1 ≲ H)
    (src : A * σ p.t ≲ F)
    (all : ∀ i : Probe, i.cost ≤ k → Triple f d p i F (H*F) (K*H*F))
    (low : ∀ i : Probe, i.cost ≤ k → 2*i.cost ≤ k+1 →
      Triple f d p i (M/ε) (H*(M/ε)) (K*H*(M/ε))) :
    ∃ (r P : Hy ℝ) (high : 1 ≲ P), r * P ≐ F ∧
      Plan S f ⟨p, d, k, P, high⟩ r (H*r) (K*H*r) (ε+K⁻¹) := by
  obtain ⟨r, P, high, eq, le, either⟩ := split_levels F ε h.eps_pos
  let l : Lens := ⟨p, d, k, P, high⟩

  have read (i : Probe) (hi : i.cost ≤ k) :
      Triple f d p i (r * l.fee i.cost) (H*r * l.fee i.cost) (K*H*r * l.fee i.cost) := by
    by_cases lt : 2*i.cost ≤ k+1
    · simp only [l, Lens.fee, ite_eq_left lt, mul_one]
      rcases either with r₀|r₀
      · exact (all i hi).raise r₀
      · rcases h.low_at (i := i) hp (by omega) with m|cheap
        · exact (low i hi lt).raise (by ugrow [m, r₀, h.eps_pos, h.eps_big])
        · have le := h.eps_big.2.1.trans r₀
          exact cheap.mono le (by ugrow [le, hl]) (by ugrow [le, hl, kl])
    · simpa only [l, Lens.fee, ite_eq_right lt, mul_assoc] using (all i hi).raise eq.2

  -- Pass to tame bounds. Sources have the cheap price through full order.
  have tame_twin {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {g : Hy (Pair X)} {B : Hy ℝ} (cg : Smooth g p) (jet : Twin d n B g p) :
      Tame l B g :=
    .flat cg.clean fun _ hi =>
      cost_of_twin h.d_ne hp.right (h.depth_bound hp) cg jet (hi.trans hk)

  obtain ⟨ze, ru, rv⟩ := h.sources p hp
  have law := h.law_at hp
  have cu := h.smooth_u hp
  have cv := h.smooth_v hp
  have z := tame_twin (law.mono fun h t => (h t).cz) ze
  have ru := tame_twin (law.mono fun h t => (h t).cru) ru
  have rv := tame_twin (law.mono fun h t => (h t).crv) rv
  have u : Tame l r f.u := ⟨cu.clean, fun i hi => (read i hi).u⟩

  have source : A * σ p.t ≲ r := by ugrow [src, either, h.eps_big, h.σ_bound hp]
  have e : ε ≲ ε + K⁻¹ := by ugrow [kp, h.eps_pos]
  obtain ⟨x, hx, nx⟩ := isCompact_Icc.exists_near (h.depth hp)
  refine' ⟨r, P, high, eq, {
    ok := h.ok
    region := ⟨_, (h.box.left.mono Box.Ok.uniqueDiff).and hp.left, h.law⟩
    depth := h.depth hp
    regular := hp.right
    smooth_u := cu
    smooth_v := cv
    flat := ⟨x, hx, fun t => nx.prodMk (
      ((u.val t).near_zero (le.trans_strict h.eps_tiny)).prodMk
        ((z.val t).near_zero h.η_small))⟩
    rδ := le.trans e
    u := u
    good := ⟨cv.clean.map Gproj, fun i hi =>
      (read i hi).g.congr (cv.clean.eval_map i Gproj)⟩
    v := ⟨cv.clean, fun i hi => (read i hi).v⟩
    z := z.mono (h.eps_big.2.2.trans e)
    ru := ru.mono source
    rv := rv.mono source
    .. }⟩
  all_goals ugrow [kp, kl, xk, hl, h.eps_pos, h.eps_tiny]

end Input

/-! ## Boundary estimates

At the past base the core drops the bad component, and the probes are
tangential (the zoom there freezes depth). At the future base the depth
matrix is nondegenerate; we recover the missing probes by peeling off one
normal derivative at a time.
-/

theorem either_wing (w : Wing) : w = .past ∨ w = .future := by cases w <;> simp

namespace Input

variable (h : Input S b f d A η M n)
include h

local notation "a" => A * σ p.t

private theorem frozen (hp : Here S.wing b p) (hx : Ev (p.x = S.wing.base))
    (hi : i.cost ≤ n) (ht : i.depth = 0 ∨ Ev (p.x = 0)) :
    i.eval d f.u p ◁ a ∧ control S.wing (i.eval d f.v p) ◁ a :=
  let ⟨u, v⟩ := h.base p (hp.left.and (hp.right.and hx))
  ⟨cost_of_freeze h.d_ne hp.right (h.depth_bound hp) (h.smooth_u hp) u hi ht,
    (cost_of_freeze h.d_ne hp.right (h.depth_bound hp)
      ((h.smooth_v hp).map _) v hi ht).congr (((h.smooth_v hp).clean.eval_map i _).mono Eq.symm)⟩

/-- At x=1 peeling a probe with N gives a probe one order lower. The equations
estimate its N-derivative given its tangential derivatives (those replace the
peeled N by a tangential letter; this explains the lexicographic induction).
Here take F = A σ as a plan price with H = K = 1. -/
private theorem future_base (w : S.wing = .future) (hp : Here S.wing b p)
    (hx : Ev (p.x = 1)) (hi : i.cost ≤ n) :
    Triple f d p i a a a := by
  have cu := h.smooth_u hp
  have cv := h.smooth_v hp
  have wf := (wellFounded_lt.prod_lex wellFounded_lt).onFun
    (f := fun i : Probe => (i.cost, i.depth))
  induction i using wf.induction with
  | h i ih =>
    rcases (Nat.zero_le i.depth).eq_or_lt with ht|ht
    · have hx' : Ev (p.x = S.wing.base) := by rw [w]; exact hx
      obtain ⟨hu, hv⟩ := h.frozen hp hx' hi (.inl ht.symm)
      rw [w] at hv
      exact Triple.same hu hv
    obtain ⟨j, jc, jd, peel⟩ := i.peel ht
    have hk := jc.le.trans hi
    have read l (hl : l.cost ≤ j.cost) : Triple f d p l a (1*a) (1*1*a) := by
      simp only [one_mul]
      exact ih l (Prod.Lex.left _ _ (hl.trans_lt jc)) (hl.trans hk)
    obtain ⟨_, _, _, eq, plan⟩ := h.plan_levels hp hk (.of_forall one_pos) .rfl
      (by ugrow [hx]) .rfl .rfl read
      (fun l hl _ => (read l hl).raise (by ugrow [h.eps_pos, h.eps_tiny, h.A_bound, h.σ_bound hp]))
    have next := plan.next_normal (i := j) hx le_rfl
    simp only [one_mul] at next
    have htang (e : Letter) (he : e ≠ .n) : (j.outer e).eval d f.v p ◁ a := by
      have hc : (j.outer e).cost ≤ i.cost := by rw [Probe.cost_outer]; exact jc
      refine (ih _ (Prod.lex_iff.mpr ?_) (hc.trans hi)).v
      exact hc.lt_or_eq.imp_right fun h => ⟨h, (j.depth_outer e he).trans_lt jd⟩
    obtain ⟨hu, hv⟩ := next (fun e he => (htang e he).mono eq.2)
    exact Triple.same ((hu.mono eq.1).congr (Ev.mono cu peel))
      ((hv.mono eq.1).congr (Ev.mono cv peel))

/-! ## Boundary data for the energy estimate -/

variable (s : Square U)

theorem core_base (hp : Here S.wing b p) (hx : Ev (p.x = S.wing.base)) :
    (f.ledger S s d n).core p ≲ A^2 * tail p := by
  simp only [tail, ← mul_pow]
  refine Bound.sum fun i hi => ?_
  replace hi := mem_probes.mp hi
  rcases either_wing S.wing with w|w
  · have hx₀ : Ev (p.x = 0) := by rw [w] at hx; exact hx
    obtain ⟨u, g⟩ := h.frozen hp hx hi (.inr hx₀)
    rw [w] at g
    refine (Bound.of_ev_eq ?_).trans ((s.cost_sq u).add (vsquare.cost_sq g))
    filter_upwards [hx₀] with _ hx
    dsimp only [Mode.entry, refSq]
    rw [hx, zero_mul, add_zero,
      show weight S.wing 0 = 1 by rw [w, weight_past], one_mul]
    rfl
  · have hx : Ev (p.x = 1) := by rw [w] at hx; exact hx
    obtain ⟨u, g, v⟩ := h.future_base w hp hx hi
    refine (Bound.of_ev_eq ?_).trans ((s.cost_sq u).add ((vsquare.cost_sq g).add (vsquare.cost_sq v)))
    filter_upwards [hx] with _ hx
    dsimp only [Mode.entry, refSq]
    rw [hx, weight, Real.one_rpow, one_mul, one_mul]
    rfl

theorem left_v (w : S.wing = .past) (hp : Here S.wing b p)
    (ht : Ev (p.t = b.lo)) (hi : i.cost ≤ n) :
    i.eval d f.v p ◁ M :=
  cost_of_zoom h.d_ne hp.right (h.smooth_v hp)
    (h.left w p (hp.left.and (hp.right.and ht))) hi

theorem left_reserve (w : S.wing = .past) (hp : Here S.wing b p)
    (ht : Ev (p.t = b.lo)) :
    (f.ledger S s d n).reserve p ≲ M^2 := by
  refine Bound.sum fun i hi => ?_
  have e x : weight S.wing x = 1 := by rw [w, weight_past]
  simp only [Mode.entry, e, one_mul]
  exact vsquare.cost_sq (h.left_v w hp ht (mem_probes.mp hi))

end Input

/-! ## Energy bound

Verify the ledger conditions, using the per-slice Sobolev estimate
whenever low orders need bounding in terms of masses.
Pay for the bulk error using our pointwise commutator estimates.

We get as output the pointwise estimates. For v in the past case
there is still a loss of a half power of x, to be removed later.
-/

section
open scoped SmoothBranching.RealArith

theorem Mode.funding {w : Wing} (g : Mode U w) (s : Square U) (p : Pt) (hx : 0 ≤ p.x) :
    ‖g.u p‖^2 ≤ (g.entry s).core p ∧
      weight w p.x * ‖Gproj (g.v p)‖^2 ≤ (g.entry s).core p ∧
      weight w p.x * ‖g.v p‖^2 ≤ (g.entry s).reserve p := by
  have hw : 0 ≤ weight w p.x := weight_nonneg hx
  have v := mul_nonneg hx (vsq_nonneg (g.v p))
  have g_le : ‖Gproj (g.v p)‖^2 ≤ vsq (Gproj (g.v p)) := vsquare.bound _
  dsimp only [entry, refSq]
  refine ⟨(s.bound _).trans ?_, ?_, mul_le_mul_of_nonneg_left (vsquare.bound _) hw⟩
  · exact le_add_of_nonneg_right (mul_nonneg hw (add_nonneg (vsq_nonneg _) v))
  · rarith [hw * g_le, hw * v, s.nonneg (g.u p)]

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem Data.funding (f : Data U Z) (S : System U Z) (s : Square U) (d : ℝ)
    (p : Pt) (hx : 0 ≤ p.x) (hi : i.cost ≤ n) :
    ‖i.eval d f.u p‖^2 ≤ (f.ledger S s d n).core p ∧
      weight S.wing p.x * ‖Gproj (i.eval d f.v p)‖^2 ≤ (f.ledger S s d n).core p ∧
      weight S.wing p.x * ‖i.eval d f.v p‖^2 ≤ (f.ledger S s d n).reserve p := by
  let g j := (f.mode S d j).entry s
  have h j := (f.mode S d j).funding s p hx
  have a := Finset.single_le_sum (f := fun j => (g j).core p)
    (fun j _ => le_trans (sq_nonneg _) (h j).1) (mem_probes.mpr hi)
  have b := Finset.single_le_sum (f := fun j => (g j).reserve p)
    (fun j _ => le_trans (mul_nonneg (weight_nonneg hx) (sq_nonneg _)) (h j).2.2)
    (mem_probes.mpr hi)
  exact ⟨(h i).1.trans a, (h i).2.1.trans a, (h i).2.2.trans b⟩

variable (s : Square U)
local notation "l" => f.ledger S s d n
local notation "H" => height S.wing p.x

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- Directly from the budget and its squares decomposition. -/
private theorem tap (lay : Ledger.Slice (l) b M p.x) (hi : i.cost ≤ n) :
    let B : Hy ℝ := (l).budget b M p.x p
    let F : Hy ℝ := √B
    let K : Hy ℝ := (l).badCost b M p.x
    Ev (0 ≤ B) ∧ M * σ p.t ≲ F ∧ Triple f d p i F (H*F) (K*H*F) := by
  have paid := lay.x_nonneg.mono fun hx => f.funding S s d p hx hi
  have hw := lay.x_nonneg.mono (weight_nonneg (w := S.wing))
  simp only [Ledger.budget, tail]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> try unfold Costs
  all_goals ugrow [paid, hw, lay.weight_eq, lay.k_pos]

namespace Input

variable [FiniteDimensional ℝ U] (h : Input S b f d A η M n)
include h

/-- The same readout as `tap`, three orders lower, at the square root of
the slice energy. -/
private theorem tap_low (hp : Here S.wing b p) (lay : Ledger.Slice (l) b M p.x)
    (hi : i.cost + 3 ≤ n) :
    let E : Hy ℝ := (l).energy b M p.x
    let K : Hy ℝ := (l).badCost b M p.x
    Triple f d p i (√E) (H*√E) (K*H*√E) := by
  intro E
  have := FiniteDimensional.complete ℝ U
  obtain ⟨cost, sums, bnd⟩ := lay.budget
  have le : cost ≲ √(E)^2 := by ugrow [bnd, lay.pos]
  have read (z : Hy Tang) {j : Probe} (hj : j.cost ≤ n) :=
    tap (p := atLayer p.x z) s lay hj
  have pos (z : Hy Tang) (_ : Ev (z ∈ slab S.wing b p.x)) := (read z (j := i) (by omega)).1
  constructor
  · have u := sobolev (A := 1) (.id ℝ U) h.round_u h.box.left hp.left hi sums le pos
      (fun z _ _ hj => by simp only [one_mul]; exact (read z hj).2.2.u)
    simp only [one_mul] at u
    exact u
  · exact sobolev Gproj h.round_v h.box.left hp.left hi sums le pos
      (fun z _ _ hj => (read z hj).2.2.g)
  · exact sobolev (.id ℝ V) h.round_v h.box.left hp.left hi sums le pos
      (fun z _ _ hj => (read z hj).2.2.v)

/-- Verification of the bootstrap hypotheses. On the bootstrap set,
at positive depth, the pointwise plan pays for all losses with
`(H + (ε + K⁻¹)*K²) * budget`.
Indeed it uses r·peak comparable to the square root of the budget. -/
private theorem ready (hn : 8 ≤ n) : Ledger.Ready S.wing b (l) M (small A η) where
  box := h.box
  range := h.eps_pos.and h.M_pos
  tiny := h.eps_tiny
  regular {p} hp := by
    filter_upwards [h.smooth_u hp, h.smooth_v hp, h.depth hp] with _ hu hv hx
    exact Ledger.regular_sum (fun i _ => (f.mode S d i).reg _ _ hx.1
      ((i.eval_smooth hu).of_le (by simp)) ((i.eval_smooth hv).of_le (by simp)))
  base hp hx := (h.core_base s hp hx).trans (.mul (h.A_bound.pow 2) .rfl)
  left := h.left_reserve s
  live hp lay safe := by
    obtain ⟨nn, src, _⟩ := tap (i := .pt true) s lay (by simp)
    obtain ⟨r, P, high, eq, plan⟩ := h.plan_levels hp le_rfl lay.k_pos lay.k_large lay.xk lay.weight_eq.2.1
      ((h.A_bound.mul .rfl).trans src)
      (fun _ hi => (tap s lay hi).2.2)
      (fun _ _ lt => (h.tap_low s hp lay (by omega)).raise (by ugrow [lay.pos, safe]))
    refine ⟨plan.ledger_OK s, fun hx => ?_⟩
    refine plan.loss s (hx.mono ne_of_gt) (show 1 ≤ n by omega) ?_ ?_ <;>
      dsimp only [Ledger.price] <;>
      ugrow [eq, nn, h.eps_pos, lay.k_pos, lay.weight_eq]

/-- Reading off pointwise bounds, after the bootstrap. -/
private theorem paid (hn : 8 ≤ n) (hp : Here S.wing b p) (hi : i.cost + 3 ≤ n) :
    ∃ k : Hy ℝ, p.x * k^2 ≲ 1 ∧ p.x * k ≲ 1 ∧ Triple f d p i M (H*M) (k*H*M) := by
  obtain ⟨s⟩ : Nonempty (Square U) := Square.nonempty
  have hx := hp.mono fun hp => hp.1.1
  have lay := (h.ready s hn).layer hx
  exact ⟨_, lay.k_le, lay.xk, (h.tap_low s hp lay hi).raise
    (by ugrow [(h.ready s hn).bound hx, lay.pos])⟩

theorem fee_u (hn : 8 ≤ n) (hp : Here S.wing b p) (hi : i.cost + 3 ≤ n) :
    i.eval d f.u p ◁ M :=
  let ⟨_, _, _, r⟩ := h.paid hn hp hi
  r.u

theorem fee_future (w : S.wing = .future) (hn : 8 ≤ n)
    (hp : Here S.wing b p) (hx : Ev (0 < p.x)) (hi : i.cost + 3 ≤ n) :
    i.eval d f.v p ◁ M * p.x ^ S.wing.maxVPower := by
  obtain ⟨k, k_le, _, read⟩ := h.paid hn hp hi
  apply read.v.mono
  simp only [w, Wing.maxVPower, height, Wing.a]
  ugrow [k_le, hx]

theorem fee_past (w : S.wing = .past) (hn : 8 ≤ n)
    (hp : Here S.wing b p) (hi : i.cost + 3 ≤ n) :
    Gproj (i.eval d f.v p) ◁ M ∧ p.x * ‖i.eval d f.v p‖ ≲ M := by
  obtain ⟨k, _, xk, read⟩ := h.paid hn hp hi
  simp only [w, height, Wing.a, neg_zero, zero_div, Real.rpow_zero, mul_one, one_mul] at read
  exact ⟨read.g, (Bound.mul .rfl read.v.bound).trans (by ugrow [xk])⟩

end Input

end

/-! ## Maximum

We remove the loss in x in the bad component on the past wing.
Here we apply the transport argument: at a maximum over all probes up to
some order, we reuse the commutator estimates, now budgeting bad components
at that maximum cost. It is important that these estimates do not call
for bad components one order higher. The result is an inequality that
controls the maximum.
-/

/-- Size of the bad component. -/
def score (f : Pair V) (d : ℝ) (i : Probe) (p : Pt) := ‖Bproj (i.eval d f p)‖

def TopScore (w : Wing) (b : Box) (f : Pair V) (d : ℝ) (k : ℕ) (i : Probe) (p : Pt) :=
  ∀ q, b.Within w q → ∀ j : Probe, j.cost ≤ k → score f d j q ≤ score f d i p

theorem Round.best {b : Box} {f : Pair V} (h : Round .past b f) (hb : b.Ok .past)
    (d : ℝ) (k : ℕ) {z : Pt} (hz : b.Within .past z) :
    ∃ i : Probe, i.cost ≤ k ∧
      ∃ p, (b.Within .past p ∧ p.Regular) ∧ TopScore .past b f d k i p := by
  let K := (Icc b.lo (b.right .past 0) ×ˢ b.depths .past) ×ˢ shell
  have compact : IsCompact K := (isCompact_Icc.prod isCompact_uIcc).prod compact_shell
  have mem {p : Pt} (hp : p ∈ K) : b.Within .past p ∧ p.Regular :=
    slab_mem (x := p.x) (z := (p.t, p.q)) hp.1.2 ⟨hp.1.1, hp.2⟩
  have scale {q} (hq : b.Within .past q) : ∃ r : ℝ, 0 < r ∧ radial r q ∈ K :=
    let ⟨r, hr, unit⟩ := radial_unit hq.2.2
    ⟨r, hr, ⟨hq.2.1, hq.1⟩, unit_shell unit⟩
  obtain ⟨_, _, hs⟩ := scale hz
  have c (i) : ContinuousOn (score f d i) K :=
    fun _ hp => (Bproj.continuous.continuousAt.comp
      (i.eval_smooth (h.cd (mem hp).1)).continuousAt).norm.continuousWithinAt
  choose p hp bound using fun i => compact.exists_isMaxOn ⟨_, hs⟩ (c i)
  obtain ⟨i, hi, hmax⟩ := (probes k).exists_max_image (fun i => score f d i (p i))
    ⟨.pt false, by simp⟩
  refine ⟨i, mem_probes.mp hi, _, mem (hp i), fun q hq j hj => ?_⟩
  obtain ⟨r, hr, hq'⟩ := scale hq
  have e : score f d j (radial r q) = score f d j q := by rw [score, score, h.eval hb hq hr]
  exact e.ge.trans ((bound j hq').trans (hmax j (mem_probes.mpr hj)))

private theorem exists_probe {k : ℕ} {P : Hy (Probe → Prop)}
    (h : Ev (∃ i : Probe, i.cost ≤ k ∧ P i)) :
    ∃ i : Probe, i.cost ≤ k ∧ Ev (P i) := by
  by_contra! hn
  have H : Ev (∀ i : Probe, i.cost ≤ k → ¬ P i) :=
    (eventually_all_finite (finite_probes k)).mpr fun i hi => ev_not.mpr (hn i hi)
  exact ev_not.mp (H.mono fun H ⟨i, hi, h⟩ => H i hi h) h

namespace Input

variable [FiniteDimensional ℝ U] (h : Input S b f d A η M n)
    (w : S.wing = .past) (hn : 8 ≤ n)
include h w hn

theorem reading_past (hp : Here S.wing b p) (hi : i.cost + 3 ≤ n)
    {B : Hy ℝ} (hb : score f.v d i p ≲ B) (hm : M ≲ B) :
    Triple f d p i M M B :=
  ⟨h.fee_u hn hp hi, (h.fee_past w hn hp hi).1,
    (((h.fee_past w hn hp hi).1.mono hm).add hb).congr (.of_forall (proj_add _).symm)⟩

theorem score_bound (hp : Here S.wing b p) {k : ℕ} (hk : k + 4 ≤ n) (hi : i.cost ≤ k)
    (best : Ev (TopScore S.wing b f.v d k i p)) :
    score f.v d i p ≲ M := by
  let s : Hy ℝ := score f.v d i p
  change s ≲ M
  have ht := ev_or.mp (hp.mono fun hp => hp.1.2.1.1.eq_or_lt)
  rcases ht with left | away
  · exact ((h.left_v w hp (left.mono Eq.symm) (by omega)).map Bproj).bound
  -- Suppose the score is too large. Choose K so s ≈ K M, hence x K ≲ 1.
  by_contra large
  have pos : Ev (0 < s) :=
    have hs : Ev (0 ≤ s) := .of_forall (norm_nonneg _)
    by ugrow [large, hs]
  have xs : p.x * s ≲ M :=
    have le : s ≲ ‖i.eval d f.v p‖ := (Costs.map (Bound.refl ‖i.eval d f.v p‖) Bproj).bound
    (Bound.mul .rfl le).trans (h.fee_past w hn hp (by omega)).2
  obtain ⟨K, kp, kl, e, xk⟩ : ∃ K : Hy ℝ, Ev (0 < K) ∧ 1 ≲ K ∧ s ≐ K*M ∧ p.x*K ≲ 1 :=
    ⟨s/M, by ugrow [pos, h.M_pos, large, xs]⟩
  have read j (hj : j.cost ≤ k) : Triple f d p j M (1*M) (K*1*M) := by
    simp only [mul_one, one_mul]
    refine h.reading_past w hn hp (by omega) (Bound.trans ?_ e.1) (by ugrow [kl])
    exact .of_le (.of_forall (norm_nonneg _)) ((hp.and best).mono fun h => h.2 p h.1.1 j hj)
  -- Plan with F = M and H = 1. The bad scale (with multiplier)
  -- is now comparable to the score itself.
  obtain ⟨r, P, high, eq, plan⟩ := h.plan_levels hp (by omega) kp kl xk .rfl
    (by ugrow [h.A_bound, h.σ_bound hp]) read
    (fun j hj _ => (read j hj).raise (by ugrow [h.eps_pos, h.eps_tiny]))
  have bnd := plan.max_bound w h.box.left hp.left away hi
    (best.mono fun best q hq => best q hq i hi)
    (fun a => (h.fee_past w hn hp (by rw [Probe.cost_outer]; omega)).1.mono
      (by dsimp only; ugrow [eq, plan.good_pay]))
  change s ≲ (small A η + K⁻¹) * (K*1*r) * P at bnd
  -- So s ≲ ε s + M.
  exact large (by ugrow [bnd, eq, e, h.eps_tiny])

theorem fee_past_all (hp : Here S.wing b p) (hi : i.cost + 4 ≤ n) :
    i.eval d f.v p ◁ M := by
  have e : Ev (∃ j : Probe, j.cost ≤ i.cost ∧
      ∃ q, (b.Within S.wing q ∧ q.Regular) ∧ TopScore S.wing b f.v d i.cost j q) := by
    have v := h.round_v
    have box := h.box.left
    rw [w] at v box hp ⊢
    filter_upwards [v, box, hp] with _ v box hp
    exact v.best box d i.cost hp.1
  obtain ⟨j, hj, e⟩ := exists_probe e
  obtain ⟨q, eq⟩ := ev_exists.mp e
  have le : score f.v d i p ≲ score f.v d j q :=
    .of_le (.of_forall (norm_nonneg _))
      ((hp.and eq.right).mono fun r => r.2 p r.1.1 i le_rfl)
  exact (h.reading_past w hn hp (by omega)
    (le.trans (h.score_bound w hn eq.left hi hj eq.right)) .rfl).v

end Input

end

/-! ## Conclusion -/

public theorem proof : Theory where
  estimate {U Z} _ _ _ _ _ {S b f d A η M n m} h hn hm p hp := by
    have here := hp.left.and hp.right.left
    refine ⟨zoom_of_cost h.d_ne here.right (h.smooth_u here)
      (fun _ hi => h.fee_u hn here (by omega)),
      zoom_of_cost h.d_ne here.right (h.smooth_v here) ?_⟩
    intro i hi
    rcases either_wing S.wing with w|w
    · simp only [w, Wing.maxVPower, Real.rpow_zero, mul_one]
      exact h.fee_past_all w hn here (by omega)
    · exact h.fee_future w hn here hp.right.right (by omega)

end Pulse.Spatial.Entropy
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Spatial.Entropy.proof
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
