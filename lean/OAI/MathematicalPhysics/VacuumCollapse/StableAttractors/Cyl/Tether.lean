module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthDecay
public import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIterFix

/-!
# Long contracting spans and periodic tracking

For pole dynamics and slow lines (`PoleTransfer`) and finding an actual
orbit in the singularity construction (`Course`).

* General principles: `span` and `periodic_point`.
* For a hyper-system, `Guide` says a path n passes local tracking tests on
  each window (fixed duration, arbitrary hyper-time center). It must be an
  approximate trajectory with o(r) error, and the dynamics starting o(r)
  away must be defined, with bounded derivative. On sufficiently long
  spans in that window the derivative must even be small.
* `Guide.track`: in a periodic problem obtain a true periodic trajectory
  staying within o(r). Also `Guide.stable`: a global derivative decay
  estimate from points within δr of n (or of this trajectory), with
  standard constants.

Here's the tethering argument. Look at tube estimates of width r/K, for
a large parameter K. Want `Tube`: exponential derivative bound (prefactor K,
rate −1/K), and all sufficiently long spans carrying tube into tube.
Show this for K infinite **provided** the n→n miss is always at most
half-width for durations up to K. Indeed:

* For finite spans the bound is then automatic (RHS infinite). Sufficiently
  long spans in a window even carry tube into tube (use miss condition and
  mean value with derivative bound 1/2) and need no prefactor — `Trap`.
* Trapping is transitive, so `span` extends it to all sufficiently long spans.

By underspill, we get the tube estimate for arbitrarily large standard K
(since then miss condition automatic). Hence also for some infinite K.
Such a narrow tube gives tracking by contraction (`periodic_point`).
The wider tubes already give stability.

Throughout, spans are measured along d (inner = backwards).

Compare `Decay`, where instead of a transitive property holding eventually
we iterate steps (under partial dynamics, sufficiently deep within a
segment).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Tether

set_option autoImplicit false

open Set Real Filter Metric Topology

/-! ### Spans -/

def WindowGood (d : Side) (R : ℋ (ℝ → ℝ → Prop)) :=
  ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, (∃ x, Cv (t-c) x) ∧
    ∃ D : ℝ, ∀ {a b : ℋ ℝ} {x y}, Cv (a-c) x → Cv (b-c) y →
      D ≤ d.sign*(y-x) → Ev (R a b)

/-- Span principle: a transitive relation on time intervals holds for all
sufficiently long spans, provided in each window (times at finite distance from
a given hyper-time) it holds for all sufficiently long spans. No uniformity
required of the local thresholds.

Indeed fix an end-time b; R holds from starts with duration finite but ≥L, for
some standard L. Claim it for **all** starts of duration ≥L, by (internal)
induction with decrement one. For infinite duration, advance by a sufficiently
long finite step (using the start window); the remainder follows by induction.
Now uniformize in b by underspill. -/
theorem span (d : Side) (R : ℋ (ℝ → ℝ → Prop))
    (tr : Ev (∀ a b c, R a b → R b c → R a c))
    (good : WindowGood d R) :
    ∃ D ≥ 0, Ev (∀ a b, D ≤ d.sign*(b-a) → R a b) := by
  -- It suffices for D infinite.
  refine underspill 0 ?_
  intro D huge
  refine Ev.forall_iff.mpr fun start => Ev.forall_iff.mpr fun b => ?_
  obtain ⟨c, ⟨y, cy⟩, L, final⟩ := good b
  let f : ℋ (ℝ → ℝ) := fun a => d.sign*(b-a)
  -- Advance start by ≥1 while remaining outside length L.
  suffices Ev (∀ a, L ≤ f a → (∀ u, L ≤ f u → f u ≤ f a-1 → R u b) → R a b) by
    evt [this, top_ge huge L] with step le
    exact fun h => step_induction zero_lt_one _ step _ (le.trans h)
  refine Ev.forall_iff.mpr fun a => Ev.imp_iff.mpr fun ge => Ev.imp_iff.mpr fun late => ?_
  by_cases short : ∃ z, Cv (d.sign*(b-a)) z
  · obtain ⟨z, hz⟩ := short
    have cx : Cv (a-c) (y-d.sign*z) := by
      have h : Cv ((b-c)-d.sign*(d.sign*(b-a))) _ := cy.sub (hz.const_mul _)
      simpa only [Side.sign_cancel, sub_sub_sub_cancel_left] using h
    apply final cx cy
    rw [sub_sub_cancel, d.sign_cancel]
    exact ge_of_tendsto hz ge
  obtain ⟨c', ⟨x, cx⟩, K, step⟩ := good a
  let k := max K 1
  let u : ℋ ℝ := a + d.sign*k
  have cu : Cv (u-c') (x+d.sign*k) := by
    simp only [u, add_sub_right_comm _ (d.sign*k)]
    exact cx.add_const _
  have advance := step cx cu (by rw [add_sub_cancel_left, d.sign_cancel]; exact le_max_left ..)
  have long := top_of_not_cv ge short
  evt [tr, advance, late, top_ge long (L+k)] with tr advance late h
  have e : f u = f a - k := by
    unfold f u
    rw [← sub_sub, mul_sub, d.sign_cancel]
  exact tr a u b advance (late u (by rwa [e, le_sub_iff_add_le])
    (by rw [e]; exact sub_le_sub_left (le_max_right ..) _))

theorem earlier (d : Side) (D a b : ℝ) :
    ∃ t, D ≤ d.sign*(a-t) ∧ D ≤ d.sign*(b-t) := by
  refine ⟨d.sign * min (d.sign*a-D) (d.sign*b-D), ?_⟩
  simp only [mul_sub, d.sign_cancel, le_sub_comm (a := D)]
  exact ⟨min_le_left .., min_le_right ..⟩

theorem long_echo (d : Side) (D : ℝ) {L : ℝ} (pos : 0 < L) :
    ∃ k : ℤ, D ≤ d.sign*(k*L) := by
  obtain ⟨n, hn⟩ := exists_int_gt (D/L)
  rw [div_lt_iff₀ pos] at hn
  cases d
  · exact ⟨-n, by simpa only [Side.sign, Int.cast_neg, neg_mul, one_mul, neg_neg] using hn.le⟩
  · exact ⟨n, by rw [Side.sign, one_mul]; exact hn.le⟩

/-! ### Periodic trajectories from long contracting spans -/

section

variable {E : Type} [MetricSpace E]

/-- Periodic trajectory for long spans, from a family of complete sets
carried contractively along them. Take the unique fixed point for a long-period
return at each time. These necessarily map to each other. -/
theorem periodic_point (d : Side) (D : ℝ) (S : ℝ → Set E) (f : ℝ → ℝ → E → E)
    {L : ℝ} (pos : 0 < L)
    (p : Function.Periodic S L) (pf : ∀ a b, f (a+L) (b+L) = f a b)
    (ne : ∀ a, (S a).Nonempty) (cp : ∀ a, IsComplete (S a))
    (map : ∀ a b, D ≤ d.sign*(b-a) → MapsTo (f a b) (S a) (S b))
    (lip : ∀ a b, D ≤ d.sign*(b-a) → ∀ x ∈ S a, ∀ y ∈ S a,
      dist (f a b x) (f a b y) ≤ 0.5 * dist x y)
    (trans : ∀ a b c, D ≤ d.sign*(b-a) → D ≤ d.sign*(c-b) →
      ∀ x ∈ S a, f b c (f a b x) = f a c x) :
    ∃ x, Function.Periodic x L ∧ (∀ a, x a ∈ S a) ∧
      ∀ a b, D ≤ d.sign*(b-a) → f a b (x a) = x b := by
  obtain ⟨k, hk⟩ := long_echo d D pos
  let P := k*L
  have long (a) : D ≤ d.sign*(a+P-a) := by rwa [add_sub_cancel_left]
  have fixed_a (a) : ∃! x, x ∈ S a ∧ f a (a+P) x = x := by
    have e : S (a+P) = S a := by simpa only [zsmul_eq_mul] using p.zsmul k a
    have m := map _ _ (long a)
    rw [e] at m
    obtain ⟨_, z⟩ := ne a
    have h := lip _ _ (long a)
    rw [show (0.5 : ℝ) = 1/2 by norm_num] at h
    have y := iterFix_spec h m (cp a) z
    exact ⟨_, ⟨y.mem, y.eq⟩, fun _ u => (y.unique u.1 u.2).symm⟩
  choose x hx using fun a => (fixed_a a).exists
  refine ⟨x, ?_, fun a => (hx a).1, ?_⟩
  · intro a
    have h := hx (a+L)
    rw [p a, add_right_comm, pf] at h
    exact (fixed_a a).unique h (hx a)
  · intro a b ab
    refine (fixed_a b).unique ⟨map a b ab (hx a).1, ?_⟩ (hx b)
    have e : f (a+P) (b+P) = f a b := by
      simpa only [Int.cast_neg, neg_mul, sub_neg_eq_add] using periodic_sub_z pf a b (-k)
    have ab' : D ≤ d.sign*(b+P-(a+P)) := by rwa [add_sub_add_right_eq_sub]
    rw [trans _ _ _ ab (long b) _ (hx a).1, ← trans _ _ _ (long a) ab' _ (hx a).1,
      e, (hx a).2]

end

/-! ### Tracking data -/

/-- Error small on the working scale r. -/
def Tighter {E : Type} [MetricSpace E] (r : ℋ ℝ) (x y : ℋ E) :=
  ∀ ε : ℝ, 0 < ε → Ev (dist x y ≤ ε*r)

theorem tighter_one {E : Type} [MetricSpace E] {x y : ℋ E} :
    Tighter 1 x y ↔ Cv (dist x y) 0 := by
  simp only [Tighter, mul_one]
  constructor
  · intro h
    refine tendsto_order.mpr ⟨fun _ l => Eventually.of_forall (fun _ => l.trans_le dist_nonneg), ?_⟩
    intro ε pos
    exact (h _ (half_pos pos)).mono (fun l => l.trans_lt (half_lt_self pos))
  · exact fun h ε pos => (cv_lt h pos).mono le_of_lt

/-- Partial flow data. Off domain the values are junk. -/
structure Process (E : Type) where
  ok : ℝ → ℝ → E → Prop
  go : ℝ → ℝ → E → E

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local composition rules in the form we'll need them. No identity-on-the-diagonal
requirement: can use with angle normalization, ray projectivization, etc. -/
structure Regular (P : Process E) : Prop where
  join {a b c x} : P.ok a b x → (P.ok b c (P.go a b x) ↔ P.ok a c x)
  trans {a b c x} : P.ok a b x → P.ok b c (P.go a b x) →
    P.go b c (P.go a b x) = P.go a c x
  diff {a b x} : P.ok a b x → DifferentiableAt ℝ (P.go a b) x
  chain {a b c x} : P.ok a b x → P.ok b c (P.go a b x) →
    (fderiv ℝ (P.go b c) (P.go a b x)).comp (fderiv ℝ (P.go a b) x) =
      fderiv ℝ (P.go a c) x

def Trajectory (P : Process E) (z : ℝ → E) :=
  ∀ a b, P.ok a b (z a) ∧ P.go a b (z a) = z b

/-- On this span the reference path n is an o(r)-approximate trajectory;
from starts o(r) away, we have flow and bounded derivative, which is
even small (<1/2 in the limit) when `long`. -/
def Passes (P : ℋ (Process E)) (n : ℋ (ℝ → E)) (r a b : ℋ ℝ) (long : Prop) :=
  Tighter r (P.go a b (n a)) (n b) ∧
  ∀ {x : ℋ E}, Tighter r x (n a) →
    Ev (P.ok a b x) ∧ ∃ v, Cv ‖fderiv ℝ (P.go a b) x‖ v ∧ (long → v < 0.5)

/-- Path that can guide a true trajectory at resolution r. -/
structure Guide (d : Side) (P : ℋ (Process E)) (n : ℋ (ℝ → E)) (r : ℋ ℝ) : Prop where
  pos : Ev (0 < r)
  reg : Ev (Regular P)
  window (t : ℋ ℝ) : ∃ c : ℋ ℝ, (∃ x, Cv (t-c) x) ∧ ∃ D : ℝ,
    ∀ {a b : ℋ ℝ} {x y}, Cv (a-c) x → Cv (b-c) y → Ev (0 ≤ d.sign*(b-a)) →
      Passes P n r a b (D ≤ d.sign*(y-x))

/-! ### Tubes -/

/-- Control on a ball of radius ρ. -/
def Bound (P : Process E) (n : ℝ → E) (ρ a b k : ℝ) :=
  ∀ x ∈ closedBall (n a) ρ, P.ok a b x ∧ ‖fderiv ℝ (P.go a b) x‖ ≤ k

/-- Control of the basin of width ρ around n. -/
def Basin (d : Side) (P : Process E) (n : ℝ → E) (ρ v C : ℝ) :=
  ∀ a b, 0 ≤ d.sign*(b-a) → Bound P n ρ a b (C * exp (v * (d.sign*(b-a))))

/-- Span respecting tube of width ρ; exponential derivative bound without
prefactor (so transitive). -/
private structure Trap (d : Side) (P : Process E) (n : ℝ → E) (ρ v a b : ℝ) : Prop where
  cost : Bound P n ρ a b (exp (v * (d.sign*(b-a))))
  map : MapsTo (P.go a b) (closedBall (n a) ρ) (closedBall (n b) ρ)

/-- Single large parameter K: tube width r/K, rate −1/K, prefactor K.
All sufficiently long spans even trap. -/
private structure Tube (d : Side) (P : Process E) (n : ℝ → E) (r K : ℝ) : Prop where
  trap : ∃ D, ∀ a b, D ≤ d.sign*(b-a) → Trap d P n (K⁻¹*r) (-K⁻¹) a b
  basin : Basin d P n (K⁻¹*r) (-K⁻¹) K

section Standard
variable {d : Side} {P : Process E} {n : ℝ → E} {ρ v a b c k : ℝ} {x y : E}
  (reg : Regular P)

private theorem Bound.mono (h : Bound P n ρ a b k) {k'} (le : k ≤ k') :
    Bound P n ρ a b k' :=
  fun x hx => ⟨(h x hx).1, (h x hx).2.trans le⟩

include reg

theorem Bound.lip (h : Bound P n ρ a b k) (mx : x ∈ closedBall (n a) ρ)
    (my : y ∈ closedBall (n a) ρ) :
    dist (P.go a b x) (P.go a b y) ≤ k * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun x m => reg.diff (h x m).1) (fun x m => (h x m).2) my mx

private theorem Bound.map (h : Bound P n ρ a b 0.5) (pos : 0 ≤ ρ)
    (miss : dist (P.go a b (n a)) (n b) ≤ 0.5 * ρ) :
    MapsTo (P.go a b) (closedBall (n a) ρ) (closedBall (n b) ρ) := by
  intro x m
  refine mem_closedBall.mpr ((dist_triangle _ (P.go a b (n a)) _).trans ?_)
  have hb := h.lip reg m (mem_closedBall_self pos)
  exact (add_le_add (hb.trans (mul_le_mul_of_nonneg_left m (by norm_num))) miss).trans
    (by rw [← add_mul, show (0.5 : ℝ)+0.5 = 1 by norm_num, one_mul])

private theorem Trap.trans (h : Trap d P n ρ v a b) (g : Trap d P n ρ v b c) :
    Trap d P n ρ v a c := by
  constructor
  · intro x m
    obtain ⟨ok₁, b₁⟩ := h.cost x m
    obtain ⟨ok₂, b₂⟩ := g.cost _ (h.map m)
    refine ⟨(reg.join ok₁).mp ok₂, ?_⟩
    rw [← reg.chain ok₁ ok₂]
    apply (ContinuousLinearMap.opNorm_comp_le ..).trans
    refine (mul_le_mul b₂ b₁ (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, ← mul_add, ← mul_add, sub_add_sub_cancel]
  · intro x m
    rw [← reg.trans (h.cost x m).1 (g.cost _ (h.map m)).1]
    exact g.map (h.map m)

private theorem periodic_of_trap [CompleteSpace E] (pos : 0 ≤ ρ) (neg : v < 0)
    (tr : ∃ D, ∀ a b, D ≤ d.sign*(b-a) → Trap d P n ρ v a b)
    {L} (lp : 0 < L) (per : Function.Periodic n L)
    (pg : ∀ a b, P.go (a+L) (b+L) = P.go a b) :
    ∃ x, Trajectory P x ∧ Function.Periodic x L ∧ ∀ a, x a ∈ closedBall (n a) ρ := by
  obtain ⟨D, tr⟩ := tr
  obtain ⟨T, late⟩ := eventually_atTop.mp ((eventually_ge_atTop D).and
    ((decay_exp neg).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.5))))
  have trap a b (l : T ≤ d.sign*(b-a)) := tr a b (late _ l).1
  obtain ⟨x, px, mem, move⟩ := periodic_point d T (fun a => closedBall (n a) ρ) P.go lp
    (by intro a; dsimp only; rw [per]) pg
    (fun _ => ⟨_, mem_closedBall_self pos⟩) (fun _ => isClosed_closedBall.isComplete)
    (fun a b l => (trap a b l).map)
    (fun a b l _ mx _ my => ((trap a b l).cost.mono (late _ l).2).lip reg mx my)
    (by
      intro a b c l k x m
      exact reg.trans ((trap a b l).cost x m).1 ((trap b c k).cost _ ((trap a b l).map m)).1)
  refine ⟨x, ?_, px, mem⟩
  intro a b
  obtain ⟨t, l, k⟩ := earlier d T a b
  rw [← move t a l, ← move t b k]
  have ta := ((trap t a l).cost _ (mem t)).1
  have ab := (reg.join ta).mpr ((trap t b k).cost _ (mem t)).1
  exact ⟨ab, reg.trans ta ab⟩

end Standard

variable {d : Side} {P : ℋ (Process E)} {n : ℋ (ℝ → E)} {r K a b : ℋ ℝ}

omit [NormedSpace ℝ E] in
private theorem tight {x y : ℋ E} (big : Follows K atTop) (pos : Ev (0 < r))
    (m : Ev (x ∈ closedBall y (K⁻¹*r))) :
    Tighter r x y := by
  intro ε ep
  have tiny : Cv K⁻¹ 0 := tendsto_inv_atTop_zero.comp big
  evt [pos, m, cv_lt tiny ep] with p m l
  exact (mem_closedBall.mp m).trans (mul_le_mul_of_nonneg_right l.le p.le)

private theorem Guide.finite (h : Guide d P n r)
    (le : Ev (0 ≤ d.sign*(b-a))) {x} (hx : Cv (d.sign*(b-a)) x) :
    ∃ l, Passes P n r a b l := by
  obtain ⟨_, ⟨_, ca⟩, _, test⟩ := h.window a
  have len : Cv (b-a) (d.sign*x) :=
    Cv.congr_ev (hx.const_mul _) (.all (d.sign_cancel _))
  exact ⟨_, test ca (cv_slide ca len) le⟩

private theorem weight_cv (big : Follows K atTop) {t : ℋ ℝ} {x} (cv : Cv t x) :
    Cv (exp (-K⁻¹*t)) 1 := by
  have tiny : Cv K⁻¹ 0 := tendsto_inv_atTop_zero.comp big
  simpa only [neg_zero, zero_mul, exp_zero] using (tiny.neg.mul cv).rexp

/-- For spans up to length K, the n→n endpoint miss is at most half
the prospective tube width. -/
private def Miss (d : Side) (P : Process E) (n : ℝ → E) (r K : ℝ) :=
  ∀ a b, d.sign*(b-a) ∈ Icc 0 K → dist (P.go a b (n a)) (n b) ≤ 0.5*(K⁻¹*r)

private theorem Guide.window_good (h : Guide d P n r) (big : Follows K atTop)
    (miss : Ev (Miss d P n r K)) :
    WindowGood d (Trap d P n (K⁻¹*r) (-K⁻¹)) := by
  intro t
  obtain ⟨c, center, D, test⟩ := h.window t
  refine ⟨c, center, max D 1, ?_⟩
  intro a b x y ca cb far
  obtain ⟨ge, pos⟩ := max_le_iff.mp far
  have len : Cv (b-a) (y-x) := by simpa only [sub_sub_sub_cancel_right] using cb.sub ca
  have cv : Cv (d.sign*(b-a)) (d.sign*(y-x)) := len.const_mul _
  have le := (cv_gt cv (zero_lt_one.trans_le pos)).mono le_of_lt
  have bound : Ev (Bound P n (K⁻¹*r) a b 0.5) := by
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun m => ?_
    obtain ⟨ok, _, v, low⟩ := (test ca cb le).2 (tight big h.pos m)
    exact ok.and ((cv_lt v (low ge)).mono le_of_lt)
  have w := cv_gt (weight_cv big cv) (by norm_num : (0.5 : ℝ) < 1)
  evt [h.reg, h.pos, top_gt big 0, miss, le, cv_lt_top cv big, bound, w]
    with reg p kp miss le lt bound w
  exact ⟨bound.mono w.le, bound.map reg (by positivity) (miss a b ⟨le, lt.le⟩)⟩

private theorem Guide.tube (h : Guide d P n r) (big : Follows K atTop)
    (miss : Ev (Miss d P n r K)) :
    Ev (Tube d P n r K) := by
  obtain ⟨D, _, trap⟩ := span d (Trap d P n (K⁻¹*r) (-K⁻¹))
    (h.reg.mono fun reg _ _ _ => Trap.trans reg) (h.window_good big miss)
  suffices Ev (Basin d P n (K⁻¹*r) (-K⁻¹) K) by
    evt [trap, this] with t b
    exact ⟨⟨D, t⟩, b⟩

  refine Ev.forall_iff.mpr fun a => Ev.forall_iff.mpr fun b => Ev.imp_iff.mpr fun le => ?_
  by_cases short : ∃ x, Cv (d.sign*(b-a)) x
  · obtain ⟨_, cv⟩ := short
    obtain ⟨_, test⟩ := h.finite le cv
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun m => ?_
    obtain ⟨ok, _, v, _⟩ := test.2 (tight big h.pos m)
    have lt := cv_lt_top v (big.atTop_mul_pos zero_lt_one (weight_cv big cv))
    exact ok.and (lt.mono le_of_lt)

  evt [trap, top_ge (top_of_not_cv le short) D, top_ge big 1] with trap long ge
  exact (trap a b long).cost.mono (le_mul_of_one_le_left (exp_pos _).le ge)

private theorem Guide.tubes (h : Guide d P n r) :
    ∀ᶠ K in atTop, Ev (Tube d P n r K) := by
  have e : ∀ᶠ K in atTop, Ev (Miss d P n r K → Tube d P n r K) :=
    Spillover.standard (fun _ big => Ev.imp_iff.mpr (h.tube big))
  filter_upwards [e, eventually_gt_atTop 0] with K tube kp
  apply Ev.imp_iff.mp tube
  refine Ev.forall_iff.mpr fun a => Ev.forall_iff.mpr fun b => Ev.imp_iff.mpr fun len => ?_
  obtain ⟨_, _, cv⟩ := exists_cv_mem isCompact_Icc len
  obtain ⟨_, test⟩ := h.finite (len.mono fun l => l.1) cv
  simp only [← mul_assoc]
  exact test.1 _ (by positivity)

/-- Exponential derivative bound, on a basin of width comparable to r. -/
def StableTube (d : Side) (P : ℋ (Process E)) (z : ℋ (ℝ → E)) (r : ℋ ℝ) :=
  ∃ δ > (0 : ℝ), ∃ v < (0 : ℝ), ∃ B > (0 : ℝ), Ev (Basin d P z (δ*r) v B)

theorem Guide.stable (h : Guide d P n r) {z : ℋ (ℝ → E)}
    (near : ∀ a : ℋ ℝ, Tighter r (z a) (n a)) :
    StableTube d P z r := by
  obtain ⟨K, t, kp⟩ := (h.tubes.and (eventually_gt_atTop 0)).exists
  have pos := inv_pos.mpr kp
  refine ⟨K⁻¹/2, half_pos pos, -K⁻¹, neg_lt_zero.mpr pos, K, kp, Ev.forall_iff.mpr fun a => ?_⟩
  evt [t, near a _ (half_pos pos)] with t m
  intro b le x mx
  exact t.basin _ _ le x ((dist_triangle _ _ _).trans
    ((add_le_add (mem_closedBall.mp mx) m).trans (by rw [← add_mul, add_halves])))

/-- Periodic trajectory tracking n to within o(r). See also `Guide.stable`. -/
theorem Guide.track [CompleteSpace E] (h : Guide d P n r) {L : ℋ ℝ}
    (per : Ev (0 < L ∧ Function.Periodic n L ∧
      ∀ a b, P.go (a+L) (b+L) = P.go a b)) :
    ∃ z : ℋ (ℝ → E), Ev (Trajectory P z ∧ Function.Periodic z L) ∧
      ∀ a : ℋ ℝ, Tighter r (z a) (n a) := by
  obtain ⟨K, big, tube⟩ := Spillover.extract atTop (Tube d P n r) h.tubes.frequently
  have ex : Ev (∃ z, (Trajectory P z ∧ Function.Periodic z L) ∧
      ∀ a, z a ∈ closedBall (n a) (K⁻¹*r)) := by
    evt [tube, top_gt big 0, per, h.pos, h.reg] with t kp p rp reg
    obtain ⟨z, traj, per, mem⟩ := periodic_of_trap reg (by positivity)
      (neg_lt_zero.mpr (inv_pos.mpr kp)) t.trap p.1 p.2.1 p.2.2
    exact ⟨z, ⟨traj, per⟩, mem⟩
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp ex
  exact ⟨z, hz.mono And.left, fun a => tight big h.pos (hz.mono fun g => g.2 a)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Tether
