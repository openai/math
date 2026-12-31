module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.AnalyticBall.Constructions


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace AnalyticBall.AnalyticGauge

open Filter Topology

variable [Scale] {X D : Type*} [AddCommGroup X] [Module 𝓡 X]
  [AddCommGroup D] [Module 𝓡 D]

/-- In the balanced core of the graph. -/
def Always (M : X → D → Prop) (x : X) (e : D) : Prop :=
  ∀ c : 𝓡, ‖c‖ ≤ 1 → M (c • x) (c • e)

/-- Approximate right inversion through radius `R`:
the balanced core can meet demands to within half their
(positive) budget. -/
def Fills (w : AnalyticGauge X) (v : AnalyticGauge D) (M : X → D → Prop) (R : ℝ) : Prop :=
  ∀ ⦃r : ℝ⦄, 0 < r → r ≤ R → ∀ d, v.B d r →
    ∃ x e, w.B x r ∧ v.B (d-e) (r/2) ∧ Always M x e

/-- A closed additive graph satisfying approximate lifting. -/
structure Graph (w : AnalyticGauge X) (v : AnalyticGauge D) (M : X → D → Prop) (R : ℝ) : Prop where
  left : w.Good
  right : v.Good
  zero : M 0 0
  add : ∀ ⦃x d y e⦄, M x d → M y e → M (x+y) (d+e)
  closed : ∀ ⦃x d a b⦄, w.Lim a x → v.Lim b d → (∀ n, M (a n) (b n)) → M x d
  fills : Fills w v M R

/-- Budget contraction on a ball. -/
def Halves (w : AnalyticGauge X) (v : AnalyticGauge D) (r : ℝ) (F : X → D) : Prop :=
  ∀ x y, w.B x r → w.B y r → ∀ s, 0 ≤ s →
    w.B (x-y) s → v.B (F x - F y) (s/2)

variable {w : AnalyticGauge X} {v : AnalyticGauge D} {M : X → D → Prop} {R r : ℝ}

/-- For approximate lifting it's enough to sell unit demands. -/
theorem fills (hw : Laws w.B) (hv : Laws v.B)
    (h : ∀ i, v.B i 1 →
      ∃ q e, w.B q 1 ∧ v.B (i-e) (1/2) ∧
        ∀ s : 𝓡, ‖s‖ ≤ R → M (s • q) (s • e)) :
    Fills w v M R := by
  intro r hr hle i hi
  obtain ⟨s, j, hs, hj, rfl⟩ := hv.factor hr hi
  obtain ⟨q, e, hq, he, m⟩ := h _ hj
  refine ⟨s • q, s • e, hw.mono (hw.smul hq s) ((mul_one _).trans hs).le, ?_, ?_⟩
  · rw [← smul_sub, ← hs, ← mul_one_div]
    exact hv.smul he s
  · intro a ha
    rw [← mul_smul, ← mul_smul]
    exact m _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) ha).trans
      (hs.trans_le hle)))

variable {F : X → D}

private theorem Always.mem {x e} (h : Always M x e) : M x e := by
  simpa only [one_smul] using h 1 norm_one.le

private theorem Lim.step (hw : w.Good) {u x} (h : w.Lim u x)
    {c : 𝓡} (hc : ‖c‖ ≤ 1) : w.Lim (fun n => c • u n) (c • x) :=
  fun _ he => (h _ he).mono fun _ hn => by
    rw [← smul_sub]
    exact hw.step he.le hn hc

namespace Graph

variable (g : Graph w v M R)
include g

-- Always maintain balance (this strengthening will let us lift plots).
private theorem clear (hr : 0 ≤ r) (hle : r ≤ R) (h0 : v.B (F 0) r)
    (lip : Halves w v r F) : ∃ x, w.B x r ∧ Always M x (F x) := by
  have hw := g.left
  have hv := g.right
  let s (n : ℕ) := (1/2)^n * r
  have s0 : s 0 = r := by simp [s]
  have rate : DecayRate s := .geom hr (by norm_num) (by norm_num)
  have ss n : s (n+1) = s n / 2 := by
    unfold s
    rw [pow_succ', mul_assoc, one_div, div_eq_inv_mul]

  -- Improve the residual by half.
  let P (n : ℕ) (x : X) := w.B x r ∧ ∃ e, Always M x e ∧ v.B (F x - e) (s n)
  have hP : P 0 0 :=
    ⟨hw.zero' hr, 0, fun _ _ => by rw [smul_zero, smul_zero]; exact g.zero, by rwa [sub_zero, s0]⟩
  have step (n x) (h : P n x) : ∃ y, P (n+1) y ∧ w.B (y-x) (s n) := by
    rcases (rate.nn n).eq_or_lt with hsn | hsn
    · exact ⟨x, by simpa only [P, ss, ← hsn, zero_div] using h, hw.refl (rate.nn _)⟩
    obtain ⟨hx, e, he, hb⟩ := h
    have le := (rate.anti (Nat.zero_le n)).trans_eq s0
    obtain ⟨y, f, hy, herr, hyf⟩ := g.fills hsn (le.trans hle) _ hb
    have hx' := hw.add hx (hw.mono hy le)
    have hy' : w.B (x+y-x) (s n) := by rwa [add_sub_cancel_left]
    have ha : Always M (x+y) (e+f) := fun c hc => by
      rw [smul_add, smul_add]
      exact g.add (he c hc) (hyf c hc)
    refine ⟨_, ⟨hx', _, ha, ?_⟩, hy'⟩
    rw [ss]
    exact hv.trans (lip _ _ hx' hx _ hsn.le hy') (by rwa [sub_add_eq_sub_sub])
  choose f hf hf' using step
  let u : ∀ n, {x // P n x} := Nat.rec ⟨0, hP⟩ (fun n x => ⟨_, hf n _ x.property⟩)
  choose e he he' using fun n => (u n).property.2

  -- Limit solves the equation.
  obtain ⟨x, hx⟩ := hw.complete rate (u := fun n => (u n).val) (fun n => hf' n _ _)
  have hx' := hw.of_sub (hw.mono (hx 0) s0.le) (u 0).property.1
  have lim : v.Lim e (F x) :=
    hv.lim rate.tends fun n =>
      hv.trans (hv.mono (lip _ _ hx' (u n).property.1 _ (rate.nn _) (hx n))
        (half_le_self (rate.nn _))) (he' n)
  exact ⟨x, hx', fun c hc =>
    g.closed ((hw.lim rate.tends hx).step hw hc) (lim.step hv hc) fun n => he n c hc⟩

/-- Solve by successive improvement. -/
theorem solve (hr : 0 ≤ r) (hle : r ≤ R) (h0 : v.B (F 0) r) (lip : Halves w v r F) :
    ∃ x, w.B x r ∧ M x (F x) :=
  let ⟨x, hx, m⟩ := g.clear hr hle h0 lip
  ⟨x, hx, m.mem⟩

/-- In particular we have exact lifting. -/
private theorem lift (hr : 0 ≤ r) (hle : r ≤ R) (d) (hd : v.B d r) :
    ∃ x, w.B x r ∧ Always M x d :=
  g.clear hr hle (F := fun _ => d) hd fun _ _ _ _ _ hs _ => g.right.refl (by positivity)

end Graph

/-! ## Through analytic parameters

Package bounded plots as a function space with its own good purse.
This is convenient as we get all the same solve tools in that space.
-/

private def paths (w : AnalyticGauge X) : AnalyticGauge (𝓡 → X) :=
  let p := rows {z : 𝓡 | ‖z‖ < 1} w
  p.restrict fun f r => p.B f r ∧ w.Plot f

private theorem good_paths (hw : w.Good) : (paths w).Good :=
  have hSeal : Sealed (rows {z : 𝓡 | ‖z‖ < 1} w) (fun f _ => w.Plot f) :=
    .pred (hw.plot_const _) (fun _ _ => hw.plot_add)
      (fun _ hf _ => hw.plot_smul (.const _) hf)
      (fun _ _ _ _ hl h =>
        hw.plot_lim h fun z hz _ he => (hl _ he).mono fun _ hn => hn z hz)
  hSeal.enhance (hw.rows _) (fun _ _ => Iff.rfl)

open Finset

-- Construct the plot from bounded coefficients.
private theorem sum_plot (hw : w.Good) (hr : 0 ≤ r)
    {a : ℕ → X} (ha : ∀ n, w.B (a n) r) :
    ∃ f, (paths w).B f r ∧
      ∀ z, ‖z‖ < 1 → w.Lim (fun n => ∑ k ∈ range n, z^k • a k) (f z) := by
  let u n (z : 𝓡) := ∑ k ∈ range n, z^k • a k
  have p n : w.Plot (u n) := by
    induction n with
    | zero => simpa only [u, sum_range_zero] using hw.plot_const 0
    | succ n ih =>
      simpa only [u, sum_range_succ] using hw.plot_add ih
        (hw.plot_smul (Disc.id.pow n) (hw.plot_const (a n)))
  have s z (hz : ‖z‖ < 1) : ∃ x, w.B x r ∧ w.Lim (fun n => u n z) x := by
    have rate := DecayRate.geom hr (norm_nonneg z) hz
    obtain ⟨x, hx⟩ := hw.complete rate (u := fun n => ∑ k ∈ range n, z^k • a k) (hw.series ha z)
    exact ⟨x, by simpa only [sum_range_zero, sub_zero, pow_zero, one_mul] using hx 0,
      hw.lim rate.tends hx⟩
  choose! f b lim using s
  exact ⟨f, ⟨b, hw.plot_lim p lim⟩, lim⟩

/-- Pointwise use of the graph lifts to a graph on plots. -/
private theorem Graph.paths_graph (g : Graph w v M R) :
    Graph (paths w) (paths v) (fun x d => ∀ z, ‖z‖ < 1 → M (x z) (d z)) R where
  left := good_paths g.left
  right := good_paths g.right
  zero _ _ := g.zero
  add _ _ _ _ h h' z hz := g.add (h z hz) (h' z hz)
  closed _ _ a b h h' m z hz :=
    g.closed (a := fun n => a n z) (b := fun n => b n z)
      (fun _ he => (h _ he).mono fun _ hh => hh.1 z hz)
      (fun _ he => (h' _ he).mono fun _ hh => hh.1 z hz)
      (fun n => m n z hz)
  fills _ hr hle d hd := by
    -- Expand the demand; lift each coefficient exactly.
    obtain ⟨b, -, hb, rem⟩ := g.right.expand hr.le hd.2 hd.1
    choose a ha m using fun k => g.lift hr.le hle _ (hb k)
    obtain ⟨x, hx, lim⟩ := sum_plot g.left hr.le ha
    refine ⟨x, d, hx, (good_paths g.right).refl (half_pos hr).le, fun c hc z hz => ?_⟩
    -- At each z, pass the graph relation from terms to the sum.
    have l := g.right.lim (DecayRate.geom hr.le (norm_nonneg z) hz).tends (rem z hz)
    refine g.closed ((lim z hz).step g.left hc) (l.step g.right hc) fun n => ?_
    induction n with
    | zero =>
      simpa only [sum_range_zero, smul_zero] using g.zero
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, smul_add, smul_add, ← mul_smul, ← mul_smul]
      refine g.add ih (m n _ ?_)
      rw [norm_mul, norm_pow]
      exact ProductBound.le_one hc (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hz.le)

/-- Solve through an analytic parameter in the open unit disc.
If `F` preserves plots and `F 0 0 = 0` (besides usual
small-Lipschitz and size assumptions), get an analytic solution
through zero. -/
theorem Graph.family (g : Graph w v M r) (hr : 0 ≤ r)
    {F : 𝓡 → X → D} (h0 : ∀ z, ‖z‖ < 1 → v.B (F z 0) r) (hc : F 0 0 = 0)
    (lip : ∀ z, ‖z‖ < 1 → Halves w v r (F z))
    (plot : ∀ x : 𝓡 → X, w.Plot x → (∀ z, ‖z‖ < 1 → w.B (x z) r) →
      v.Plot (fun z => F z (x z))) :
    ∃ x : 𝓡 → X, w.Plot x ∧ x 0 = 0 ∧
      ∀ z, ‖z‖ < 1 → w.B (x z) r ∧ M (x z) (F z (x z)) := by
  -- Solve on plots. A centering trick forces the final
  -- solution to be the literal zero at z = 0.
  have hw := g.left
  have hv := g.right
  have z0 : ‖(0 : 𝓡)‖ < 1 := by simp
  let T (x : 𝓡 → X) (z : 𝓡) := F z (x z - x 0)
  have centered {x} (hx : (paths w).B x r) z (hz : ‖z‖ < 1) : w.B (x z - x 0) r :=
    hw.sub (hx.1 z hz) (hx.1 _ z0)
  have pt {x} (hx : (paths w).B x r) : v.Plot (T x) :=
    plot _ (hw.plot_sub hx.2 (hw.plot_const _)) (centered hx)
  have t0 : (paths v).B (T 0) r :=
    ⟨fun z hz => by simpa only [T, Pi.zero_apply, sub_self] using h0 z hz,
     pt ((good_paths hw).zero' hr)⟩
  have ht : Halves (paths w) (paths v) r T := by
    intro x y hx hy s hs h
    refine ⟨fun z hz => lip z hz _ _ (centered hx z hz) (centered hy z hz) _ hs ?_,
      hv.plot_sub (pt hx) (pt hy)⟩
    rw [sub_sub_sub_comm]
    exact hw.sub (h.1 z hz) (h.1 0 z0)
  obtain ⟨x, hx, m⟩ := g.paths_graph.clear hr le_rfl t0 ht

  -- Now (-x₀, 0) is also in the graph.
  have m0 : M (-(x 0)) 0 := by
    simpa only [Pi.smul_apply, neg_one_smul, T, sub_self, hc, neg_zero]
      using m (-1) (by simp) _ z0
  refine ⟨_, hw.plot_sub hx.2 (hw.plot_const (x 0)), sub_self _, fun z hz => ⟨centered hx z hz, ?_⟩⟩
  simpa only [add_zero, T, sub_eq_add_neg] using g.add (m.mem z hz) m0

end AnalyticBall.AnalyticGauge

end

/-!
## Lifting around an unperturbed derivative

We solve

    A(x) = g(x) − f(0) + pin(x),

near zero, in purse budgets. Think of g as the nonlinear targets
(e.g., the drift and the coupon earnings); for pin we only need
a small Lipschitz constant besides control of the initial value.
A need not be bounded in budget. We
work with an unperturbed map f with analytic bounds at some large
radius; g is a nearby perturbation at a smaller radius.

The main hypothesis is selling: we can lift unit demands through
the linearization A − Df(0), still paying unit (see `Press.sell`
for precise scaling).

Then:
* we can solve the perturbed problem;
* we can also lift through its tangent problem (Dg at a new point),
  with a fresh pin term.

Indeed we can use the graph of A − Df(0); in the tangent problem we
put just the *change* of derivative on the right.
-/

namespace AnalyticBall.AnalyticGauge

open Filter Topology

variable [Scale]
variable {X Y : Type*} [AddCommGroup X] [Module 𝓡 X] [AddCommGroup Y] [Module 𝓡 Y]

@[expose] public noncomputable section

/-- Directional derivative claim. -/
abbrev Threads [TopologicalSpace Y] (f : X → Y) (x h : X) (y : Y) : Prop :=
  HasSlope (fun t => f (x + t • h)) y

/-- Setup of the two-radius implicit solver.
The solve radius is `r`, the lab radius `R`. -/
structure Press [TopologicalSpace Y]
    (w : AnalyticGauge X) (v : AnalyticGauge Y) (R C r : ℝ)
    (A : X →ₗ[𝓡] Y) (f g : X → Y) : Prop where
  left : w.Good
  right : v.Firm
  pos : 0 < r
  lt : r < R
  nonneg : 0 ≤ C
  small : (r/R)^2 * C ≤ r/2
  graph_limit : ∀ ⦃u x⦄, w.Lim u x → Tendsto (fun n => A (u n)) atTop (𝓝 (A x))
  lines : OnLines w v R f
  perturbed : OnLines w v r g
  cost (x) : w.B x R → v.B (f x) C
  close (x) : w.B x r → v.B (g x - f x) (r/2)
  sell (d) : v.B d 1 → ∃ x, w.B x 1 ∧
    ∀ a : 𝓡, ‖a‖ ≤ r → Threads f 0 (a • x) (A (a • x) - a • d)

end -- public

noncomputable section

/-! ### Extracting a linearized halo -/

variable {w : AnalyticGauge X} {v : AnalyticGauge Y} {R r C : ℝ} {f g : X → Y}
variable {x h k : X} {t : 𝓡}

theorem Halo.halves (p : Halo w v R (R/2) f) : Halves w v R f := by
  intro x y hx hy s hs h
  have b := p.lip hx hy hs h
  rwa [div_right_comm, div_self p.pos.ne', one_div, ← div_eq_inv_mul] at b

variable [TopologicalSpace Y]

/-- The first coefficient as a function of direction. -/
structure Stamp (w : AnalyticGauge X) (v : AnalyticGauge Y) (R C : ℝ) (f : X → Y) (x : X)
    (D : X → Y) : Prop extends Halo w v R C f where
  here : w.B x R
  firm : v.Firm
  costD (h : X) : w.B h R → v.B (D h) C
  threads (h : X) : w.B h R → Threads f x h (D h)
  taylor (h : X) : w.B h R → ∀ t : 𝓡, ‖t‖ < 1 →
    v.B (f (x + t • h) - f x - t • D h) (‖t‖^2 * C)

theorem Halo.stamp (p : Halo w v R C f) (hv : v.Firm) (hx : w.B x R) :
    ∃ D, Stamp w v R C f x D := by
  choose! D d b quad using fun h hh => hv.linear p.nonneg (p.lines x h hx hh) fun t ht => by
    rw [zero_smul, add_zero]
    exact hv.sub (p.cost _ (p.left.add hx (p.left.step p.pos.le hh ht.le))) (p.cost _ hx)
  exact ⟨D, p, hx, hv, b, d, by simpa only [zero_smul, add_zero] using quad⟩

namespace Stamp

variable [T2Space Y] {D : X → Y} (d : Stamp w v R C f x D)
include d

theorem add (hh : w.B h R) (hk : w.B k R) : D (h + k) = D h + D k := by
  refine (d.threads _ (d.left.add hh hk)).unique (d.firm.slope (r := C) fun t ht => ?_)
  rw [zero_smul, add_zero, smul_add, smul_add, ← add_assoc]

  -- The mixed difference is second order. One more Schwarz.
  have line := d.right.plot_sub
    (d.lines _ k (d.left.add d.here (d.left.step d.pos.le hh ht.le)) hk)
    (d.lines _ k d.here hk)
  have m := d.right.schwarz (mul_nonneg (norm_nonneg t) d.nonneg) line (by
    intro z hz
    rw [add_right_comm]
    exact d.step (d.left.add d.here (d.left.step d.pos.le hk hz.le)) hh ht) ht
  rw [zero_smul, add_zero, add_zero, ← mul_assoc, ← sq] at m
  convert d.right.add (d.right.add m (d.taylor _ hh t ht)) (d.taylor _ hk t ht) using 1
  abel

theorem zero : D 0 = 0 := by
  have z := d.left.zero' d.pos.le
  simpa using (d.add z z).symm

variable [ContinuousConstSMul 𝓡 Y]

theorem mul (hh : w.B h R) (ht : ‖t‖ < 1) : D (t • h) = t • D h := by
  apply (d.threads _ (d.left.step d.pos.le hh ht.le)).unique
  simpa only [mul_smul] using (d.threads _ hh).stretch t

theorem row (hh : w.B h R) (hk : w.B k R) (ht : ‖t‖ < 1) :
    D (h + t • k) = D h + t • D k := by
  rw [d.add hh (d.left.step d.pos.le hk ht.le), d.mul hk ht]

theorem linearized : Halo w v R C D where
  cost := d.costD
  lines _ _ hh hk := d.right.plot_congr (d.right.plot_line _ _)
    (fun _ ht => (d.row hh hk ht).symm)
  pos := d.pos
  nonneg := d.nonneg
  left := d.left
  right := d.right

theorem quad (hr : 0 < r) (hlt : r < R) (hh : w.B h r) :
    v.B (f (x + h) - f x - D h) ((r/R)^2 * C) := by
  obtain ⟨t, k, e, hk, rfl⟩ := d.left.adjust hr d.pos hh
  have ht := e.trans_lt ((div_lt_one d.pos).mpr hlt)
  rw [d.mul hk ht, ← e]
  exact d.taylor _ hk t ht

end Stamp

/-! ### Reduction to graph lift -/

/-- Lift through the perturbed equation (measuring change from `f 0`)
or through its tangent problem at any small point. We accommodate
a fresh `pin` (budget contraction, small at zero) in either problem:
* solve `A x = g x - f 0 + pin x`;
* given small `x`, solve `A h = Dg(x) h + pin h`. -/
public theorem Press.lift [T2Space Y] [ContinuousConstSMul 𝓡 Y] [IsTopologicalAddGroup Y]
    {A : X →ₗ[𝓡] Y} (p : Press w v R C r A f g) {pin : X → Y} (hp : Halves w v r pin) :
    (v.B (pin 0) r → ∃ x, w.B x r ∧ A x = g x - f 0 + pin x) ∧
    (∀ ⦃x s⦄, w.B x r → 0 ≤ s → s ≤ r → v.B (pin 0) s →
      ∃ h, w.B h s ∧ Threads g x h (A h - pin h)) := by
  have hR := p.pos.trans p.lt
  have hf : Halo w v R C f := ⟨p.cost, p.lines, hR, p.nonneg, p.left, p.right.toGood⟩
  obtain ⟨D, d⟩ := hf.stamp p.right (p.left.zero' hR.le)

  -- Use the graph of A − Df(0).
  let M (x) (y) := w.B x R ∧ A x - D x = y
  have graph : Graph w v M r := {
    left := p.left
    right := p.right.toGood
    zero := ⟨d.here, by rw [map_zero, d.zero, sub_self]⟩
    add := by
      rintro x y u t ⟨hx, rfl⟩ ⟨hu, rfl⟩
      exact ⟨d.left.add hx hu, by rw [map_add, d.add hx hu, add_sub_add_comm]⟩
    closed := by
      intro x y a b ha hb h
      have hx := d.left.of_lim d.pos.le ha (.of_forall fun n => (h n).1)
      exact ⟨hx, tendsto_nhds_unique
        (((p.graph_limit ha).sub (p.right.tends (d.linearized.lim hx ha))).congr (fun n => (h n).2))
        (p.right.tends hb)⟩
    fills := by
      refine fills d.left.toLaws d.right.toLaws ?_
      intro y hy
      obtain ⟨x, hx, he⟩ := p.sell y hy
      exact ⟨x, y, hx, d.right.refl (by norm_num), fun a ha => by
        have h := d.left.mono (d.left.smul hx a) (by simpa using ha.trans p.lt.le)
        exact ⟨h, by rw [(d.threads _ h).unique (he a ha), sub_sub_cancel]⟩⟩ }

  -- We can lift through the graph against pin plus
  -- any remainder costing r/2, taking s ≤ r
  -- if that's enough to pay both initial values.
  have punch {s} (hs : 0 ≤ s) (hlt : s ≤ r) (hp0 : v.B (pin 0) s)
      (chip : X → Y) (hc : Halo w v r (r/2) chip) (hc0 : v.B (chip 0) s) :
      ∃ x, w.B x s ∧ A x = chip x + pin x + D x := by
    obtain ⟨x, hx, _, he⟩ := graph.solve hs hlt
      (F := fun x => chip x + pin x) (p.right.add hc0 hp0) (fun x y hx hy t ht h => by
        rw [add_sub_add_comm]
        have hx := d.left.mono hx hlt
        have hy := d.left.mono hy hlt
        exact p.right.add (hc.halves _ _ hx hy _ ht h) (hp x y hx hy t ht h))
    exact ⟨x, hx, sub_eq_iff_eq_add.mp he⟩

  -- The perturbed remainder has this cost.
  let F (x) := g x - f 0 - D x
  have c : Halo w v r (r/2) F := {
    cost x hx := by
      have b := p.right.mono (d.quad p.pos p.lt hx) p.small
      rw [zero_add] at b
      have h := p.right.add (p.close x hx) b
      rwa [← add_sub_assoc, ← add_sub_assoc, sub_add_cancel] at h
    lines _ _ hx hh := p.right.plot_sub
      (p.right.plot_sub (p.perturbed _ _ hx hh) (p.right.plot_const _))
      (d.linearized.lines _ _ (d.left.mono hx p.lt.le) (d.left.mono hh p.lt.le))
    pos := p.pos
    nonneg := (half_pos p.pos).le
    left := d.left
    right := d.right }

  constructor
  · -- Lift against F.
    intro hp0
    have c0 := p.right.mono (c.cost 0 (p.left.zero' p.pos.le)) (half_le_self p.pos.le)
    obtain ⟨x, hx, he⟩ := punch p.pos.le le_rfl hp0 F c c0
    exact ⟨x, hx, by rw [he, add_right_comm]; unfold F; rw [sub_add_cancel]⟩

  · -- Lift against the derivative of F.
    intro x s hx hs hlt hp0
    obtain ⟨E, e⟩ := c.stamp p.right hx
    obtain ⟨h, hh, he⟩ := punch hs hlt hp0 E e.linearized (e.zero.symm ▸ p.right.zero' hs)
    refine ⟨h, hh, ?_⟩
    rw [he, add_right_comm, add_sub_cancel_right]

    -- Read off Dg(x) = E + D in this direction.
    have hh := p.left.mono hh hlt
    refine p.right.slope (r := r/2) fun t ht => ?_
    have b := e.taylor _ hh t ht
    unfold F at b
    rw [d.row (d.left.mono e.here p.lt.le) (d.left.mono hh p.lt.le) ht,
      sub_sub_sub_comm, sub_sub_sub_cancel_right, add_sub_cancel_left] at b
    rwa [zero_smul, add_zero, add_comm (E h), smul_add, sub_add_eq_sub_sub]

end

end AnalyticBall.AnalyticGauge

end OAI.Analysis.AsymptoticField
