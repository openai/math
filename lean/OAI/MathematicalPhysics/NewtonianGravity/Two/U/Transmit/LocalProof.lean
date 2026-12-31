module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Defs
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Local.LocalChart
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

/-!
# Saddle local sharp transmission

The manuscript gets uniform analytic error from a holomorphic finite dwell
contraction in weighted coordinates. We instead apply a real analytic IFT
in Banach space on all dwells at once on a compactified corner.
As in the fixed-neighborhood estimate there, we take fixed geometric
weights with rate q arbitrarily close to the saddle modulus r. 'Sharp'
here refers to the endpoint error at rate c^(2n) for any c > r, needed
for transmission (not the even finer polynomial losses at rate r). We
only state error for the endpoints.

Outline (first two points in `LocalChart`):

* Extend the fixed point and tangent invariant subspaces by the analytic IFT;
  contractivity gives Lagrangian automatically; normalize dual frame.
* Parametrize stable and unstable axes, with linearizing parameters.
  Single contraction: along the desired stable orbit whose linear
  parameter decays like q^i, solve **backwards** for the nonlinear part
  with weight q^(2i), since q² below stable minimum modulus. Axes again
  Lagrangian automatically; extend to canonical chart.
* In the chart, symplecticity forces the cubic bidegrees of both remainders.
  On a dwell i+j=n with weights q^i, q^j this gains an explicit factor q^n.
  Substitute a free parameter for that factor; at zero we have the linear
  dwell. Analytic dependence thus gives the sharp transmission estimate
  (take q < c).

-/

noncomputable section

open Filter Set Metric
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed Topology ContDiff RealInnerProductSpace

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Local

open Symp

set_option maxSynthPendingDepth 3

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-!
## Normal form for a dwell step

For the saddle map in linear-axis canonical coordinates, symplecticity
forces vanishing of certain first derivatives along the axes. This gives
a particularly simple remainder form useful for long dwells:

* s' = d s + B(s, u)[u, s, s]
* u = e u' + C(s, u)[s, u, u]

with e = d* and B, C analytic (also in parameters). Thus we still use a
mixed recurrence like for a generating function, but don't need the
function itself.
-/

section

local notation "X" => E × E

structure Step (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  d : Op E
  e : Op E
  B : E × E → Lin E (Lin E (Op E))
  C : E × E → Lin E (Lin E (Op E))

namespace Step

def rs (m : Step E) (x : X) := m.B x x.2 x.1 x.1

def ru (m : Step E) (x : X) := m.C x x.1 x.2 x.2

structure Rel (m : Step E) (x y : X) : Prop where
  s : y.1 = m.d x.1 + m.rs x
  u : x.2 = m.e y.2 + m.ru x

theorem Rel.unique {m : Step E} {x y z : X} (h : m.Rel x y) (h' : m.Rel x z)
    (hi : m.e.IsInvertible) : y = z :=
  Prod.ext (h.s.trans h'.s.symm)
    (hi.injective (add_right_cancel (h.u.symm.trans h'.u)))

structure Regular (m : P → Step E) (p : P) (r : ℝ) : Prop where
  cd : ContDiffAt ℝ ω (fun b => (m b).d) p
  ce : ContDiffAt ℝ ω (fun b => (m b).e) p
  cB : ContDiffAt ℝ ω (fun z : P × X => (m z.1).B z.2) (p, 0)
  cC : ContDiffAt ℝ ω (fun z : P × X => (m z.1).C z.2) (p, 0)
  pos : 0 < r
  lt : r < 1
  norm_d : ‖(m p).d‖ ≤ r
  norm_e : ‖(m p).e‖ ≤ r

end Step

local notation "Y" => Z × Z

structure Normal [CompleteSpace Z] (S : Saddle P Z) (w u : P → Y → Y)
    (m : P → Step Z) : Prop where
  regular : Step.Regular m S.p0 S.r
  d (p : P) : (m p).d = S.d p
  e (p : P) : (m p).e = adj (S.d p)
  down : ∀ᶠ z : P × Y in 𝓝 (S.p0, S.o S.p0),
    (m z.1).Rel (u z.1 z.2) (u z.1 (S.f z.1 z.2))
  up : ∀ᶠ z : P × Y in 𝓝 (S.p0, 0),
    ∀ y, (m z.1).Rel z.2 y → S.f z.1 (w z.1 z.2) = w z.1 y

private theorem quadratic [CompleteSpace F]
    {f : P × E → F} (c : ContDiffAt ℝ ω f (p, 0))
    (h : ∀ᶠ b in 𝓝 p, f (b, 0) = 0 ∧ fderiv ℝ (fun x => f (b, x)) 0 = 0) :
    ∃ B : P × E → Lin E (Lin E F), ContDiffAt ℝ ω B (p, 0) ∧
      ∀ᶠ z in 𝓝 (p, 0), B z z.2 z.2 = f z := by
  have c' := ContDiffAt.hdmd (m := ω) c le_top
  refine ⟨_, (ContDiffAt.hdmd c') le_top, ?_⟩
  filter_upwards [(ContDiffAt.eventually_hdmd_apply c) (by simp),
    (ContDiffAt.eventually_hdmd_apply c') (by simp),
    continuousAt_fst.eventually h,
    (continuousAt_fst.prodMk_nhds tendsto_const_nhds).eventually (c.eventually (by simp))]
    with z e e' hz cz
  have ez : hdmd f (z.1, 0) = 0 := by
    rw [hdmd_zero, ← partial_right (cz.differentiableAt (by simp))]
    exact hz.2
  rw [e', ez, sub_zero, e, hz.1, sub_zero]

/-- If R(x, t) vanishes on t=0 and vanishes to second order in x
on x=0, then R is factored by x, x, t. -/
private theorem cubic [CompleteSpace E] (R : P → E → E → E)
    (c : ContDiffAt ℝ ω (fun z : P × X => R z.1 z.2.1 z.2.2) (p, 0))
    (ha : ∀ᶠ z : P × E in 𝓝 (p, 0), R z.1 z.2 0 = 0)
    (hb : ∀ᶠ z : P × E in 𝓝 (p, 0), R z.1 0 z.2 = 0 ∧
      fderiv ℝ (fun x => R z.1 x z.2) 0 = 0) :
    ∃ A : P → X → Lin E (Lin E (Op E)),
      ContDiffAt ℝ ω (Function.uncurry A) (p, 0) ∧
      ∀ᶠ z : P × X in 𝓝 (p, 0),
        A z.1 z.2 z.2.2 z.2.1 z.2.1 = R z.1 z.2.1 z.2.2 := by
  obtain ⟨B, cb, h⟩ := quadratic (p := (p, 0))
    (f := fun z => R z.1.1 z.2 z.1.2) (by cd [c]; rfl) hb
  let B' : (P × E) × E → _ := fun z => B ((z.1.1, z.2), z.1.2)
  have c' : ContDiffAt ℝ ω B' ((p, 0), 0) := by unfold B'; cd [cb]
  have ca := ContDiffAt.hdmd (m := ω) c' le_top
  refine ⟨fun b x => hdmd B' ((b, x.1), x.2), ?_, ?_⟩
  · cd [ca]
    all_goals rfl
  have tp := @continuousAt_fst P X _ _ (p, 0)
  have tx : Tendsto (fun z : P × X => z.2.1) (𝓝 (p, 0)) (𝓝 0) := continuousAt_snd.fst
  have tt : Tendsto (fun z : P × X => z.2.2) (𝓝 (p, 0)) (𝓝 0) := continuousAt_snd.snd
  filter_upwards [((tp.prodMk_nhds tx).prodMk_nhds tt).eventually
      (ContDiffAt.eventually_hdmd_apply c' (by simp)), (tp.prodMk_nhds tx).eventually ha,
    ((tp.prodMk_nhds tt).prodMk_nhds tx).eventually h,
    ((tp.prodMk_nhds tendsto_const_nhds).prodMk_nhds tx).eventually h]
    with z hz h0 e e'
  rw [hz]
  simp only [B', sub_apply]
  rw [e, e', h0, sub_zero]

variable [CompleteSpace Z]

private theorem alongStable {g : Y → Y} {d : Op Z} {s : Z}
    (dg : DifferentiableAt ℝ g (s, 0))
    (hg : Preserves (canon Z) (canon Z) (fderiv ℝ g (s, 0)))
    (e : ∀ᶠ x in 𝓝 s, g (x, 0) = (d x, 0)) :
    fderiv ℝ (fun u => u - adj d (g (s, u)).2) 0 = 0 := by
  refine ContinuousLinearMap.ext fun y => ?_
  fd [dg]
  change _ = 0
  refine sub_eq_zero.mpr (ext_inner_left ℝ fun x => ?_)
  have a := OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.diffEq ℝ
    (show (fun x => g (x, 0)) =ᶠ[𝓝 s] (fun x => (d x, 0)) from e) x
  fd [dg] at a
  rw [adj_inner_right]
  have b := hg (x, 0) (0, y)
  rw [a, canon_apply, canon_apply] at b
  vector [b]

private theorem alongUnstable {g : Y → Y} {d : Op Z} {u : Z}
    (dg : DifferentiableAt ℝ g (0, u))
    (hg : Preserves (canon Z) (canon Z) (fderiv ℝ g (0, u)))
    (e : ∀ᶠ y in 𝓝 u, g (0, y) = (0, (adj d).inverse y))
    (hi : (adj d).IsInvertible) :
    fderiv ℝ (fun s => (g (s, u)).1 - d s) 0 = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  fd [dg]
  change _ = 0
  refine sub_eq_zero.mpr (ext_inner_right ℝ fun y => ?_)
  have a := OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.diffEq ℝ (show (fun y => g (0, y)) =ᶠ[𝓝 u]
    (fun y => (0, (adj d).inverse y)) from e) (adj d y)
  fd [dg] at a
  have b := hg (x, 0) (0, adj d y)
  rw [a, hi.inverse_apply_self, canon_apply, canon_apply, adj_inner_right] at b
  vector [b]

private theorem makeStep {d : P → Op Z} {g : P → Y → Y} {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hd : ‖d p‖ ≤ r)
    (cd : ContDiffAt ℝ ω d p) (cg : ContDiffAt ℝ ω (Function.uncurry g) (p, 0))
    (hg : ∀ᶠ z : P × Y in 𝓝 (p, 0), Preserves (canon Z) (canon Z) (fderiv ℝ (g z.1) z.2))
    (hi : ∀ᶠ b in 𝓝 p, (adj (d b)).IsInvertible)
    (hs : ∀ᶠ z : P × Z in 𝓝 (p, 0), g z.1 (z.2, 0) = (d z.1 z.2, 0))
    (hu : ∀ᶠ z : P × Z in 𝓝 (p, 0), g z.1 (0, z.2) = (0, (adj (d z.1)).inverse z.2)) :
    ∃ m : P → Step Z, Step.Regular m p r ∧
      (∀ b, (m b).d = d b) ∧ (∀ b, (m b).e = adj (d b)) ∧
      ∀ᶠ z : P × Y in 𝓝 (p, 0), (m z.1).Rel z.2 (g z.1 z.2) := by
  have ce : ContDiffAt ℝ ω (fun b => adj (d b)) p := contDiff_adj.contDiffAt.comp _ cd
  have dh := (sliced_diff cg).and hg
  have tp := @continuousAt_fst P Z _ _ (p, 0)
  have tz := @continuousAt_snd P Z _ _ (p, 0)
  have t₀ : Tendsto (fun _ : P × Z => (0 : Z)) (𝓝 (p, 0)) (𝓝 0) := tendsto_const_nhds
  obtain ⟨B, cB, hB⟩ := cubic (p := p) (fun b s u => (g b (s, u)).1 - d b s)
    (by cd [cg, cd])
    (hs.mono fun z hz => by rw [hz]; exact sub_self _)
    (by
      filter_upwards [sliced_ev hu, tp.eventually hi,
        (tp.prodMk_nhds (t₀.prodMk_nhds tz)).eventually dh] with z hz hi' dg
      refine ⟨?_, alongUnstable dg.1 dg.2 hz hi'⟩
      rw [hz.self_of_nhds, map_zero, sub_zero])
  obtain ⟨C, cC, hC⟩ := cubic (p := p) (fun b u s => u - adj (d b) (g b (s, u)).2)
    (by cd [ce, cg]; all_goals rfl)
    (by
      filter_upwards [hu, tp.eventually hi] with z hz hi'
      rw [hz, hi'.self_apply_inverse, sub_self])
    (by
      filter_upwards [sliced_ev hs,
        (tp.prodMk_nhds (tz.prodMk_nhds t₀)).eventually dh] with z hz dg
      refine ⟨?_, alongStable dg.1 dg.2 hz⟩
      rw [hz.self_of_nhds, map_zero, sub_self])
  refine ⟨fun b => ⟨d b, adj (d b), B b, fun x => C b (x.2, x.1)⟩,
    ⟨cd, ce, cB, ?_, hr, hr', hd, (norm_adj _).trans_le hd⟩, fun _ => rfl, fun _ => rfl, ?_⟩
  · dsimp only
    cd [cC]
    all_goals rfl
  have swap : Tendsto (fun z : P × Y => (z.1, z.2.2, z.2.1)) (𝓝 (p, 0)) (𝓝 (p, 0)) :=
    continuousAt_fst.prodMk (continuousAt_snd.snd.prodMk continuousAt_snd.fst)
  filter_upwards [hB, swap.eventually hC] with z a b
  constructor
  · dsimp only [Step.rs]; rw [a, add_sub_cancel]
  · dsimp only [Step.ru]; rw [b, add_sub_cancel]

namespace Chart

variable {S : Saddle P Z} {w u : P → Z × Z → Z × Z}
variable (h : Chart S w u)
include h

theorem tendsto_w : Tendsto (Function.uncurry w) (𝓝 (S.p0, 0)) (𝓝 (S.o S.p0)) := by
  rw [← h.center.self_of_nhds.1]
  exact h.smooth_w.continuousAt

theorem tendsto_u : Tendsto (Function.uncurry u) (𝓝 (S.p0, S.o S.p0)) (𝓝 0) := by
  have e : u S.p0 (S.o S.p0) = 0 := by
    rw [← h.center.self_of_nhds.1]
    exact h.uw.self_of_nhds
  rw [← e]
  exact h.smooth_u.continuousAt

theorem normal [FiniteDimensional ℝ Z] :
    ∃ m, Normal S w u m := by
  let g b x := u b (S.f b (w b x))
  have cf := h.family.smooth (S.o S.p0)
  have cfw : ContDiffAt ℝ ω (fun z : P × Y => S.f z.1 (w z.1 z.2)) (S.p0, 0) := by
    cd [cf, h.smooth_w]
    exact Prod.ext rfl h.center.self_of_nhds.1
  have f0 : S.f S.p0 (w S.p0 0) = S.o S.p0 := by
    rw [h.center.self_of_nhds.1, h.frame.self_of_nhds.fixed]
  have cg : ContDiffAt ℝ ω (Function.uncurry g) (S.p0, 0) := by
    exact ccomp (f := fun z : P × Y => (z.1, S.f z.1 (w z.1 z.2))) h.smooth_u
      (contDiffAt_fst.prodMk cfw) (Prod.ext rfl f0)
  have t : Tendsto (fun z : P × Y => (z.1, S.f z.1 (w z.1 z.2)))
      (𝓝 (S.p0, 0)) (𝓝 (S.p0, S.o S.p0)) := by
    rw [← f0]
    exact continuousAt_fst.prodMk cfw.continuousAt
  have hg : ∀ᶠ z : P × Y in 𝓝 (S.p0, 0),
      Preserves (canon Z) (canon Z) (fderiv ℝ (g z.1) z.2) := by
    filter_upwards [sliced_diff h.smooth_w, h.can_w, continuousAt_fst.eventually h.family.chart,
      t.eventually (sliced_diff h.smooth_u), t.eventually h.canonical] with z dw pw hf du pu
    change Preserves _ _ (fderiv ℝ (u z.1 ∘ S.f z.1 ∘ w z.1) z.2)
    rw [fderiv_comp (f := S.f z.1 ∘ w z.1) _ du ((hf.differentiable _).comp _ dw),
      fderiv_comp _ (hf.differentiable _) dw]
    have pf := hf.preserves (w z.1 z.2)
    rw [one_smul] at pf
    exact pu.comp (pf.comp pw)
  have hi := invertibleE h.toValid
  have ci := Symp.contDiffAt_inverse (contDiff_adj.contDiffAt.comp _ h.smooth_d) hi.self_of_nhds
  have tp := @continuousAt_fst P Z _ _ (S.p0, 0)
  have tz := @continuousAt_snd P Z _ _ (S.p0, 0)
  have tm {d : P → Op Z} (c : ContDiffAt ℝ ω d S.p0) :
      Tendsto (fun z : P × Z => d z.1 z.2) (𝓝 (S.p0, 0)) (𝓝 0) := by
    simpa only [ContinuousAt, Function.comp_apply, map_zero] using
      (c.continuousAt.comp (f := Prod.fst) tp).clm_apply tz
  obtain ⟨m, hm, hd, he, hr⟩ := makeStep h.pos h.lt (norm_d h.toValid) h.smooth_d cg hg hi
    (by
      have t' := tp.prodMk_nhds ((tm h.smooth_d).prodMk_nhds (tendsto_const_nhds (x := (0 : Z))))
      filter_upwards [h.linear false, t'.eventually h.uw] with z e e'
      dsimp only [axis, either, blockD] at e
      unfold g; rw [e]; exact e')
    (by
      have t' := tp.prodMk_nhds ((tendsto_const_nhds (x := (0 : Z))).prodMk_nhds (tm ci))
      filter_upwards [(tp.prodMk_nhds (tm ci)).eventually (h.linear true),
        tp.eventually hi, t'.eventually h.uw] with z e hi' e'
      dsimp only [axis, either, blockD, Function.comp_apply] at e
      rw [hi'.self_apply_inverse] at e
      unfold g; rw [← e, Equiv.apply_symm_apply]; exact e')
  refine ⟨m, hm, hd, he, ?_, ?_⟩
  · filter_upwards [h.wu, (continuousAt_fst.prodMk_nhds h.tendsto_u).eventually hr]
      with z hz hr'
    dsimp only [g, Function.uncurry] at hr'
    rwa [hz] at hr'
  · filter_upwards [t.eventually h.wu, continuousAt_fst.eventually hi, hr]
      with z hz hi' hr' y hy
    rw [hy.unique hr' (by rw [he]; exact hi')]
    exact hz.symm

end Chart

end

/-!
## The dwell in saddle coordinates

Solve the mixed step recurrence with prescribed stable input and unstable
output, estimating the two transmissions up to sharp error.

Write unknowns as (s, u) = (a S, b U) with a = q^i, b = q^j, i+j=n.
Then δ = ab = q^n appears as a factor of both nonlinearities (after
scaling). Solve on the entire corner (all diagonals at once) treating
δ as an independent scalar parameter! This remains an analytic
contractive problem as in the axis linearization. At δ=0 we get the
linear solution, so subtracting the linear solution gains another q^n.

This approach gives differentiated estimates using analyticity of the
solution to the implicit function problem, instead of doing the whole
construction over complex spaces then invoking Cauchy estimates.

Also give the local uniqueness and ray criterion by unweighted
contraction estimates.
-/

section

namespace Step

open Corner

local notation "X" => E × E

/-- Boundary data of a dwell of length n, within radius R. -/
def Span (m : Step E) (R : ℝ) (n : ℕ) (x y : X) : Prop :=
  ∃ z : ℕ → X, z 0 = (x.1, y.1) ∧ z n = (y.2, x.2) ∧
    (∀ i ≤ n, ‖z i‖ < R) ∧ ∀ i < n, m.Rel (z i) (z (i+1))

section
variable {r q R : ℝ} {m : P → Step E}

private def scale (a b : ℝ) (x : X) : X := (a • x.1, b • x.2)

/-- Scaled step, current weights a, b; next weights aq, b/q. -/
private def G (m : Step E) (q δ a b : ℝ) (z : X × X) : X :=
  (q⁻¹ • (m.d z.1.1 + δ • m.B (scale a b z.1) z.1.2 z.1.1 z.1.1),
   q⁻¹ • m.e z.2.2 + δ • m.C (scale a b z.1) z.1.1 z.1.2 z.1.2)

private theorem rel_scale {m : Step E} {x y : X} {a b : ℝ} (hq : 0 < q)
    (h : G m q (a * (b * q)) a (b * q) (x, y) = (y.1, x.2)) :
    m.Rel (scale a (b*q) x) (scale (a*q) b y) := by
  dsimp only [G, scale] at h
  constructor
  · unfold rs scale; vector [hq, h]
  · unfold ru scale; vector [hq, h]

private def Gfamily (m : P → Step E) (q : ℝ) (v : (P × ℝ) × ℝ × ℝ) :=
  G (m v.1.1) q v.1.2 v.2.1 v.2.2

private theorem smoothG (h : Regular m p r) (q δ a b : ℝ) :
    ContDiffAt ℝ ω (Function.uncurry (Gfamily m q)) (((p, δ), a, b), 0) := by
  unfold Gfamily G scale
  cd [h.cB, h.cC, h.cd, h.ce]
  all_goals simp

private theorem zeroG (m : Step E) (q δ a b : ℝ) : G m q δ a b 0 = 0 := by
  simp [G]

private theorem normG (h : Regular m p r) (hq : r < q) (δ a b : ℝ) :
    ‖fderiv ℝ (G (m p) q δ a b) 0‖ < 1 := by
  have rp := h.pos
  refine lt_of_le_of_lt ((fderiv ..).opNorm_le_bound (show 0 ≤ r/q by est [rp, hq]) ?_)
    (by est [rp, hq])
  intro z
  have e : fderiv ℝ (G (m p) q δ a b) 0 z =
      (q⁻¹ • (m p).d z.1.1, q⁻¹ • (m p).e z.2.2) := by
    unfold G scale
    fd [h.cB, h.cC]
    all_goals simp
  rw [e, Prod.norm_def]
  dsimp only
  have hx : ‖z.1.1‖ ≤ ‖z‖ := (norm_fst_le _).trans (norm_fst_le _)
  have hy : ‖z.2.2‖ ≤ ‖z‖ := (norm_snd_le _).trans (norm_snd_le _)
  exact max_le
    (by est [hx, hq, rp, h.norm_d, (m p).d.le_opNorm z.1.1])
    (by est [hy, hq, rp, h.norm_e, (m p).e.le_opNorm z.2.2])

private structure Solved (m : Step E) (q δ : ℝ) (x : X) (R : ℝ) (z : C(K, X)) : Prop where
  boundary : Boundary z x
  small : ‖z‖ < R
  step (i j : ℕ) :
    G m q δ (q^i) (q^(j+1)) (z (i, ↑(j+1)), z (↑(i+1), j)) =
      ((z (↑(i+1), j)).1, (z (i, ↑(j+1))).2)

private theorem solve [CompleteSpace P] [CompleteSpace E]
    (h : Regular m p r) (hq : r < q) (hq' : q < 1) (hR : 0 < R) :
    ∃ f : (P × X) × ℝ → C(K, X),
      ContDiffAt ℝ ω f ((p, 0), 0) ∧ ∀ᶠ v in 𝓝 ((p, 0), 0),
        Solved (m v.1.1) q v.2 v.1.2 R (f v) := by
  have cq := continuous_decay (show ‖q‖ < 1 by est [hq, hq', h.pos])
  obtain ⟨w, cw, ew⟩ := Axis.fixedInput (P := P × ℝ)
    (fun i => (decay q i.1, decay q i.2 * q))
    ((cq.comp continuous_fst).prodMk ((cq.comp continuous_snd).mul continuous_const))
  obtain ⟨s, hs, sR, g, hg⟩ := exists_sol_local (G := Gfamily m q) (p₀ := (p, 0)) le_top
    (.of_forall fun _ => cw.contDiffAt)
    (fun a => by rw [ew]; exact (smoothG h ..).eventually (by simp))
    (fun a => by rw [ew]; exact zeroG ..)
    (fun a => by rw [ew]; exact normG h hq ..) hR
  have nz : ‖(0 : X)‖ < s := by simpa
  refine ⟨fun v => g ((v.1.1, v.2), v.1.2), ?_, ?_⟩
  · cd [(hg.self_of_nhds _ nz).1]
  filter_upwards [(continuousAt_fst.fst.prodMk continuousAt_snd).eventually hg,
    continuousAt_fst.snd.norm.eventually_lt_const nz] with v hv hv'
  have sol := (hv _ hv').2
  refine ⟨sol.boundary, sol.norm_lt.trans sR, fun i j => ?_⟩
  simpa only [ew, Gfamily, decay_nat, pow_succ, Nat.cast_add, Nat.cast_one] using sol.step i j

private def ends (n : ℕ) (z : C(K, X)) : X := ((z (0, n)).2, (z (n, 0)).1)

def leading (m : Step E) (n : ℕ) (x : X) :=
  ((m.e ^ n) x.2, (m.d ^ n) x.1)

private theorem linear_end {m : Step E} {z : C(K, X)} {x : X}
    (h : Solved m q 0 x R z) (hq : 0 < q) (n : ℕ) :
    q^n • ends n z = m.leading n x := by
  have hs (i j : ℕ) : q^i • (z (i, j)).1 = (m.d ^ i) x.1 := by
    induction i generalizing j with
    | zero =>
      rw [pow_zero, pow_zero, Nat.cast_zero, one_smul, h.boundary.fst]; rfl
    | succ i ih =>
      have hh := h.step i j
      simp only [G, zero_smul, add_zero] at hh
      rw [pow_succ' q, pow_succ' m.d, mul_apply_eq_comp, ← ih (j+1)]
      vector [hh, hq]
  have hu (i j : ℕ) : q^j • (z (i, j)).2 = (m.e ^ j) x.2 := by
    induction j generalizing i with
    | zero =>
      rw [pow_zero, pow_zero, Nat.cast_zero, one_smul, h.boundary.snd]; rfl
    | succ j ih =>
      have hh := h.step i j
      simp only [G, zero_smul, add_zero] at hh
      rw [pow_succ' q, pow_succ' m.e, mul_apply_eq_comp, ← ih (i+1)]
      vector [hh, hq]
  exact Prod.ext (hu 0 n) (hs n 0)

private theorem solved_span {m : Step E} {z : C(K, X)} {x : X} {n : ℕ}
    (h : Solved m q (q^n) x R z) (hq : 0 < q) (hq' : q < 1) :
    m.Span R n x (q^n • ends n z) := by
  refine ⟨fun i => scale (q^i) (q^(n-i)) (z (i, ↑(n-i))), ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · rw [scale, Nat.sub_zero, pow_zero, one_smul, Nat.cast_zero, h.boundary.fst]; rfl
  · rw [scale, Nat.sub_self, pow_zero, one_smul, Nat.cast_zero, h.boundary.snd]; rfl
  · intro i _
    have hz := mk_norm_lt.mp ((z.norm_coe_le_norm (i, ↑(n-i))).trans_lt h.small)
    have hw (i : ℕ) : ‖q^i‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (by est [hq, hq'])
    unfold scale
    have hr (i : ℕ) {u : E} (h : ‖u‖ < R) : ‖q^i • u‖ < R :=
      lt_of_le_of_lt (by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg u) (hw i)) h
    exact mk_norm_lt.mpr ⟨hr i hz.1, hr _ hz.2⟩
  · intro i hi
    let j := n-(i+1)
    have hj : j+1 = n-i := by dsimp [j]; omega
    have hh := h.step i j
    have he : q^i * q^(j+1) = q^n := by rw [← pow_add, show i+(j+1)=n by omega]
    rw [← he, pow_succ] at hh
    rw [← hj, pow_succ, pow_succ]
    exact rel_scale hq hh

private theorem errConv [FiniteDimensional ℝ P]
    {g : P × ℝ → C(K, X)} (cg : ContDiffAt ℝ ω g (p, 0))
    {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    CConv ω atTop p (fun n v => a n • ends n (g (v, b n))) (fun _ => 0) := by
  have t := ENat.tendsto_natCast_nhds_top
  have t0 : Tendsto (fun _ : ℕ => (0 : ℕ∞)) atTop (𝓝 0) := tendsto_const_nhds
  have cg' := cg.eventually (by simp)
  have ce := (cConv_eval cg' (t0.prodMk_nhds t)).snd.prodMk
    (cConv_eval cg' (t.prodMk_nhds t0)).fst
  have h := (cConv_const ha).smul
    (((cConv_id (x := p)).prodMk (cConv_const hb)).post ce)
  simp only [zero_smul] at h
  exact h

private theorem ends_eq {t : ℝ} {x y z : C(K, X)} (h : t • z = x - y) (n : ℕ) :
    t • ends n z = ends n x - ends n y :=
  Prod.ext (congrArg (fun z : C(K, X) => (z (0, n)).2) h)
    (congrArg (fun z : C(K, X) => (z (n, 0)).1) h)

/-- Local dwell existence with sharp differentiated error. -/
theorem Regular.dwell [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (h : Regular m p r) (hR : 0 < R) {c : ℝ} (hc : r < c) (hc' : c < 1) :
    ∃ y : ℕ → P → X → X,
      (∀ᶠ z : ℕ × P × X in atTop ×ˢ 𝓝 (p, 0),
        (m z.2.1).Span R z.1 z.2.2 (y z.1 z.2.1 z.2.2)) ∧
      CConv ω atTop (p, 0)
        (fun n v => ((c^n)^2)⁻¹ • (y n v.1 v.2 - (m v.1).leading n v.2)) (fun _ => 0) := by
  let := FiniteDimensional.complete ℝ P
  let := FiniteDimensional.complete ℝ E
  obtain ⟨q, hq, hqc⟩ := exists_between hc
  have qp := h.pos.trans hq
  have q1 := hqc.trans hc'
  obtain ⟨f, cf, hf⟩ := solve h hq q1 hR
  have tq := tendsto_pow_atTop_nhds_zero_of_lt_one qp.le q1
  have ta : Tendsto (fun n : ℕ => ((q/c)^n)^2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := q/c)
      (by est [qp, hqc]) (by est [qp, hqc])).pow 2
  have t : Tendsto (fun z : ℕ × P × X => (z.2, q^z.1)) (atTop ×ˢ 𝓝 (p, 0))
      (𝓝 ((p, 0), 0)) := tendsto_snd.prodMk_nhds (tq.comp tendsto_fst)
  refine ⟨fun n b x => q^n • ends n (f ((b, x), q^n)), ?_, ?_⟩
  · exact (t.eventually hf).mono fun _ hz => solved_span hz qp q1
  refine (errConv (ContDiffAt.divLast cf le_top) ta tq).congr ?_ .rfl
  filter_upwards [(tendsto_snd.prodMk_nhds tendsto_const_nhds).eventually hf,
    t.eventually (ContDiffAt.eventually_smul_divLast cf (by simp))] with ⟨n, v⟩ hz he
  rw [← linear_end hz qp, ← smul_sub, ← ends_eq he, div_pow]
  vector

/-! ### Uniqueness and rays -/

def Contractive (m : Step E) (R : ℝ) : Prop :=
  ∃ k, 0 ≤ k ∧ k < 1 ∧ ∀ x y, ‖x‖ < R → ‖y‖ < R →
    ‖G m 1 1 1 1 x - G m 1 1 1 1 y‖ ≤ k * ‖x-y‖

theorem Regular.contractive (h : Regular m p r) :
    ∃ R > 0, ∀ᶠ b in 𝓝 p, (m b).Contractive R := by
  let H b := G (m b) 1 1 1 1
  have c : ContDiffAt ℝ ω (Function.uncurry H) (p, 0) := by
    change ContDiffAt ℝ ω (fun z => Gfamily m 1 ((z.1, 1), 1, 1) z.2) (p, 0)
    cd [smoothG h 1 1 1 1]
  obtain ⟨k, hk, k1⟩ := exists_between (normG h h.lt 1 1 1)
  obtain ⟨R, r0, hr⟩ := uniformBall ((sliced_diff c).and
    ((cont_partial c le_top).norm.eventually_lt_const hk))
  refine ⟨R, r0, hr.mono fun b hb => ⟨k, (norm_nonneg _).trans hk.le, k1, ?_⟩⟩
  intro x y hx hy
  exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2.le)
    (mem_ball_zero_iff.mpr hy) (mem_ball_zero_iff.mpr hx)

end

variable {m : Step E} {R : ℝ}

private theorem Rel.eq {x y : X} (h : m.Rel x y) :
    G m 1 1 1 1 (x, y) = (y.1, x.2) := by
  simp only [G, scale, one_smul, inv_one, Prod.mk.eta]
  exact Prod.ext h.s.symm h.u.symm

theorem Span.mono {n : ℕ} {x y : X} (h : m.Span R n x y) {R' : ℝ} (hR : R ≤ R') :
    m.Span R' n x y := by
  obtain ⟨z, a, b, c, d⟩ := h
  exact ⟨z, a, b, fun i hi => (c i hi).trans_le hR, d⟩

theorem Contractive.unique (h : m.Contractive R)
    {n : ℕ} {x y y' : X} (hs : m.Span R n x y) (hs' : m.Span R n x y') :
    y = y' := by
  obtain ⟨k, k0, k1, hk⟩ := h
  obtain ⟨z, a, b, c, d⟩ := hs
  obtain ⟨z', a', b', c', d'⟩ := hs'
  have hb {i} := Cone.compare k0 k1 (n := n) (i := i)
    (fun i => ‖(z i).1 - (z' i).1‖) (fun i => ‖(z i).2 - (z' i).2‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun i hi => Cone.of_step (d i hi).eq (d' i hi).eq
      (hk _ _ (mk_norm_lt.mpr ⟨c i hi.le, c _ hi⟩)
        (mk_norm_lt.mpr ⟨c' i hi.le, c' _ hi⟩)))
  have he := And.intro (hb (Nat.zero_le n)) (hb le_rfl)
  simp [a, a', b, b', sub_eq_zero] at he
  exact Prod.ext he.1 he.2

private theorem ray {k : ℝ} (k0 : 0 ≤ k) (k1 : k < 1)
    (v : ℕ → ℝ) (hv : ∀ i, v i ≤ k * max (v i) (v (i+1))) (hb : ∀ i, v i < R) :
    v 0 ≤ 0 := by
  have h (i) : v i ≤ ⨆ j, v j :=
    le_ciSup (f := v) ⟨R, forall_mem_range.mpr (fun i => (hb i).le)⟩ i
  have h' : (⨆ j, v j) ≤ k * ⨆ j, v j :=
    ciSup_le fun i => (hv i).trans (mul_le_mul_of_nonneg_left (max_le (h i) (h _)) k0)
  est [h 0, h', k1]

theorem Contractive.forward (h : m.Contractive R) (z : ℕ → X)
    (hb : ∀ i, ‖z i‖ < R) (hs : ∀ i, m.Rel (z i) (z (i+1))) : (z 0).2 = 0 := by
  obtain ⟨k, k0, k1, hk⟩ := h
  have a i := (norm_fst_le _).trans_lt (hb i)
  have b i := (norm_snd_le _).trans_lt (hb i)
  refine norm_le_zero_iff.mp (ray k0 k1 _ ?_ b)
  intro i
  have c i : ‖((z i).1, (0 : E))‖ < R :=
    mk_norm_lt.mpr ⟨a i, by rw [norm_zero]; exact (norm_nonneg _).trans_lt (a i)⟩
  have h := (norm_snd_le _).trans (hk (z i, z (i+1)) (((z i).1, 0), ((z (i+1)).1, 0))
    (mk_norm_lt.mpr ⟨hb _, hb _⟩) (mk_norm_lt.mpr ⟨c _, c _⟩))
  rw [(hs i).eq] at h
  simpa [G, Prod.norm_def] using h

theorem Contractive.backward (h : m.Contractive R) (z : ℕ → X)
    (hb : ∀ i, ‖z i‖ < R) (hs : ∀ i, m.Rel (z (i+1)) (z i)) : (z 0).1 = 0 := by
  obtain ⟨k, k0, k1, hk⟩ := h
  have a i := (norm_snd_le _).trans_lt (hb i)
  have b i := (norm_fst_le _).trans_lt (hb i)
  refine norm_le_zero_iff.mp (ray k0 k1 _ ?_ b)
  intro i
  have c i : ‖((0 : E), (z i).2)‖ < R :=
    mk_norm_lt.mpr ⟨by rw [norm_zero]; exact (norm_nonneg _).trans_lt (a i), a i⟩
  have h := (norm_fst_le _).trans (hk (z (i+1), z i) ((0, (z (i+1)).2), (0, (z i).2))
    (mk_norm_lt.mpr ⟨hb _, hb _⟩) (mk_norm_lt.mpr ⟨c _, c _⟩))
  rw [(hs i).eq] at h
  rw [max_comm]
  simpa [G, Prod.norm_def] using h

end Step

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Local

/-! ## Transfer by chart -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit

namespace Local

open Filter Set Metric
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed Topology

set_option maxSynthPendingDepth 3

variable {P Z : Type}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {S : Saddle P Z} {w u : P → Z × Z → Z × Z}

local notation "X" => Z × Z

/-- Pull local orbits into saddle coordinates. -/
private structure Inward (f : X ≃ X) (u : X → X) (m : Step Z)
    (R : ℝ) (V : Set X) : Prop where
  contractive : m.Contractive R
  small (x) (hx : x ∈ V) : ‖u x‖ < R
  down (x) (hx : x ∈ V) : m.Rel (u x) (u (f x))

private theorem Inward.stable {f : X ≃ X} {u : X → X} {m : Step Z}
    {R : ℝ} {V : Set X} (h : Inward f u m R V) (b : Bool) (x : X)
    (hx : ∀ i : ℕ, (either b f)^[i] x ∈ V) : pr (!b) (u x) = 0 := by
  let z i := u ((either b f)^[i] x)
  have hb i : ‖z i‖ < R := h.small _ (hx i)
  cases b
  · refine h.contractive.forward z hb fun i => ?_
    unfold z
    rw [Function.iterate_succ_apply']
    exact h.down _ (hx i)
  · refine h.contractive.backward z hb fun i => ?_
    have hh := h.down _ (hx (i+1))
    nth_rw 2 [Function.iterate_succ_apply'] at hh
    rw [either, Equiv.apply_symm_apply] at hh
    exact hh

private theorem Inward.span {m : Step Z} {R : ℝ} {V : Set X} {p : P}
    (h : Inward (S.f p) (u p) m R V) {n : ℕ} {x y : X}
    (h₀ : u p (w p (x.1, y.1)) = (x.1, y.1))
    (h₁ : u p (w p (y.2, x.2)) = (y.2, x.2))
    (d : Dwell S w V n p x y) :
    m.Span R n x y := by
  refine ⟨fun i => u p ((S.f p)^[i] (w p (x.1, y.1))), h₀, ?_,
    fun i hi => h.small _ (d.2 i hi), fun i hi => ?_⟩
  all_goals dsimp only
  · rw [d.1, h₁]
  rw [Function.iterate_succ_apply']
  exact h.down _ (d.2 i hi.le)

private theorem lift {m : Step Z} {r R : ℝ} {U : Set X} {p : P}
    (h : ∀ x ∈ ball (0 : X) R, w p x ∈ U ∧
      ∀ y, m.Rel x y → S.f p (w p x) = w p y)
    {n : ℕ} {x y : X} (s : m.Span r n x y) (hr : r ≤ R) :
    Dwell S w U n p x y := by
  obtain ⟨z, h0, hn, hb, hs⟩ := s.mono hr
  have hu i hi := h _ (mem_ball_zero_iff.mpr (hb i hi))
  have he (i) (hi : i ≤ n) : (S.f p)^[i] (w p (x.1, y.1)) = w p (z i) := by
    induction i with
    | zero => rw [h0]; rfl
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      rw [Function.iterate_succ_apply', ih hi']
      exact (hu i hi').2 _ (hs i hi)
  exact ⟨by rw [he n le_rfl, hn], fun i hi => by rw [he i hi]; exact (hu i hi).1⟩

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace Z]

private theorem main [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]
    (h : Chart S w u) : HasLocalChart S w u := by
  obtain ⟨m, hm⟩ := h.normal
  obtain ⟨R, r0, hc⟩ := hm.regular.contractive
  obtain ⟨s, s0, hs⟩ := uniformBall
    ((h.tendsto_u.eventually (ball_mem_nhds _ r0)).and hm.down)
  let V := ball (S.o S.p0) s
  have vn : V ∈ 𝓝 (S.o S.p0) := ball_mem_nhds _ s0
  have hv : ∀ᶠ p in 𝓝 S.p0, Inward (S.f p) (u p) (m p) R V := by
    filter_upwards [hc, hs] with p hc' hs'
    exact ⟨hc', fun x hx => mem_ball_zero_iff.mp (hs' x hx).1, fun x hx => (hs' x hx).2⟩
  refine ⟨⟨h.smooth_w, h.smooth_u, h.center, h.wu, h.uw, h.canonical, h.linear,
    fun b => ⟨V, vn, (continuousAt_fst.eventually hv).mono fun z hz => hz.stable b z.2⟩⟩, ?_⟩
  intro U hU c hc hc'
  obtain ⟨r, rp, hu⟩ := uniformBall ((h.tendsto_w.eventually hU).and hm.up)
  obtain ⟨y, hy, ey⟩ := hm.regular.dwell (lt_min rp r0) hc hc'
  refine ⟨y, ?_, ⟨V, vn, ?_⟩, ?_⟩
  · have t : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 (S.p0, (0 : X)))
        (𝓝 (S.p0, 0)) := tendsto_snd
    filter_upwards [hy, t.fst_nhds.eventually hu] with z hz hz'
    exact lift hz' hz (min_le_left ..)
  · have t : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 (S.p0, (0 : X), (0 : X)))
        (𝓝 (S.p0, 0, 0)) := tendsto_snd
    have tp := t.fst_nhds
    have tx := t.snd_nhds.fst_nhds
    have ty := t.snd_nhds.snd_nhds
    filter_upwards [tp.eventually hv,
      (tp.prodMk_nhds (tx.fst_nhds.prodMk_nhds ty.fst_nhds)).eventually h.uw,
      (tp.prodMk_nhds (ty.snd_nhds.prodMk_nhds tx.snd_nhds)).eventually h.uw,
      (tendsto_fst.prodMk (tp.prodMk_nhds tx)).eventually hy]
      with z hz hx hxy hy' d
    exact hz.contractive.unique (hz.span hx hxy d) (hy'.mono (min_le_right ..))
  · simpa only [Step.leading, hm.d, hm.e, linearDwell, adj_pow] using ey

end Local

public theorem localDwell : LocalDwell where
  toFrameExtension := Local.frameExtension
  chart h := by
    obtain ⟨w, u, c⟩ := Local.chartExists h
    exact ⟨w, u, Local.main c⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit
