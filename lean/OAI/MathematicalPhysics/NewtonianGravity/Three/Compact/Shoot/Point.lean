module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shooting
import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Step
import OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Form
import OAI.MathematicalPhysics.NewtonianGravity.Three.Dim.PassComposition
import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.TideEstimate
import OAI.MathematicalPhysics.NewtonianGravity.TidePass
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegPass
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic

/-!
# Pointwise geometry of shooting a slot

* At the isolated references: `pointAPI` gives the geometric input to
  estimating the block Newton solves.
* Under hypotheses that the solve works locally: `Germ.slotAt` gives the
  slot properties, including genuine passages and the synthetic
  symplectic insertion.
* Symmetry: the construction is equivariant on its domain
  (`Valid.equivariant`).

See the module `Shooting` for the construction.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shoot

open Triple Two Final Filter Symp
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord
set_option maxSynthPendingDepth 3

variable {D : Dim}

/-- At zero-field reference points, the step Jacobian has the pairing structure
used by the analytic estimates. -/
public structure PointAPI : Prop where
  dim (D : Dim) : Module.finrank ℝ (Block.Inner (Spinor D.d) D.Z) =
    Module.finrank ℝ (Triple.Pt D.d)
  sound {D : Dim} {I : D.Idx} {t : Track D.d} {cost a}
    (h : Nominal I t cost a) {j} (hj : j < t.steps.count) :
    Block.Sound (Symp.canon _) (pairsForm D.d) (Triple.form D.d)
      (fullScale I t.src.prim a) ((prob I t).jac j a)
  nominal {D : Dim} {I : D.Idx} {t : Track D.d} {cost a}
    (h : Nominal I t cost a) : (prob I t).Nominal a

-- Memoized typeclass paths for recurring spaces.
namespace PointCache
public scoped instance (D : Dim) : FastBox D.Inputs := inferInstance
public scoped instance (D : Dim) : FastBox D.Box := inferInstance
public scoped instance (D : Dim) : FastBox D.Args := inferInstance
public scoped instance (D : Dim) : FastBox (Step D) := inferInstance
public scoped instance (D : Dim) : FastBox D.TS := inferInstance
end PointCache

open scoped PointCache

attribute [local irreducible] fullForm

/-!
## The shooting Jacobian

Here we derive the pairing structure required to invert the block Jacobian.
At zero fields the mesh states are joined by isolated passages, even if we
vary the input a little (energy and box). So differentiating the residual
`mesh_next - finish` w.r.t. the step variables is the same as differentiating
`finish`, but with two changes: vary its input rather than that of the
next mesh state, and **negate** the time correction. Now this finish is
reached by an isolated passage **from the source anchor**, letting us
read off the pairings directly from the section form on the shell there,
together with a clock term (differential of the total duration wedged with
energy). All passages here concern only the internal variables; the sticking
variables are simply copied.
-/

section Jacobian

-- Convenience form of `pull_passOrd`, also used on the solved shots.
private theorem pair_dx {ι Z : Type} [Fintype ι] {d : ℕ}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {R : RegSys ι d Z} (hR : R.Valid) {Ω : Bil Z} (hΩ : R.Compatible Ω)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {x u v : A}
    {f g : A → Z} {T : A → ℝ} (hp : ∀ᶠ b in 𝓝 x, R.PassOrd (f b) (g b) (T b))
    {fu fv gu gv : Z}
    (hfu : Dx x u f fu) (hfv : Dx x v f fv)
    (hgu : Dx x u g gu) (hgv : Dx x v g gv)
    {tu tv eu ev : ℝ}
    (htu : Dx x u T tu) (htv : Dx x v T tv)
    (heu : Dx x u (fun b => R.H (f b)) eu) (hev : Dx x v (fun b => R.H (f b)) ev) :
    Ω gu gv = Ω fu fv + (tu * ev - tv * eu) := by
  have h := hR.pull_passOrd hΩ hfu.diff hgu.diff htu.diff hp
  have e := DFunLike.congr_fun (DFunLike.congr_fun h u) v
  rwa [add_apply, add_apply, pull_apply, pull_apply,
    wedge1_apply, hfu.eq, hfv.eq, hgu.eq, hgv.eq, htu.eq, htv.eq, heu.eq, hev.eq] at e

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem clm_signed (L : E × ℝ →L[ℝ] F) (u : E) (r : ℝ) :
    L (u, -r) = L (u, 0) - L (0, r) := by
  rw [← ContinuousLinearMap.map_sub, Prod.mk_sub_mk, sub_zero, zero_sub]

variable (A : Bil E) (B : Bil F) (u v : E × F)

private theorem drop_right :
    prodForm A ((0 : ℝ) • B) u v = A u.1 v.1 := by
  change A u.1 v.1 + 0 * B u.2 v.2 = _
  rw [zero_mul, add_zero]

private theorem drop_left :
    prodForm ((0 : ℝ) • A) B u v = B u.2 v.2 := by
  change 0 * A u.1 v.1 + B u.2 v.2 = _
  rw [zero_mul, zero_add]

end

variable {I : D.Idx} {t : Track D.d} {a : D.Args} {cost : ℝ} {j : ℕ}

private def elapsed (I : D.Idx) (t : Track D.d) (j : ℕ) (a : D.Args) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), dur I t i a

namespace Chart

variable (c : Chart I t cost a)
include c

private theorem ana_elapsed (hj : j < t.steps.count) :
    AnalyticAt ℝ (elapsed I t j) a :=
  Finset.analyticAt_fun_sum _ fun i hi =>
    c.ana_dur i ((Finset.mem_range.mp hi).trans_le hj)

private theorem finish_prefix (hj : j < t.steps.count) {τ} (hf : Flows I t a j τ)
    (hd : a.1.delta = 0) :
    (innerSys I a.1).PassOrd (anchored I t.src a).1 (finish I t j a τ).1.1
      (elapsed I t j a + τ) := by
  rw [← mesh_src, elapsed, Finset.sum_range_succ, add_assoc]
  have append (n : ℕ) (hn : n ≤ t.steps.count) {x τ}
      (hp : (innerSys I a.1).PassOrd (mesh I t n a).1 x τ) :
      (innerSys I a.1).PassOrd (mesh I t 0 a).1 x
        ((∑ i ∈ Finset.range n, dur I t i a) + τ) := by
    induction n generalizing τ with
    | zero => rw [Finset.sum_range_zero, zero_add]; exact hp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact ih (Nat.le_of_succ_le hn) ((c.step_inner hn hd).trans hp c.tidal.base)
  exact append j hj.le (c.finish_inner hf hd)

private theorem finish_ext (hj : j < t.steps.count) {τ} (hf : Flows I t a j τ)
    (hd : a.1.delta = 0) (hl : a.1.lam = 0) :
    (finish I t j a τ).1.2 = a.2.1.1 := by
  rw [← (c.finish_outer hf hd).2, hl, zero_mul, VF.flow_zero, c.mesh_zero hj.le hd hl]

private theorem start_energy (H : EpochCut.API D.d)
    (hd : a.1.delta = 0) (hl : a.1.lam = 0) :
    (innerSys I a.1).H (anchored I t.src a).1 =
      a.1.e - I.Ho (a.1.w.mass I) a.1.lam a.2.1.1 := by
  have h0 := c.mesh_zero (Nat.zero_le _) hd hl
  rw [mesh_src] at h0
  rw [eq_sub_iff_add_eq, ← anchored_energy H c.src 0, c.tidal.H]
  simp only [extend, hd, h0, zero_mul, add_zero]

end Chart

private theorem dx_shift (a : D.Args) (u : Step D) : Dx 0 u (shift a) (inc D u) :=
  ((Dx.clm 0 u (inc D)).const_add a).congr_of_eventuallyEq
    (Eventually.of_forall (shift_eq a))

private theorem dx_dt (u : Step D) : Dx 0 u dt (dt u) :=
  (Dx.id 0 u).fst.fst.fst.snd

private theorem neg_dt_zero : -dt (0 : Step D) = 0 := neg_zero

private theorem dx_reverse (a : D.Args) (u : Step D) :
    Dx 0 u (fun x => (shift a x, -dt x)) (inc D u, -dt u) :=
  (dx_shift a u).prodMk (dx_dt u).neg

namespace Nominal

variable (h : Nominal I t cost a)
include h

private theorem nearby_reverse (hj : j < t.steps.count) :
    ∀ᶠ x in 𝓝 0, Chart I t cost (shift a x) ∧ Flows I t (shift a x) j (-dt x) := by
  have ht := (dx_reverse a 0).diff.continuousAt.tendsto
  rw [shift_zero, neg_dt_zero] at ht
  exact (h.nearby.mono fun _ hx => hx.start).and (ht.eventually (h.regular hj).2)

-- The step Jacobian differentiates the last state of this passage.
private theorem dx_finish (hj : j < t.steps.count) (u : Step D) :
    Dx 0 u (fun x => (finish I t j (shift a x) (-dt x)).1)
      ((prob I t).jac j a u) := by
  let f := fun p : D.Args × ℝ => (finish I t j p.1 p.2).1
  have hf : AnalyticAt ℝ f (a, 0) := AnalyticAt.ngFst (h.regular hj).1
  have d1 := ((dx_shift a u).prodMk (Dx.const 0 u (0 : ℝ))).via hf
    (Prod.ext (shift_zero a) rfl)
  have d2 := ((Dx.const 0 u a).prodMk (dx_dt u)).via hf rfl
  have d := (d1.sub d2).congr_of_eventuallyEq (g := (prob I t).residual j a)
    (h.nearby.mono fun _ hx => congrArg (· - _) (hx.start.finish_mesh hj
      (hx.flows_zero hj) h.delta).symm)
  refine ((dx_reverse a u).via hf (Prod.ext (shift_zero a) neg_dt_zero)).congr ?_
  exact (clm_signed _ _ _).trans d.eq.symm

private theorem exterior (hj : j < t.steps.count) (u : Step D) :
    ((prob I t).jac j a u).2 = u.2 := by
  have d := (h.dx_finish hj u).snd.congr_of_eventuallyEq
    (g := fun x => (shift a x).2.1.1) ((h.nearby_reverse hj).mono fun _ hx =>
      (hx.1.finish_ext hj hx.2 h.delta h.lam).symm)
  exact d.eq.symm.trans (dx_shift a u).snd.fst.fst.eq

end Nominal

private abbrev Horiz (D : Dim) := Block.Inner (Spinor D.d) D.Z

private abbrev launch (a : D.Args) (u : Horiz D) : D.Args := shift a (u, 0)

private theorem dx_in (u : Horiz D) :
    Dx 0 u (fun x => ((x, 0) : Step D)) (u, 0) :=
  (Dx.id 0 u).prodMk (Dx.const 0 u 0)

private theorem pull_in {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Step D → Z} {y} {u : Horiz D} (h : Dx 0 (u, 0) f y) :
    Dx 0 u (fun x => f (x, 0)) y :=
  Dx.comp (f := fun x => (x, 0)) (x := 0) h (dx_in u)

private theorem ev_in {p : Step D → Prop} (h : ∀ᶠ x in 𝓝 0, p x) :
    ∀ᶠ x in 𝓝 0, p (x, 0) :=
  (dx_in (0 : Horiz D)).diff.continuousAt.eventually h

private theorem dx_launch (a : D.Args) (u : Horiz D) :
    Dx 0 u (launch a) (inc D (u, 0)) :=
  pull_in (dx_shift a (u, 0))

private theorem launch_zero (a : D.Args) : launch a 0 = a := shift_zero a

private theorem launch_ext (a : D.Args) (x : Horiz D) :
    (launch a x).2.1.1 = a.2.1.1 := add_zero _

private abbrev initial (I : D.Idx) (t : Track D.d) (a : D.Args) (x : Horiz D) :=
  (anchored I t.src (launch a x)).1

private def tangent (I : D.Idx) (t : Track D.d) (a : D.Args) (u : Horiz D) :=
  (fderiv ℝ (anchored I t.src) a (inc D (u, 0))).1

private def tick (I : D.Idx) (t : Track D.d) (j : ℕ) (a : D.Args) (u : Horiz D) :=
  fderiv ℝ (elapsed I t j) a (inc D (u, 0)) + -dt (u, 0)

namespace Nominal

variable (H : EpochCut.API D.d) (h : Nominal I t cost a)
include H h

private theorem dx_energy (u : Horiz D) :
    Dx 0 u (fun x => (innerSys I a.1).H (initial I t a x)) u.1.1.1 := by
  let k := I.Ho (a.1.w.mass I) a.1.lam a.2.1.1
  have d := (dx_launch a u).fst.snd.snd.sub_const k
  refine d.congr_of_eventuallyEq ((ev_in h.nearby).mono fun x hx => ?_)
  have c : Chart I t cost (launch a x) := hx.start
  have e := c.start_energy H h.delta h.lam
  rw [launch_ext] at e
  exact e

private theorem pair (hj : j < t.steps.count) (u v : Horiz D) :
    form D.d ((prob I t).jac j a (u, 0)).1 ((prob I t).jac j a (v, 0)).1 =
      form D.d (tangent I t a u) (tangent I t a v) +
        (tick I t j a u * v.1.1.1 - tick I t j a v * u.1.1.1) := by
  have hf (x) : Dx 0 x (initial I t a) (tangent I t a x) :=
    ((dx_launch a x).via (anchored_analytic h.chart.src) (launch_zero a)).fst
  have hg (x) := (pull_in (h.dx_finish hj (x, 0))).fst
  have ht (x) := ((dx_launch a x).via (h.chart.ana_elapsed hj) (launch_zero a)).add
    (pull_in (dx_dt (x, 0))).neg
  have hc : (innerSys I a.1).Compatible (form D.d) := Split.B.compatible _ _
  refine pair_dx h.chart.tidal.base hc ?_ (hf u) (hf v) (hg u) (hg v)
    (ht u) (ht v) (h.dx_energy H u) (h.dx_energy H v)
  exact (ev_in (h.nearby_reverse hj)).mono fun _ hx => hx.1.finish_prefix hj hx.2 h.delta

private theorem pair_vertical (hj : j < t.steps.count) (u : Horiz D) (r : ℝ) :
    form D.d ((prob I t).jac j a (u, 0)).1 ((prob I t).jac j a (Block.vertical r, 0)).1 =
      u.1.1.1 * r := by
  let e : Horiz D := Block.vertical r
  have h0 : inc D (e, 0) = 0 := rfl
  have ht : tick I t j a e = -r := by rw [tick, h0, ContinuousLinearMap.map_zero, zero_add]; rfl
  have hv : tangent I t a e = 0 := by rw [tangent, h0, ContinuousLinearMap.map_zero]; rfl
  rw [h.pair H hj u e, ht, hv, ContinuousLinearMap.map_zero, zero_add,
    show e.1.1.1 = 0 from rfl, mul_zero, neg_mul, sub_neg_eq_add, zero_add, mul_comm]

private abbrev coords (u : Horiz D) : D.Box := ((0, u.1.2), u.2)

omit H h in
private theorem inc_sheet {u : Horiz D} (hu : u.1.1.1 = 0) :
    inc D (u, 0) = sheet 0 (0, coords u) :=
  Prod.ext (Prod.ext rfl (Prod.ext rfl hu)) rfl

private theorem pair_shell (hj : j < t.steps.count) (u v : Horiz D)
    (hu : u.1.1.1 = 0) (hv : v.1.1.1 = 0) :
    form D.d ((prob I t).jac j a (u, 0)).1 ((prob I t).jac j a (v, 0)).1 =
      fullForm I t.src.prim a (coords u) (coords v) := by
  have he := anchored_form H h.chart.src (0, coords u) (0, coords v) (fun _ => ⟨rfl, rfl⟩)
  rw [← inc_sheet hu, ← inc_sheet hv, stickForm, h.lam, inv_zero, drop_right] at he
  rw [h.pair H hj, hu, hv, mul_zero, mul_zero, sub_self, add_zero]
  exact he

open ContinuousLinearMap in
private theorem sound (hj : j < t.steps.count) :
    Block.Sound (canon _) (pairsForm D.d) (form D.d)
      (fullScale I t.src.prim a) ((prob I t).jac j a) := by
  have hg := h.chart.good
  have hp := h.chart.cmp_ok.reg.source
  refine ⟨(fullScale_pos hg hp).ne', h.exterior hj, h.pair_vertical H hj, ?_⟩
  let k : Spinor D.d →L[ℝ] D.Args :=
    (inr ..).comp ((inl ..).comp (inr ..))
  refine ⟨(fderiv ℝ (fullScale I t.src.prim) a).comp k,
    (Prim.bil t.src.prim.wt (a.loc I).2).comp
      (pairsPC _).toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩
  intro u v hu hv
  refine (h.pair_shell H hj u v hu hv).trans ((fullForm_apply hg hp _ _).trans ?_)
  rw [d_fullScale hg hp (coords u), d_fullScale hg hp (coords v),
    Dim.baseForm, h.lam, inv_zero, drop_left]
  rfl

end Nominal

open Module in
private theorem dim (D : Dim) : finrank ℝ (Horiz D) = finrank ℝ (Pt D.d) := by
  unfold Horiz Block.Inner Spinor Pt Q V Dim.Z Pairs Axis
  simp only [finrank_prod, finrank_euclideanSpace, finrank_pi, Fintype.card_sum,
    Fintype.card_fin, finrank_self]
  have hd := D.hd
  omega

/-- At every nominal point the step residuals have the required block
Jacobians (including the hypotheses of the Picard solver). -/
public theorem pointAPI (H : EpochAPI) : PointAPI where
  dim := dim
  sound h _ hj := h.sound (H.atDim (Dim.hd _)) hj
  nominal {D} _ _ _ _ h :=
    { diff := fun _ hj => (h.analytic_residual hj).differentiableAt
      shifted := fun _ hj => h.shifted hj
      invertible := fun _ hj =>
        ((h.sound (H.atDim D.hd) hj).invert (isSymp_canon _) (pairsForm_isSymp _)
          (isSkew_ofPairing (pairing D.d)) (dim D)).1 }

end Jacobian

/-!
## A solved slot

We concatenate the synthetic passages with the auxiliary momentum, keeping
the extra coordinate δ fixed. Conservation puts the far endpoint at the
right anchor with **the same input energy**, despite the intermediate
shots allowing the energy parameter of the mesh to float. Extended
symplecticity over the concatenated passage gives the insertion formula
(and ordinary section symplecticity); in particular no derivative of
the multiple-shooting solve has to be computed. The same synthetic
passage gives the dipole cancellation directly for G.

At vanishing δ the unperturbed comparison is exact; also at zero fields
we can compute the extreme harmonic from the step interactions.
-/

section SolvedSlot

variable {I : D.Idx} {t : Track D.d} {cost radius rate : ℝ} {a : D.Args} {j : ℕ}

/-! ### Chaining successful shots -/

private structure Arrow (I : D.Idx) (θ : D.Inputs) (cost : ℝ)
    (x y : D.TS) (s bill : ℝ) : Prop where
  pass (p : ℝ) : (sys I θ).PassOrd (extend θ x p) (extend θ y (p - bill)) s
  physical (hp : Slot.Phys θ) :
    D.PaidPass I (θ.w.mass I) θ.lam cost (θ.toPhysical I x) (θ.toPhysical I y) s

namespace Arrow

variable {θ : D.Inputs}

private theorem trans {x y z} {s u b c q r : ℝ}
    (h : Arrow I θ b x y s q) (k : Arrow I θ c y z u r) (hv : (sys I θ).Valid) :
    Arrow I θ (b + c) x z (s + u) (q + r) where
  pass p := by rw [← sub_sub]; exact (h.pass p).trans (k.pass _) hv
  physical hp := (h.physical hp).trans (k.physical hp)

private theorem chain (hv : (sys I θ).Valid) {n} (hn : 0 < n)
    (x : ℕ → D.TS) {s q : ℕ → ℝ}
    (h : ∀ i < n, Arrow I θ cost (x i) (x (i + 1)) (s i) (q i)) :
    Arrow I θ (n * cost) (x 0) (x n)
      (∑ i ∈ Finset.range n, s i) (∑ i ∈ Finset.range n, q i) := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      rw [Nat.cast_one, one_mul, Finset.sum_range_one, Finset.sum_range_one]
      exact h 0 hn
    rw [Nat.cast_succ, add_mul, one_mul, Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih (Nat.pos_of_ne_zero hn0) (fun i hi => h i (Nat.lt_succ_of_lt hi))).trans
      (h n (Nat.lt_succ_self _)) hv

private theorem reset {x y s q e} (h : Arrow I (θ.1, θ.w, e) cost x y s q) :
    Arrow I θ cost x y s q where
  pass := h.pass
  physical hp := h.physical ⟨hp.1, Prod.ext (congrArg Prod.fst hp.2 :) rfl⟩

end Arrow

private theorem Shot.arrow {τ} (h : Shot I t cost a j τ) (hc : Chart I t cost a) :
    Arrow I a.1 cost (mesh I t j a) (finish I t j a τ).1
      (dur I t j a + τ) (fee I t j a τ) where
  pass p := by
    have hp := hc.tidal.translate h.pass p
    rw [hc.tidal.delta_eq h.pass] at hp
    simp only [extend, zero_add] at hp
    rw [fee, sub_neg_eq_add, add_comm p]
    exact hp
  physical := h.physical

private def duration (I : D.Idx) (t : Track D.d) (a : D.Args) : ℝ :=
  travel I t a (solve I t a)

private def out (I : D.Idx) (t : Track D.d) (a : D.Args) : D.Args :=
  (a.1, F I t a)

private theorem along_prob (I : D.Idx) (t : Track D.d) (a : D.Args) (v : Vec D) (j : ℕ) :
    along a v j = a + (prob I t).step (Newton.prefixMap j v) :=
  shift_eq _ _

-- Convenience: avoid costly defeq under the concrete residual.
open Newton in
private theorem residual_zero_at {A S W : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {p : Problem A S W} {r a : A} (h : p.Nominal r)
    {v : Tape S} (hf : p.sweep r a v = v) {j} (hj : j < p.count)
    {y} (hy : y = a + p.step (prefixMap j v)) :
    p.residual j y (v j) = 0 :=
  hy.symm ▸ Problem.residual_zero h hf j hj

namespace Valid

variable (H : EpochAPI) (h : Valid I t cost radius rate a)
include h

private theorem safe_solve : Safe I t cost a (solve I t a) :=
  h.safe _ h.solved.bound

private theorem safe_zero : Safe I t cost a 0 :=
  h.safe _ (h.solved.iter 0)

private theorem start : Chart I t cost a := h.safe_solve.start

private theorem stop : Chart I t cost (last I t a) :=
  h.safe_solve.chart _ le_rfl

include H

private theorem arrow_last :
    Arrow I a.1 (t.steps.count * cost)
      (anchored I t.src a) (anchored I t.dst (cmp I t (last I t a)))
      (duration I t a) (G I t a) := by
  let v := solve I t a
  have hn := (pointAPI H).nominal h.nominal
  have hc := h.start.count
  have hs : anchored I t.src a = mesh I t 0 (along a v 0) := by rw [along_start, mesh_src]
  rw [hs, ← mesh_dst I t _ hc]
  refine Arrow.chain h.start.tidal.valid hc (fun i => mesh I t i (along a v i))
    (s := fun i => dur I t i (along a v i) + dt (v i))
    (q := fun i => fee I t i (along a v i) (dt (v i))) ?_
  intro i hi
  have hr := residual_zero_at hn (v := v) h.solved.fixed hi (along_prob I t a v i)
  have hm : mesh I t (i + 1) (shift (along a v i) (v i)) =
      (finish I t i (along a v i) (dt (v i))).1 := sub_eq_zero.mp hr
  rw [along_succ, hm]
  exact Arrow.reset (e := (along a v i).1.e)
    ((h.safe_solve.shot i hi).arrow (h.safe_solve.chart i hi.le))

private theorem out_eq :
    out I t a = cmp I t (last I t a) := by
  let A := H.atDim D.hd
  have he := ((h.arrow_last H).pass 0).energy h.start.tidal.valid
  have e := (anchored_energy A h.start.src 0).symm.trans
    (he.symm.trans (anchored_energy A h.stop.dst (0 - G I t a)))
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl e)) rfl

private theorem dst :
    out I t a ∈ (anchorCrossing I t.dst).dom := by
  rw [h.out_eq H]
  exact h.stop.dst

private theorem arrow :
    Arrow I a.1 (t.steps.count * cost)
      (anchored I t.src a) (anchored I t.dst (out I t a))
      (duration I t a) (G I t a) := by
  rw [h.out_eq H]
  exact h.arrow_last H

private theorem pass :
    (sys I a.1).PassOrd (extend a.1 (anchored I t.src a) 0)
      (extend a.1 (anchored I t.dst (out I t a)) (-G I t a)) (duration I t a) := by
  have hp := (h.arrow H).pass 0
  rwa [zero_sub] at hp

private theorem physical (hp : Slot.Phys a.1) :
    D.Pass I (a.1.w.mass I) a.1.lam (t.steps.count * cost) t.forward
      ((anchorCrossing I t.src).emb a) ((anchorCrossing I t.dst).emb (out I t a)) :=
  ⟨_, (h.arrow H).physical hp, h.sign⟩

omit H

private theorem solve_zero (hd : a.1.delta = 0) : solve I t a = 0 :=
  Newton.Problem.solve_zero _ (fun _ hj =>
    h.start.residual_zero hj (h.safe_zero.flows_zero hj) hd)

private theorem comparison (hd : a.1.delta = 0) :
    F I t a = fullLift I t.iso t.dst.prim a := by
  rw [F, last, h.solve_zero hd, along_zero]
  rfl

/-! ### Analytic dependence -/

private theorem analytic_along (j : ℕ) :
    AnalyticAt ℝ (fun x => along x (solve I t x) j) a :=
  (analytic_shift D a _).comp_of_eq
    (analyticAt_id.prod (AnalyticAt.ngClm h.analytic (Newton.prefixMap j))) rfl

private theorem analytic_F : AnalyticAt ℝ (F I t) a :=
  AnalyticAt.ngSnd (h.stop.analytic_cmp.comp_of_eq (h.analytic_along _) rfl)

private theorem analytic_duration : AnalyticAt ℝ (duration I t) a := by
  unfold duration travel
  refine Finset.analyticAt_fun_sum _ (fun j hj => ?_)
  have hj := Finset.mem_range.mp hj
  have hd := (h.safe_solve.chart j hj.le).ana_dur j hj
  have hv := AnalyticAt.ngClm h.analytic (Newton.read j)
  exact ((hd.comp_of_eq (h.analytic_along _) rfl).add
    (AnalyticAt.ngSnd (AnalyticAt.ngFst (AnalyticAt.ngFst (AnalyticAt.ngFst hv)))) :)

include H in
private theorem zero (hU : a.1.U = 0) : G I t a = 0 := by
  have e := ((h.start.tidal.passOrd_zero hU).mp (h.pass H)).2.2.2
  have e' : -G I t a = 0 := (congrArg Prod.snd e :)
  exact neg_eq_zero.mp e'

end Valid

/-! We will use analytic dependence of G only under hypotheses of validity
on an open neighborhood. It is convenient to derive this and the dipole
cancellation together from the full passage. -/

private abbrev Data (D : Dim) :=
  StickIdx.TideParams D.Body D.d × ℝ × Extended D

private def input (I : D.Idx) (t : Track D.d) (a : D.Args) : Data D :=
  (parameters I a.1, duration I t a, extend a.1 (anchored I t.src a) 0)

private def response (I : D.Idx) (p : Data D) : ℝ :=
  p.2.2.2.2 - ((I.tideFamily .B D.d p.1).flowOrd p.2.1 p.2.2).2.2

private theorem analytic_response {p : Data D} (hm : p.1.1.Pos) {y}
    (hp : (I.tideFamily .B D.d p.1).PassOrd p.2.2 y p.2.1) :
    AnalyticAt ℝ (response I) p := by
  have f := (I.tide_familyOn .B D.d).analyticAt_flowOrd (a := p.1) hm hp
  have x := analyticAt_snd (𝕜 := ℝ) (p := p)
  exact ((AnalyticAt.ngSnd (AnalyticAt.ngSnd (AnalyticAt.ngSnd x))).sub
    (AnalyticAt.ngSnd (AnalyticAt.ngSnd f)) :)

private theorem dipole_response {p : Data D} (hm : p.1.1.Pos) (hU : p.1.2.2 = 0) {y}
    (hp : (I.tideFamily .B D.d p.1).PassOrd p.2.2 y p.2.1) :
    HasFDerivAt (response I) (0 : Data D →L[ℝ] ℝ) p := by
  rcases p with ⟨⟨m, ε, U⟩, s, x⟩
  change U = 0 at hU
  subst U
  exact (I.tide_dipole .B hm hp :)

/-- Successful shots locally. -/
@[expose] public def Germ (I : D.Idx) (t : Track D.d) (cost radius rate : ℝ)
    (a : D.Args) : Prop := ∀ᶠ x in 𝓝 a, Valid I t cost radius rate x

namespace Germ

variable (H : EpochAPI) (h : Germ I t cost radius rate a)
include h

private theorem valid : Valid I t cost radius rate a :=
  Eventually.self_of_nhds h

private theorem analytic_input : AnalyticAt ℝ (input I t) a := by
  have c := h.valid.start
  have x := analyticAt_fst (𝕜 := ℝ) (p := a)
  have hk := (parameters_nc I c.good.pos).analyticAt.comp_of_eq x rfl
  have he := (anchored_analytic c.src).prod
    ((AnalyticAt.ngSnd (AnalyticAt.ngSnd (AnalyticAt.ngFst x))).prod (analyticAt_const (v := (0 : ℝ))))
  exact (hk.prod (h.valid.analytic_duration.prod he) :)

include H

private theorem response_eq : G I t =ᶠ[𝓝 a] response I ∘ input I t := by
  refine Eventually.mono h fun x hx => ?_
  have e := (hx.pass H).flowOrd hx.start.tidal.valid
  change G I t x = 0 - ((sys I x.1).flowOrd (duration I t x)
    (extend x.1 (anchored I t.src x) 0)).2.2
  rw [e, extend, zero_sub, neg_neg]

private theorem analytic_G : AnalyticAt ℝ (G I t) a :=
  ((analytic_response (p := input I t a) h.valid.start.mass (h.valid.pass H)).comp
    h.analytic_input).congr (h.response_eq H).symm

private theorem d_zero (hU : a.1.U = 0) : fderiv ℝ (G I t) a = 0 := by
  have hd := dipole_response (p := input I t a) (I := I) h.valid.start.mass hU
    (h.valid.pass H)
  exact ((hd.comp a h.analytic_input.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
    (h.response_eq H)).fderiv

end Germ

/-! ### Symplecticity and variation

We pull back on the sheet that allows variation in δ and in the box. -/

private def vectorAt (I : D.Idx) (A : Anchor D.d) (a : D.Args)
    (r : ℝ) (u : D.Box) (p : ℝ) : Extended D :=
  (fderiv ℝ (anchored I A) a (sheet 0 (r, u)), r, p)

private theorem vectorAt_pair (H : EpochAPI) {A : Anchor D.d}
    (ha : a ∈ (anchorCrossing I A).dom) (hl : a.1.lam ≠ 0)
    (r : ℝ) (u v : D.Box) (p q : ℝ) :
    tideForm _ _ a.1.lam (vectorAt I A a r u p) (vectorAt I A a 0 v q) =
      fullForm I A.prim a u v + r * q := by
  rw [tideForm, vectorAt, vectorAt, prodForm_apply]
  refine congrArg₂ (· + ·) (anchored_form (H.atDim D.hd) ha _ _ (fun he => (hl he).elim)) ?_
  rw [canon_real_apply]
  exact (show r * q - 0 * p = _ from by rw [zero_mul, sub_zero])

private def startPhase (I : D.Idx) (t : Track D.d) (x : D.Args) :=
  extend x.1 (anchored I t.src x) 0

private def endPhase (I : D.Idx) (t : Track D.d) (x : D.Args) :=
  extend x.1 (anchored I t.dst (out I t x)) (-G I t x)

namespace Germ

variable (H : EpochAPI) (h : Germ I t cost radius rate a)
include h

private theorem dx_start (r : ℝ) (u : D.Box) :
    Dx (here a) (r, u) (fun z => startPhase I t (sheet a.1 z))
      (vectorAt I t.src a r u 0) := by
  have dv := (dx_sheet a.1 (here a) (r, u)).via (anchored_analytic h.valid.start.src) rfl
  exact (dv.prodMk ((Dx.id _ _).fst.prodMk (Dx.const _ _ (0 : ℝ))) :)

private theorem on_sheet :
    ∀ᶠ z in 𝓝 (here a), Valid I t cost radius rate (sheet a.1 z) :=
  (analytic_sheet a.1 (here a)).continuousAt.eventually h

include H

private theorem dx_energy (u : Sheet D) :
    Dx (here a) u (fun z => (sys I a.1).H (startPhase I t (sheet a.1 z))) 0 :=
  (Dx.const _ _ a.1.e).congr_of_eventuallyEq (h.on_sheet.mono fun _ hz =>
    (anchored_energy (H.atDim D.hd) hz.start.src 0 :))

private theorem dx_end (r : ℝ) (u : D.Box) :
    Dx (here a) (r, u) (fun z => endPhase I t (sheet a.1 z))
      (vectorAt I t.dst (out I t a) r
        (fderiv ℝ (F I t) a (sheet 0 (r, u))) (-fderiv ℝ (G I t) a (sheet 0 (r, u)))) := by
  have d := dx_sheet a.1 (here a) (r, u)
  have dw := d.fst.prodMk (d.via h.valid.analytic_F rfl)
  have de := dw.via (anchored_analytic (h.valid.dst H)) rfl
  exact (de.prodMk ((Dx.id _ _).fst.prodMk (d.via (h.analytic_G H) rfl).neg) :)

private theorem relation (hl : a.1.lam ≠ 0) (r : ℝ) (u v : D.Box) :
    fullForm I t.dst.prim (out I t a)
      (fderiv ℝ (F I t) a (sheet 0 (r, u)))
      (fderiv ℝ (F I t) a (0, v)) =
      fullForm I t.src.prim a u v + r * fderiv ℝ (G I t) a (0, v) := by
  have c := h.valid.start
  have hc : (sys I a.1).Compatible (tideForm _ _ a.1.lam) :=
    I.tide_compatible .B c.mass hl _
  have hp : ∀ᶠ z in 𝓝 (here a), (sys I a.1).PassOrd (startPhase I t (sheet a.1 z))
      (endPhase I t (sheet a.1 z)) (duration I t (sheet a.1 z)) :=
    h.on_sheet.mono fun _ hz => (hz.pass H :)
  have ht (w) := (dx_sheet a.1 (here a) w).via h.valid.analytic_duration rfl
  have e := pair_dx c.tidal.valid hc hp (h.dx_start r u) (h.dx_start 0 v)
    (h.dx_end H r u) (h.dx_end H 0 v) (ht _) (ht _) (h.dx_energy H _) (h.dx_energy H _)
  rw [mul_zero, mul_zero, sub_self, add_zero, vectorAt_pair H c.src hl, mul_zero,
    add_zero] at e
  have f := (vectorAt_pair H (h.valid.dst H) hl _ _ _ _ _).symm.trans e
  rw [mul_neg, ← sub_eq_add_neg] at f
  exact sub_eq_iff_eq_add.mp f

private theorem preserves (hl : a.1.lam ≠ 0) (u v : D.Box) :
    fullForm I t.dst.prim (out I t a)
      (fderiv ℝ (F I t) a (0, u)) (fderiv ℝ (F I t) a (0, v)) =
      fullForm I t.src.prim a u v := by
  have e := h.relation H hl 0 u v
  rw [zero_mul, add_zero] at e
  exact e

private theorem variation (hl : a.1.lam ≠ 0) (v : D.Box) :
    fullForm I t.dst.prim (out I t a)
      (fderiv ℝ (F I t) a (Slot.delta D)) (fderiv ℝ (F I t) a (0, v)) =
      fderiv ℝ (G I t) a (0, v) := by
  have e := h.relation H hl 1 0 v
  rw [one_mul, ContinuousLinearMap.map_zero, zero_apply, zero_add] at e
  exact e

end Germ

/-! ### Extreme harmonic

Test the solved interaction on a pure horizontal field. Since δ is zero
we get a sum over fixed track steps exactly, with the exterior frozen at
λ=0. This reduces to the single-step computation. -/

open Harmonic

private def term (I : D.Idx) (t : Track D.d) (a : D.Args) (i : ℕ) :=
  stepInteraction I a.1 a.2.1 (t.steps.x i (a.loc I)) (t.steps.t i (a.loc I))

private theorem fee_test (hl : a.1.lam = 0) (hd : a.1.delta = 0)
    {z} (h : Chart I t cost (Slot.flat a z)) (hj : j < t.steps.count) :
    (fee I t j (Slot.flat a z) 0 : ℂ) = term I t a j z := by
  let b := Slot.flat a z
  have hbl : b.1.lam = 0 := hl
  have hbd : b.1.delta = 0 := hd
  have hm : mesh I t j (Slot.flat a z) =
      (a.1.internalMap I a.2.1 (t.steps.x j (a.loc I)), a.2.1.1) := by
    refine Prod.ext ?_ (h.mesh_zero hj.le hbd hbl)
    rw [h.isolated hbd j hj.le]
    rfl
  rw [fee, finish, hm, add_zero, extend, hbd, sys, hbl]
  rfl

namespace Germ

variable (h : Germ I t cost radius rate a)
include h

private theorem sample (h0 : a.1.1 = 0) :
    (realize I t).sample a =ᶠ[𝓝 0]
      fun z => ∑ i ∈ Finset.range t.steps.count, term I t a i z := by
  have hl : a.1.lam = 0 := (congrArg Prod.fst h0 :)
  have hd : a.1.delta = 0 := (congrArg (fun x => x.2.2) h0 :)
  have hu : a.1.U = 0 := (congrArg (fun x => x.2.1) h0 :)
  have ht := (Slot.analytic_flat a).continuousAt.tendsto
  rw [Slot.flat_zero hu] at ht
  refine (ht.eventually h).mono fun z hz => ?_
  have hdz : (Slot.flat a z).1.delta = 0 := hd
  change (G I t (Slot.flat a z) : ℂ) = ∑ i ∈ Finset.range _, _
  rw [G, hz.solve_zero hdz, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [along_zero]
  exact fee_test hl hd hz.start (Finset.mem_range.mp hi)

private theorem extreme (hj : 2 ≤ j) (h0 : a.1.1 = 0) :
    dz^[j] ((realize I t).sample a) 0 / j.factorial =
      (a.1.sc I a.2.1.1 : ℂ) * (damp j * t.steps.moment j (a.loc I)) *
        (a.1.cf I a.2.1).scene.moment j := by
  have c := h.valid.start
  have E i (hi : i ∈ Finset.range t.steps.count) :=
    stepExtreme c.good (c.step _ (Finset.mem_range.mp hi))
  have ha : ∀ i ∈ Finset.range t.steps.count, AnalyticAt ℝ (term I t a i) 0 :=
    fun i hi => (E i hi).1
  rw [dz_iterate_congr _ (h.sample h0), dz_iterate_sum _ ha, Finset.sum_div,
    Steps.moment, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i hi => (E i hi).2 j hj)

/-- Pointwise slot conclusions, with budgets allowing the passage to pay
the step cost once per step. -/
public theorem slotAt (H : EpochAPI) (dom : Set (Loc D.d)) {C : ℝ}
    (hc : cost ≤ C) (hs : t.steps.count * cost ≤ C) :
    Slot.At I C (anchorCrossing I t.src) (anchorCrossing I t.dst)
      (t.move dom) (realize I t) a where
  analytic_F := h.valid.analytic_F
  analytic_G := h.analytic_G H
  src_mem := h.valid.start.src
  dst_mem := h.valid.dst H
  cmp_valid := h.valid.start.cmp_ok
  cmp := h.valid.comparison
  pass hp := (h.valid.physical H hp).mono hs
  src_stick hp := (h.valid.start.stick hp).trans (mul_le_mul_of_nonneg_left hc hp.1.le)
  preserves := h.preserves H
  variation := h.variation H
  zero := h.valid.zero H
  d_zero := h.d_zero H
  extreme := h.extreme

end Germ

end SolvedSlot

/-! ## Equivariance

Use stepwise symmetry on each sweep of the Picard solve. Thus we don't
need uniqueness on a larger domain or bounds on the symmetry or its
inverse. -/

variable {I : D.Idx} {t : Track D.d} {cost radius rate : ℝ} {a : D.Args} {j : ℕ}

open ContinuousLinearMap in
private def changeStep (g : D.Symmetry) : Step D →L[ℝ] Step D :=
  prodMap (prodMap (prodMap (prodMap (g.energy • 1) (g.time • 1)) g.spinor) 1) g.stick

private theorem shift_change (g : D.Symmetry) (a : D.Args) (x : Step D) :
    shift (g.vargs a) (changeStep g x) = g.vargs (shift a x) :=
  Prod.ext (Prod.ext rfl (Prod.ext rfl ((mul_add g.energy a.1.e x.1.1.1.1).symm :)))
    ((g.vbox.map_add a.2 ((x.2, x.1.1.2), x.1.2)).symm :)

private theorem ref_change (g : D.Symmetry) (a : D.Args) :
    ref (g.vargs a) = g.vargs (ref a) :=
  Prod.ext (Prod.ext (g.fieldMap.map_zero.symm :) rfl) rfl

namespace Chart

variable (c : Chart I t cost a) (g : D.Symmetry)
include c

private theorem cmp_change :
    cmp I t (g.vargs a) = g.vargs (cmp I t a) :=
  Prod.ext rfl (c.cmp_ok.fullLift_symmetry g :)

private theorem dur_change (j : ℕ) :
    dur I t j (g.vargs a) = g.time * dur I t j a := by
  have ht := g.time_inputs _ I _ c.good.pos c.good.dom
  rw [dur, dur, loc_symmetry c.good, ← mul_assoc, ← ht]
  rfl

attribute [local irreducible] Dim.Inputs.internalMap

private theorem mesh_change (hj : j ≤ t.steps.count) :
    mesh I t j (g.vargs a) = g.ts (mesh I t j a) := by
  by_cases h0 : j = 0
  · rw [h0, mesh_src, mesh_src, anchored_symmetry c.src g]
  by_cases hn : j = t.steps.count
  · rw [hn, mesh_dst _ _ _ c.count, mesh_dst _ _ _ c.count,
      c.cmp_change, anchored_symmetry c.dst g]
  have hk : clock I t j (g.vargs a) = clock I t j a := by
    rw [clock, clock, loc_symmetry c.good]
  simp only [mesh, ite_eq_right h0, ite_eq_right hn, reference, loc_symmetry c.good, hk]
  exact Prod.ext (c.good.sym_internal g (t.steps.x j (a.loc I)) :)
    (congrArg Prod.fst ((c.adv j hj).advance_symmetry g 0) :)

private theorem finish_change {τ} (hj : j < t.steps.count) (hf : Flows I t a j τ) :
    finish I t j (g.vargs a) (g.time * τ) =
      tideSymm g.action g.intR g.extR (finish I t j a τ) := by
  have he (x) :
      extend (g.vargs a).1 (g.ts x) 0 = tideSymm g.action g.intR g.extR (extend a.1 x 0) :=
    Prod.ext rfl (Prod.ext rfl ((mul_zero g.action).symm :))
  have hs : sys I (g.vargs a).1 = I.tide .B (a.1.w.mass I) a.1.lam (g.mat a.1.U) := rfl
  rw [finish, c.dur_change g, ← mul_add, c.mesh_change g hj.le, hs, he]
  have hv := (I.tidal .B c.mass a.1.lam (g.mat a.1.U)).valid
  refine RegSys.PassOrd.flowOrd ?_ hv
  exact (I.tide_passOrd_symm .B c.mass g.action_pos g.isRot_intR.norm_map g.rot.norm_map
    (g.intertwine _)).mpr hf

private theorem residual_change (hj : j < t.steps.count) {x}
    (hf : Flows I t a j (dt x)) (cn : Chart I t cost (shift a x)) :
    (prob I t).residual j (g.vargs a) (changeStep g x) =
      g.ts ((prob I t).residual j a x) := by
  change mesh I t (j + 1) (shift (g.vargs a) (changeStep g x)) -
      (finish I t j (g.vargs a) (dt (changeStep g x))).1 =
    g.ts (mesh I t (j + 1) (shift a x) - (finish I t j a (dt x)).1)
  rw [shift_change, cn.mesh_change g hj, show dt (changeStep g x) = g.time * dt x from rfl,
    c.finish_change g hj hf, ContinuousLinearMap.map_sub]
  rfl

private theorem fee_change (hj : j < t.steps.count) {τ} (hf : Flows I t a j τ) :
    fee I t j (g.vargs a) (g.time * τ) = g.action * fee I t j a τ := by
  rw [fee, fee, c.finish_change g hj hf, mul_neg]
  rfl

end Chart

private theorem along_change {g : D.Symmetry} {v v' : Vec D}
    (hm : (prob I t).Match (changeStep g) v v') (hj : j ≤ t.steps.count) :
    along (g.vargs a) v' j = g.vargs (along a v j) := by
  rw [along, along, hm.sum hj, shift_change]

private theorem Nominal.residual_change (h : Nominal I t cost a)
    (g : D.Symmetry) (hj : j < t.steps.count) :
    ∀ᶠ x in 𝓝 0, (prob I t).residual j (g.vargs a) (changeStep g x) =
      g.ts ((prob I t).residual j a x) := by
  have ht : Tendsto (fun x : Step D => (a, dt x)) (𝓝 0) (𝓝 (a, 0)) :=
    tendsto_const_nhds.prodMk_nhds (dx_dt 0).diff.continuousAt
  exact ((ht.eventually (h.regular hj).2).and h.nearby).mono fun _ hx =>
    h.chart.residual_change g hj hx.1 hx.2.start

namespace Valid

variable (H : EpochAPI) (h : Valid I t cost radius rate a)
  {g : D.Symmetry} (hg : Valid I t cost radius rate (g.vargs a))
include H h hg

private theorem match_solves :
    (prob I t).Match (changeStep g) (solve I t a) (solve I t (g.vargs a)) := by
  have P := pointAPI H
  refine Newton.Problem.match_solve (P.nominal h.nominal) (P.nominal hg.nominal)
    h.solved hg.solved (changeStep g) g.ts ?_ ?_
  · intro j hj
    rw [ref_change]
    exact h.nominal.residual_change g hj
  · intro v v' hv _ hm j hj
    have s := h.safe _ hv
    have c' := s.chart (j + 1) hj
    rw [along_succ] at c'
    rw [← along_prob, ← along_prob, along_change hm hj.le, hm j hj]
    exact (s.chart j hj.le).residual_change g hj (s.shot j hj).flows c'

/-- Equivariance where both slots work (at the same bounds and radius). -/
public theorem equivariant :
    F I t (g.vargs a) = g.vbox (F I t a) ∧
    G I t (g.vargs a) = g.action * G I t a := by
  have hm := h.match_solves H hg
  constructor
  · have he : last I t (g.vargs a) = g.vargs (last I t a) := along_change hm le_rfl
    rw [F, he, h.stop.cmp_change g]
    rfl
  · rw [G, G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [along_change hm hj.le, hm j hj]
    exact (h.safe_solve.chart j hj.le).fee_change g hj (h.safe_solve.shot j hj).flows

end Valid
end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shoot
