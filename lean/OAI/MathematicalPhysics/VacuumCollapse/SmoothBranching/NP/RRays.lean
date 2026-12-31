module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalBarrier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WeightCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Radial ODE and tractor transport

Constructing reference radiation and comparing collars both use straight
rulings and parallel tractor frames on them. Purely local calculations
on rays. In particular these do not use any continuation across scri
by the spacetime equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

open Cartan _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ### Extending a horizontal lift off the cone -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "J" => Icc (0 : ℝ) 1

public lemma ray_deriv {x : V 4} {t : ℝ} {f : V 4 → E}
    (df : DifferentiableAt ℝ f (t • x)) :
    HasDerivAt (fun s => f (s • x)) (fderiv ℝ f (t • x) x) t := by
  have d : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  exact df.hasFDerivAt.comp_hasDerivAt t d

public lemma ray_const {f : ℝ → E} (d : ∀ t ∈ J, HasDerivWithinAt f 0 J t)
    {t : ℝ} (ht : t ∈ J) : f t = f 0 := by
  refine (convex_Icc ..).is_const_of_fderivWithin_eq_zero
    (fun t ht => (d t ht).differentiableWithinAt) ?_ ht (left_mem_Icc.mpr zero_le_one)
  intro t ht
  rw [(d t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  simp

namespace Horizontal

@[expose] public section

structure Sol (S : Set (V 4 × E)) (R : (V 4 × E) × V 4 → E) (a : E)
    (x : V 4) (u : ℝ → E) : Prop where
  start : u 0 = a
  mem (t) : t ∈ J → (t • x, u t) ∈ S
  deriv (t) : t ∈ J → HasDerivWithinAt u (R ((t • x, u t), x)) J t

structure Lift (S : Set (V 4 × E)) (R : (V 4 × E) × V 4 → E) (a : E)
    (D : Set (V 4)) (f : V 4 → E) : Prop where
  open' : IsOpen D
  cd (x) : x ∈ D → ContDiffAt ℝ ∞ f x
  mem (x) : x ∈ D → (x, f x) ∈ S
  radial (x) : x ∈ D → ∀ t ∈ J, t • x ∈ D
  start (x) : x ∈ D → f 0 = a
  eqn (x) : x ∈ D → ∀ t ∈ J, fderiv ℝ f (t • x) x = R ((t • x, f (t • x)), x)
  test {x u} : Sol S R a x u → x ∈ D ∧ f x = u 1

end

variable {S : Set (V 4 × E)} {R : (V 4 × E) × V 4 → E} {a : E} {x : V 4} {u : ℝ → E}

lemma Sol.rescale (hR : ∀ p v t, R (p, t • v) = (t : ℝ) • R (p, v))
    (h : Sol S R a x u) {t : ℝ} (ht : t ∈ J) :
    Sol S R a (t • x) (fun s => u (s * t)) := by
  have hm : MapsTo (· * t) J J := fun _ hs =>
    ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
  refine ⟨by simpa using h.start, fun s hs => ?_, fun s hs => ?_⟩
  · rw [smul_smul]
    exact h.mem _ (hm hs)
  · rw [smul_smul, hR]
    have d : HasDerivAt (· * t) t s := by simpa using (hasDerivAt_id' s).mul_const t
    have e := (h.deriv _ (hm hs)).scomp (h := (· * t)) s d.hasDerivWithinAt hm
    exact e

private def sys (S : Set (V 4 × E)) (R : (V 4 × E) × V 4 → E) :=
  ode {p : ℝ × V 4 × E | (p.1 • p.2.1, p.2.2) ∈ S} fun p =>
    (0, R ((p.1 • p.2.1, p.2.2), p.2.1))

lemma Sol.test (h : Sol S R a x u) (g : (sys S R).Good) :
    (sys S R).Lives 0 (x, a) 1 ∧ ((sys S R).flow 0 (x, a) 1).2 = u 1 := by
  have hc : (sys S R).Sol (fun t => (x, u t)) J :=
    fun t ht => ⟨h.mem t ht, (hasDerivWithinAt_const t _ x).prodMk (h.deriv t ht)⟩
  rw [← h.start]
  exact ⟨g.lives_of_sol isPreconnected_Icc hc (by simp) (by simp),
    congrArg Prod.snd (g.eq_of_sol isPreconnected_Icc hc (by simp) (by simp))⟩

lemma sol_exists (h : (sys S R).Lives 0 (x, a) 1) : ∃ u, Sol S R a x u := by
  obtain ⟨p, hp, h0⟩ := h
  rw [uIcc_of_le zero_le_one] at hp
  have he t (ht : t ∈ J) : (p t).1 = x :=
    (ray_const (f := fun t => (p t).1) (fun t ht => (hp t ht).2.fst) ht).trans
      (congrArg Prod.fst h0)
  refine ⟨fun t => (p t).2, congrArg Prod.snd h0, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← he t ht]
    exact (hp t ht).1
  · rw [← he t ht]
    exact (hp t ht).2.snd

lemma make (hR : ∀ p v t, R (p, t • v) = (t : ℝ) • R (p, v))
    {D : Set (V 4)} {f : V 4 → E} (ho : IsOpen D)
    (cd : ∀ x ∈ D, ContDiffAt ℝ ∞ f x)
    (test : ∀ {x u}, Sol S R a x u → x ∈ D ∧ f x = u 1)
    (ex : ∀ x ∈ D, ∃ u, Sol S R a x u) :
    Lift S R a D f := by
  have radial x hx t ht := test ((ex x hx).choose_spec.rescale hR (t := t) ht)
  simp only [one_mul] at radial
  refine ⟨ho, cd, ?_, fun x hx t ht => (radial x hx t ht).1, ?_, ?_, test⟩
  · intro x hx
    obtain ⟨u, hu⟩ := ex x hx
    rw [(test hu).2]
    simpa using hu.mem 1 (by simp)
  · intro x hx
    simpa only [zero_smul] using
      (radial x hx 0 (by simp)).2.trans (ex x hx).choose_spec.start
  · intro x hx t ht
    have d := ray_deriv ((cd _ (radial x hx t ht).1).differentiableAt (by simp))
    have e := ((ex x hx).choose_spec.deriv t ht).congr
      (fun s hs => (radial x hx s hs).2) (radial x hx t ht).2
    have un := uniqueDiffOn_Icc zero_lt_one t ht
    rw [← d.hasDerivWithinAt.derivWithin un, e.derivWithin un, (radial x hx t ht).2]

/-- Smooth horizontal lift on the maximal radial domain. -/
public lemma exists_lift [CompleteSpace E] (hs : IsOpen S)
    (hr : ∀ p, p.1 ∈ S → ContDiffAt ℝ ∞ R p)
    (hR : ∀ p v t, R (p, t • v) = (t : ℝ) • R (p, v))
    (a : E) : ∃ D f, Lift S R a D f := by
  let π (p : ℝ × V 4 × E) := (p.1 • p.2.1, p.2.2)
  have cπ : ContDiff ℝ ∞ π := by unfold π; fun_prop
  have ho := hs.preimage cπ.continuous
  let V (p : ℝ × V 4 × E) := ((0 : V 4), R (π p, p.2.1))
  have cv : ContDiffOn ℝ ∞ V (π ⁻¹' S) :=
    fun p hp => (contDiffAt_const.prodMk
      ((hr (π p, p.2.1) hp).comp p (cπ.contDiffAt.prodMk contDiffAt_id.snd.fst))).contDiffWithinAt
  have g : (sys S R).Good := ode_good_of_contDiffOn ho (cv.of_le (by simp))
  have c := Evolution.Good.contDiffOn_flowMap (v := V) g (by simp) (by simp) cv
  let j (x : SmoothBranching.V 4) := ((0 : ℝ), (x, a), (1 : ℝ))
  have cj : ContDiff ℝ ∞ j := by unfold j; fun_prop
  refine ⟨_, fun x => ((sys S R).flowMap (j x)).2,
    make hR (g.isOpen_flowSet.preimage cj.continuous) ?_ (fun h => h.test g)
      (fun _ hx => sol_exists hx)⟩
  intro x hx
  exact ((c.contDiffAt (g.isOpen_flowSet.mem_nhds hx)).comp x cj.contDiffAt).snd

end Horizontal

/-! ### Radial parallel frames -/

@[expose] public section

/-- A smooth frame obtained by parallel transport along radial lines.
`P` sends tractor components into an orthonormal space at the origin;
it includes an arbitrary orthogonal map there. -/
structure Parallel (D : Set (V 4)) (A : Conn) (P : V 4 → Mat 6 6) : Prop where
  open' : IsOpen D
  radial {x} : x ∈ D → ∀ {t : ℝ}, t ∈ J → t • x ∈ D
  regular {x} : x ∈ D → Regular A ∞ x
  cd {x} : x ∈ D → ContDiffAt ℝ ∞ P x
  ortho {x} : x ∈ D → IsOrtho (P x)
  eqn {x} : x ∈ D → ∀ {t : ℝ}, t ∈ J →
    fderiv ℝ P (t • x) x = P (t • x) * evalOne (A (t • x)) x

end

variable {A : Conn} {S D' : Set (V 4)} {P : V 4 → Mat 6 6} {x : V 4}

lemma derived_adj {p : ℝ → Mat 6 6} {t : ℝ} {w}
    (h : HasDerivAt p w t) : HasDerivAt (fun s => adj (p s)) (adj w) t := by
  have c := hasDerivAt_const t tau
  simpa only [adj, zero_mul, zero_add, mul_zero, add_zero] using
    ((c.matrix_mul h.matrix_transpose).matrix_mul c)

lemma ortho_end (p : ℝ → Mat 6 6) (h : IsOrtho (p 0))
    (hd : ∀ t ∈ J, ∃ b, skew b ∧ HasDerivAt p (p t * b) t) : IsOrtho (p 1) := by
  rw [isOrtho_iff_adj, mul_eq_one_comm] at h ⊢
  refine (ray_const (f := fun t => p t * adj (p t)) (fun t ht => ?_)
    (right_mem_Icc.mpr zero_le_one)).trans h
  obtain ⟨b, hb, d⟩ := hd t ht
  have g := d.matrix_mul (derived_adj d)
  rw [adj_mul, hb.adj_eq, neg_mul, mul_neg, mul_assoc, add_neg_cancel] at g
  exact g.hasDerivWithinAt

public lemma parallel_exists (hs : IsOpen S) (ha : ∀ x ∈ S, Regular A ∞ x) (h0 : 0 ∈ S)
    {a : Mat 6 6} (ho : IsOrtho a) :
    ∃ D P, Parallel D A P ∧ P 0 = a ∧
      ∀ x, (∀ t ∈ J, t • x ∈ S) → x ∈ D := by
  let R (p : (V 4 × Mat 6 6) × V 4) := p.1.2 * evalOne (A p.1.1) p.2
  have cr (p) (hp : p.1 ∈ Prod.fst ⁻¹' S) : ContDiffAt ℝ ∞ R p :=
    contDiffAt_id.fst.snd.matrix_mul
      (cd_evalOne ((ha _ hp).cd.comp p contDiffAt_id.fst.fst) contDiffAt_id.snd)
  obtain ⟨D, P, h⟩ := Horizontal.exists_lift (hs.preimage continuous_fst) cr
    (by intros; simp only [R, evalOne_smul, mul_smul_comm]) a
  have incl (x) (hx : ∀ t ∈ J, t • x ∈ S) : x ∈ D := by
    let b (t : ℝ) := evalOne (A (t • x)) x
    have cb : ContinuousOn b J := by
      intro t ht
      have c := (ha _ (hx t ht)).cd.comp (f := fun t => t • x) t
        (contDiffAt_id.smul contDiffAt_const)
      exact (cd_evalOne c (contDiffAt_const (c := x))).continuousAt.continuousWithinAt
    let L : Mat 6 6 →L[ℝ] Mat 6 6 →L[ℝ] Mat 6 6 := matrixMulB.flip
    have c := L.continuous.comp_continuousOn cb
    obtain ⟨p, s, d⟩ := exists_homogeneous_ode isPreconnected_Icc c (show 0 ∈ J by simp) a
    exact (h.test (x := x) ⟨s, hx, d⟩).1
  have hP := h.start _ (incl 0 (by intro t _; simpa using h0))
  have reg x hx := ha x (h.mem x hx)
  refine ⟨D, P, ⟨h.open', fun hx _ => h.radial _ hx _, reg _, h.cd _, ?_, fun hx _ => h.eqn _ hx _⟩,
    hP, incl⟩
  intro x hx
  suffices IsOrtho (P ((1 : ℝ) • x)) by simpa using this
  apply ortho_end (fun t => P (t • x)) (by simpa [hP] using ho)
  intro t ht
  have hz := h.radial x hx t ht
  have d := ray_deriv ((h.cd _ hz).differentiableAt (by simp))
  rw [h.eqn x hx t ht] at d
  exact ⟨_, skew_evalOne _ (reg _ hz).good.sk x, d⟩

public section

lemma ray_const_right {f : ℝ → E} (c : ContinuousWithinAt f (Ioc 0 1) 0)
    (d : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt f 0 t) : f 1 = f 0 := by
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc zero_ne_one]; simp)
  symm
  refine tendsto_nhds_unique c (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (convex_Ioc ..).is_const_of_fderivWithin_eq_zero
    (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
    ?_ (right_mem_Ioc.mpr zero_lt_one) ht
  intro t ht
  rw [(d t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioc _ _ t ht)]
  simp

lemma eval_D (A : Conn) (u : V 4 → V 6) (x v : V 4) :
    evalOne (D A u x) v = fderiv ℝ u x v + evalOne (A x) v *ᵥ u x := by
  rw [fderiv_apply_eq_sum_pd, evalOne_mulVec]
  simp only [evalOne, D, smul_add, Finset.sum_add_distrib]

namespace Parallel

variable (h : Parallel D' A P) {u : V 4 → V 6} {t : ℝ}

include h

lemma det (hx : x ∈ D') : (P x).det ≠ 0 := (h.ortho hx).det_ne

lemma inj (hx : x ∈ D') : Function.Injective ((P x).mulVec) :=
  mulVec_injective_iff_det_ne.mpr (h.det hx)

lemma diff (hx : x ∈ D') : DifferentiableAt ℝ P x :=
  (h.cd hx).differentiableAt (by simp)

lemma euler (hx : x ∈ D') :
    fderiv ℝ P x x = P x * evalOne (A x) x := by
  simpa using h.eqn hx (right_mem_Icc.mpr zero_le_one)

lemma deriv (hx : x ∈ D') (ht : t ∈ J) :
    HasDerivAt (fun s => P (s • x)) (P (t • x) * evalOne (A (t • x)) x) t := by
  rw [← h.eqn hx ht]
  exact ray_deriv (h.diff (h.radial hx ht))

lemma transform (hx : x ∈ D') (ht : t ∈ J) (du : DifferentiableAt ℝ u (t • x)) :
    fderiv ℝ (fun y => P y *ᵥ u y) (t • x) x =
      P (t • x) *ᵥ evalOne (D A u (t • x)) x := by
  rw [isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply (h.diff (h.radial hx ht)) du,
    h.eqn hx ht, eval_D, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_comm]

lemma const (hx : x ∈ D') (du : ∀ t ∈ J, DifferentiableAt ℝ u (t • x))
    (de : ∀ t ∈ Ioc (0 : ℝ) 1, evalOne (D A u (t • x)) (t • x) = 0) :
    P x *ᵥ u x = P 0 *ᵥ u 0 := by
  have d t ht := ray_deriv ((h.diff (h.radial hx ht)).matrix_mulVec (du t ht))
  have d0 := (d _ (left_mem_Icc.mpr zero_le_one)).continuousAt
  have dc t (ht : t ∈ Ioc (0 : ℝ) 1) : HasDerivAt (fun s => P (s • x) *ᵥ u (s • x)) 0 t := by
    have e := de _ ht
    rw [evalOne_smul, smul_eq_zero] at e
    have dt := d t (Ioc_subset_Icc_self ht)
    rwa [h.transform hx (Ioc_subset_Icc_self ht) (du t (Ioc_subset_Icc_self ht)),
      e.resolve_left ht.1.ne', Matrix.mulVec_zero] at dt
  simpa using ray_const_right d0.continuousWithinAt dc

lemma cd_inv_mul (hx : x ∈ D') (v : V 6) : ContDiffAt ℝ ∞ (fun y => (P y)⁻¹ *ᵥ v) x :=
  ((h.cd hx).matrix_inv (h.det hx)).matrix_mulVec contDiffAt_const

lemma radial_inv_mul (hx : x ∈ D') (v : V 6) :
    evalOne (D A (fun y => (P y)⁻¹ *ᵥ v) x) x = 0 := by
  apply h.inj hx
  have ee : (fun y => P y *ᵥ (P y)⁻¹ *ᵥ v) =ᶠ[𝓝 x] fun _ => v := by
    filter_upwards [h.open'.mem_nhds hx] with y hy
    rw [Matrix.mulVec_mulVec, mat_mul_inv (h.det hy), Matrix.one_mulVec]
  have ht := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have d := h.transform hx ht ((h.cd_inv_mul (h.radial hx ht) v).differentiableAt (by simp))
  rw [one_smul, ee.fderiv_eq, fderiv_const_apply] at d
  rw [← d, zero_apply, Matrix.mulVec_zero]

end Parallel

end

/-! ### Radial curvature identity

A connection is recovered from radial curvature if its radial component
is fixed; this works column-wise for any tractor being parallel transported.
We also use the differential identity for uniqueness estimates.
-/

variable {B : Conn}

lemma radial_id (da : DifferentiableAt ℝ A x) (i : Fin 4) :
    A x i + fderiv ℝ A x x i =
      (∑ j, x j • F A x j i) - evalOne (A x) x * A x i + A x i * evalOne (A x) x +
        pd i (fun y => evalOne (A y) y) x := by
  have d j := differentiableAt_pi.mp da j
  have e j := differentiableAt_pi.mp (differentiableAt_id (x := x) (𝕜 := ℝ)) j
  have h : pd i (fun y => evalOne (A y) y) x = A x i + evalOne (pd i A x) x := by
    change pd i (fun y => ∑ j, id y j • A y j) x = _
    rw [pd_fun_sum (fun j _ => (e j).fun_smul (d j))]
    simp only [pd_fun_smul (e _) (d _), pd_apply differentiableAt_id, pd_apply da,
      Finset.sum_add_distrib, pd_id]
    exact congrArg (· + evalOne (pd i A x) x) (evalOne_single (A x) i)
  rw [h, fderiv_apply_eq_sum_pd]
  simp only [F, evalOne, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  abel

public lemma radial_sub (da : DifferentiableAt ℝ A x) (db : DifferentiableAt ℝ B x)
    (h : (fun y => evalOne (A y) y) =ᶠ[𝓝 x] (fun y => evalOne (B y) y)) (i) :
    (A - B) x i + fderiv ℝ (A - B) x x i =
      (∑ j, x j • (F A x j i - F B x j i))
      - evalOne (A x) x * (A - B) x i + (A - B) x i * evalOne (A x) x := by
  rw [fderiv_sub da db, sub_apply]
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, mul_sub, sub_mul]
  rw [sub_add_sub_comm, radial_id da, radial_id db, h.pd_eq, h.eq_of_nhds]
  abel

lemma Parallel.radial_deriv (h : Parallel D' A P) (hx : x ∈ D') {t} (ht : t ∈ J)
    (db : DifferentiableAt ℝ B (t • x))
    (hr : (fun y => evalOne (A y) y) =ᶠ[𝓝 (t • x)] (fun y => evalOne (B y) y)) (i) :
    HasDerivAt (fun s => P (s • x) * (s • (A - B) (s • x) i) * adj (P (s • x)))
      (P (t • x) * (∑ j, (t • x) j • (F A (t • x) j i - F B (t • x) j i)) *
        adj (P (t • x))) t := by
  have reg := h.regular (h.radial hx ht)
  have da := reg.cd.differentiableAt (by simp)
  have dp := h.deriv hx ht
  have dq := derived_adj dp
  rw [adj_mul, (skew_evalOne _ reg.good.sk x).adj_eq] at dq
  have d := (hasDerivAt_id' t).smul (ray_deriv (da.sub db))
  rw [one_smul, add_comm, ← map_smul] at d
  have di := hasDerivAt_pi.mp d i
  rw [Pi.add_apply, radial_sub da db hr, evalOne_smul] at di
  change HasDerivAt (fun s => s • (A - B) (s • x) i) _ _ at di
  refine ((dp.matrix_mul di).matrix_mul dq).congr_deriv ?_
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg]
  abel

public lemma Parallel.agree (h : Parallel D' A P) (hx : x ∈ D')
    (db : ∀ t ∈ J, DifferentiableAt ℝ B (t • x))
    (hr : ∀ t ∈ J, (fun y => evalOne (A y) y) =ᶠ[𝓝 (t • x)] (fun y => evalOne (B y) y))
    (v : V 6) (hf : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j i,
      (F A (t • x) j i - F B (t • x) j i) *ᵥ
        ((P (t • x))⁻¹ *ᵥ P x *ᵥ v) = 0) (i : Fin 4) :
    A x i *ᵥ v = B x i *ᵥ v := by
  let u (s : ℝ) := P (s • x) * (s • (A - B) (s • x) i) * adj (P (s • x))
  have d t ht := (h.radial_deriv hx ht (db t ht) (hr t ht) i).matrix_mulVec
    (hasDerivAt_const t (P x *ᵥ v))
  have e : u 1 *ᵥ P x *ᵥ v = u 0 *ᵥ P x *ᵥ v := by
    refine ray_const_right (d 0 (by simp)).continuousAt.continuousWithinAt fun t ht => ?_
    have ht' := Ioc_subset_Icc_self ht
    refine (d t ht').congr_deriv ?_
    rw [Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      (h.ortho (h.radial hx ht')).adj_eq, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, hf t ht, smul_zero, Finset.sum_const_zero, Matrix.mulVec_zero]
  apply h.inj hx
  unfold u at e
  rw [one_smul, one_smul, Matrix.mulVec_mulVec, mul_assoc,
    isOrtho_iff_adj.mp (h.ortho hx), mul_one, ← Matrix.mulVec_mulVec, zero_smul,
    zero_smul, mul_zero, zero_mul, Matrix.zero_mulVec, Pi.sub_apply, Pi.sub_apply,
    Matrix.sub_mulVec, Matrix.mulVec_sub] at e
  exact sub_eq_zero.mp e

/-! ### The flat comparison connection -/

public section

/-- Connection making `P` parallel (in all directions). -/
@[expose] def pureConn (P : V 4 → Mat 6 6) : Conn :=
  fun x i => (P x)⁻¹ * pd i P x

namespace Parallel

variable (h : Parallel D' A P)

include h

lemma pure_cd (hx : x ∈ D') : ContDiffAt ℝ ∞ (pureConn P) x :=
  contDiffAt_pi.mpr fun i =>
    ((h.cd hx).matrix_inv (h.det hx)).matrix_mul ((h.cd hx).pd i (by simp))

lemma pure_pd (hx : x ∈ D') (i) :
    pd i P x = P x * pureConn P x i := by
  rw [pureConn, ← mul_assoc, mat_mul_inv (h.det hx), one_mul]

lemma pure_D (hx : x ∈ D') {u : V 4 → V 6} (du : DifferentiableAt ℝ u x) (i) :
    pd i (fun y => P y *ᵥ u y) x = P x *ᵥ D (pureConn P) u x i := by
  rw [pd_matrix_mulVec (h.diff hx) du, h.pure_pd hx, ← Matrix.mulVec_mulVec,
    D, Matrix.mulVec_add, add_comm]

lemma pure_eval (hx : x ∈ D') (v : V 4) :
    fderiv ℝ P x v = P x * evalOne (pureConn P x) v := by
  simp only [fderiv_apply_eq_sum_pd, h.pure_pd hx, evalOne, Finset.mul_sum, mul_smul_comm]

lemma pure_radial (hx : x ∈ D') :
    evalOne (A x) x = evalOne (pureConn P x) x := by
  have e := (h.euler hx).symm.trans (h.pure_eval hx _)
  simpa only [← mul_assoc, mat_inv_mul (h.det hx), one_mul] using congrArg ((P x)⁻¹ * ·) e

lemma pure_parallel (hx : x ∈ D') (v : V 6) :
    D (pureConn P) (fun y => (P y)⁻¹ *ᵥ v) x = 0 := by
  have e : (fun y => P y *ᵥ (P y)⁻¹ *ᵥ v) =ᶠ[𝓝 x] fun _ => v := by
    filter_upwards [h.open'.mem_nhds hx] with y hy
    rw [Matrix.mulVec_mulVec, mat_mul_inv (h.det hy), Matrix.one_mulVec]
  funext i
  apply h.inj hx
  rw [← h.pure_D hx ((h.cd_inv_mul hx v).differentiableAt (by simp)), e.pd_eq,
    pd_const, Pi.zero_apply, Matrix.mulVec_zero]

lemma pure_F (hx : x ∈ D') : F (pureConn P) x = 0 := by
  funext i j
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [Pi.zero_apply, Pi.zero_apply, Matrix.zero_mulVec]
  generalize (Pi.single k 1 : V 6) = v
  have da := (h.pure_cd hx).differentiableAt (by simp)
  have du := h.cd_inv_mul hx (P x *ᵥ v)
  have e := F_mulVec_of_parallel da (du.of_le (by decide))
    ((h.open'.eventually_mem hx).mono (fun _ hy => h.pure_parallel hy (P x *ᵥ v))) i j
  simpa only [Matrix.mulVec_mulVec v, mat_inv_mul (h.det hx), Matrix.one_mulVec] using e

lemma pure_skew (hx : x ∈ D') (i) : skew (pureConn P x i) := by
  apply skew_iff_pair.mpr
  intro v w
  have e : (fun y => pair (P y *ᵥ v) (P y *ᵥ w)) =ᶠ[𝓝 x] fun _ => pair v w := by
    filter_upwards [h.open'.mem_nhds hx] with y hy
    exact (h.ortho hy).pair_map v w
  have d z := (h.diff hx).matrix_mulVec (differentiableAt_const z)
  have ee := e.pd_eq (i := i)
  rw [pd_pair (d v) (d w), h.pure_D hx (differentiableAt_const _),
    h.pure_D hx (differentiableAt_const _), D_const, D_const,
    (h.ortho hx).pair_map, (h.ortho hx).pair_map, pd_const] at ee
  exact eq_neg_of_add_eq_zero_left ee

lemma pure_regular (hx : x ∈ D') (he : e (A x) = e (pureConn P x)) :
    Regular (pureConn P) ∞ x := by
  have hd : (metric (pureConn P x)).det ≠ 0 := by
    rw [metric, ← he]
    exact (h.regular hx).good.det
  refine ⟨h.pure_cd hx, ?_⟩
  filter_upwards [h.open'.mem_nhds hx,
    (cd_metric (h.pure_cd hx)).continuousAt.matrix_det.eventually_ne hd] with y hy hdet
  exact ⟨h.pure_skew hy, hdet⟩

end Parallel

/-! ### Straight generators -/

open News G

namespace Face

variable {p : V 4}

lemma apex : (0 : V 4) ∈ scri :=
  ⟨by simp, by change (0 : ℝ) < 1 / 4; norm_num⟩

lemma pos (hx : x ∈ scri) (hn : x ≠ 0) : 0 < x 0 :=
  (Clock.slab_of_scri hx hn).1

lemma smul (hx : x ∈ scri) {t : ℝ} (ht : t ∈ J) : t • x ∈ scri := by
  refine ⟨?_, ?_⟩
  · rw [sp_smul, rad_smul, abs_of_nonneg ht.1, hx.1]; rfl
  · have : 0 ≤ x 0 := hx.1 ▸ rad_nonneg _
    exact (mul_le_of_le_one_left this ht.2).trans_lt hx.2

lemma frequent (hx : x ∈ scri) : ∃ᶠ y in 𝓝 x, y ∈ scri ∧ y ≠ 0 := by
  rcases eq_or_ne x 0 with rfl|hn
  · have unit : rad (Pi.single 0 1 : V 3) = 1 := by simp [rad]
    let v := tx 1 (Pi.single 0 1 : V 3)
    have t : Tendsto (· • v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [← zero_smul ℝ v]
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).smul tendsto_const_nhds
    apply t.frequently
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT (show 0 < topTime by unfold topTime; norm_num)] with s hs
    have e : (s • v) 0 = s := mul_one s
    exact ⟨⟨by rw [sp_smul, rad_smul, abs_of_pos hs.1, e, sp_tx, unit, mul_one],
      e.trans_lt hs.2⟩, fun h => hs.1.ne (by rw [← e, h]; rfl)⟩
  · exact fun h => h.self_of_nhds ⟨hx, hn⟩

lemma radial_pd0 {z : V 4 → V 4} (h : Parametrizes z) (hp : p ∈ cyl) :
    z p = (z p 0 / pd 0 z p 0) • pd 0 z p := by
  obtain ⟨ψ, cψ, he⟩ := h.angle
  let v (n : V 3) := tx 1 (ψ n)
  have e q (hq : q ∈ cyl) : z q = z q 0 • (v ∘ sp) q := by
    rw [Function.comp_apply, ← tx_smul, mul_one, ← he q hq, tx_sp]
  have dv : DifferentiableAt ℝ v (sp p) :=
    (contDiffAt_const.tx (cψ.2.1 _ hp)).differentiableAt (by simp)
  have dv' := dv.comp p (differentiable_sp _)
  have dz := (h.cd _ hp).differentiableAt (by simp)
  have dt := differentiableAt_pi.mp dz 0
  have ee := pd0_congr hp (mem_of_superset self_mem_nhdsWithin e) dz (dt.fun_smul dv')
  rw [pd_fun_smul dt dv', pd_apply dz, pd_comp dv (differentiable_sp _),
    pd0_sp, map_zero, smul_zero, add_zero] at ee
  conv_rhs => arg 2; rw [ee]
  rw [smul_smul, div_mul_cancel₀ _ (h.decreasing _ hp).ne]
  exact e p hp

lemma conormal_exists {Ω : V 4 → ℝ} (hx : x ∈ scri) (hn : x ≠ 0)
    (hz : ∀ y ∈ scri, Ω y = 0) (hd : DifferentiableAt ℝ Ω x)
    (hne : fderiv ℝ Ω x ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (fun i => pd i Ω x) = c • nu x := by
  have e := conormal hx hn hz hd
  simp_rw [← nu_dot] at e
  refine ⟨pd 0 Ω x / x 0, fun eq => hne ?_, funext fun i => ?_⟩
  · ext v; rw [e, eq, zero_mul]; rfl
  · rw [pd, e, dotProduct_single_one]; rfl

end Face

lemma Rig.Good.characteristic {r : Rig} (hr : r.Good) (x : V 4) (hx : x ∈ scri) :
    bil (r.g0 x)⁻¹ (nu x) (nu x) = 0 := by
  rcases eq_or_ne x 0 with rfl|hn
  · simp [nu, bil]
  have hs := hr.sub (hr.lower hx)
  have hi := hr.cd_I0 x hs
  obtain ⟨c, hc, e⟩ := Face.conormal_exists (Ω := omegaOf r.I0) hx hn hr.zero
    ((cd_omegaOf hi).differentiableAt (by simp)) (hr.dΩ x hx hn)
  have e0 : omegaOf r.I0 x = 0 := hr.zero x hx
  have h := bil_inverse_pd_omegaOf (hr.regular x hs).good (hi.differentiableAt (by simp))
    (hr.parallel x hs)
  rw [e, hr.null x hs, e0, mul_zero, sub_zero, bil_smul_left, bil_smul_right,
    mul_eq_zero_iff_left hc, mul_eq_zero_iff_left hc] at h
  exact h

lemma conn_energyBase (hs : S ⊆ cone)
    (hr : ∀ x ∈ S, Regular A ∞ x)
    (ht : ∀ x ∈ S, Sliced (metric (A x)))
    (hc : ∀ x ∈ S, rad (sp x) = x 0 → bil (metric (A x))⁻¹ (nu x) (nu x) = 0) :
    EnergyBase S (toMetric A) where
  sub := hs
  frame := by
    refine ⟨fun y => coframe (A y), fun x hx => ?_⟩
    have h := hr x hx
    exact ⟨(cd_coframe h.cd).of_le (by simp), h.good.det_coframe, metric_eq h.good.sk⟩
  time := fun x hx => (ht x hx).inv_neg
  char := hc

lemma scale_deriv (ha : Good (A x)) {I : V 4 → V 6} (hi : DifferentiableAt ℝ I x)
    (hp : D A I x = 0) (v : V 4) :
    fderiv ℝ (omegaOf I) x v = pair (I x) (evalOne (e (A x)) v) := by
  simp only [fderiv_apply_eq_sum_pd, pd_omegaOf ha.sk hi hp, evalOne,
    pair_sum_right, pair_smul_right, smul_eq_mul]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
