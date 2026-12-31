module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DFormation

/-!
# Crossing energy for smooth pulses

* Solve the forced symmetric hyperbolic problem by perturbation and scaling.
* Energy estimate in which the forcing can contain a large pulse factor
  concentrated on one slicing, estimating on the other slicing.

`Current`: four real symmetric matrices form the principal part.
`Sol`: solutions with zero initial data.
`Control`: control of the matrices; positive through the two slicings.
`Pulse`: smooth nonnegative time profile P with bounded primitive Q.
`energy`: L² estimate on tilted slice s from a pointwise forcing
bound P(h)b(x), h the other clock (can also be s). Weight the
current by exp(−C(s + 1/2 + Q(h))). In the divergence, the derivative
of Q gives us a large favorable multiple of the energy density in
the h slicing, absorbing the large P from the forcing term. Integrate
the remaining P term in s (h has s derivative one).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section

open Ultra Stat Micro
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

namespace Flux

open MeasureTheory _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff

abbrev E := Fin 4 → ℂ

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Current := Fin 4 → Mat

def times : Mat →L[ℝ] E →L[ℝ] E :=
  Desk.vmul.comp <| LinearMap.toContinuousLinearMap {
    toFun := fun a => a.map Complex.ofReal
    map_add' a b := by ext; simp
    map_smul' r a := by ext; simp
  }

theorem times_apply (a : Mat) (v : E) :
    times a v = a.map Complex.ofReal *ᵥ v := Desk.vmul_apply _ _

attribute [irreducible] times

def re (v : E) : V 4 := fun i => (v i).re
def im (v : E) : V 4 := fun i => (v i).im

theorem times_re (a : Mat) (v : E) : re (times a v) = a *ᵥ re v := by
  ext; simp [times_apply, re, Matrix.mulVec, dotProduct]

theorem times_im (a : Mat) (v : E) : im (times a v) = a *ᵥ im v := by
  ext; simp [times_apply, im, Matrix.mulVec, dotProduct]

def dot : E →L[ℝ] E →L[ℝ] ℝ := PDE.piEnergy _ (innerSL ℝ)

theorem dot_apply (v w : E) :
    dot v w = re v ⬝ᵥ re w + im v ⬝ᵥ im w := by
  rw [dot, PDE.piEnergy_apply]
  simp [re, im, dotProduct, ← Finset.sum_add_distrib, ]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((w i) * star (v i)).re = _
  simp [mul_comm]

def form : Mat →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E E _ dot)).comp times

theorem form_apply (a : Mat) (v : E) :
    form a v = dot (times a v) := rfl

attribute [irreducible] dot form

theorem form_sym {a : Mat} (h : a.IsSymm) (v w : E) :
    form a v w = form a w v := by
  have g (x y : V 4) : (a *ᵥ x) ⬝ᵥ y = (a *ᵥ y) ⬝ᵥ x := by
    conv_rhs => rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← h.eq, Matrix.vecMul_transpose]
  simp only [form_apply, dot_apply, times_re, times_im]
  exact congrArg₂ _ (g _ _) (g _ _)

def PD (a : Mat) : Prop := ∀ v : E, v ≠ 0 → 0 < form a v v

theorem PD.real {a : Mat} (h : ∀ x : V 4, x ≠ 0 → 0 < x ⬝ᵥ a *ᵥ x) : PD a := by
  intro v hv
  rw [form_apply, dot_apply, times_re, times_im, dotProduct_comm, dotProduct_comm _ (im v)]
  by_cases hre : re v = 0
  · have him : im v ≠ 0 := by
      intro hi; apply hv; exact funext fun i => Complex.ext (congrFun hre i) (congrFun hi i)
    simpa [hre] using h _ him
  · by_cases hi : im v = 0
    · simpa [hi] using h _ hre
    · exact add_pos (h _ hre) (h _ hi)

theorem PD.sphere_iff (a : Mat) :
    PD a ↔ ∀ v ∈ Metric.sphere (0 : E) 1, 0 < form a v v := by
  refine ⟨fun h v hv => h v (by rintro rfl; simp at hv), ?_⟩
  intro h v hv
  have n : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have g := h (‖v‖⁻¹ • v) (mem_sphere_zero_iff_norm.mpr (by rw [norm_smul]; simp [n]))
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul] at g
  exact pos_of_mul_pos_right (pos_of_mul_pos_right g (by positivity)) (by positivity)

theorem isOpen_PD : IsOpen {a | PD a} := by
  have hop : IsOpen {z : Mat × E | 0 < form z.1 z.2 z.2} :=
    isOpen_lt continuous_const
      (((form.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  rw [isOpen_iff_mem_nhds]
  intro a ha
  obtain ⟨u, v, hu, -, hua, hvb, h⟩ := generalized_tube_lemma
    (s := {a}) isCompact_singleton (isCompact_sphere (0 : E) 1) hop (by
      rintro ⟨b, x⟩ ⟨⟨⟩, hx⟩
      exact (PD.sphere_iff _).mp ha x hx)
  exact mem_of_superset (hu.mem_nhds (hua (mem_singleton _)))
    (fun b hb => (PD.sphere_iff _).mpr fun x hx => h (a := (b, x)) ⟨hb, hvb hx⟩)

theorem PD.inv {a : Mat} (h : PD a) : (times a).IsInvertible := by
  have i : Function.Injective (times a).toLinearMap := (injective_iff_map_eq_zero _).mpr (by
    intro v hv
    by_contra ne
    have p := h v ne
    change times a v = 0 at hv
    simp [form_apply, hv] at p)
  exact ⟨(LinearEquiv.ofBijective (times a).toLinearMap
    ⟨i, LinearMap.injective_iff_surjective.mp i⟩).toContinuousLinearEquiv, rfl⟩

/-! ### Existence -/

private abbrev Param := Current × E

private def sym : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun a := (2 : ℝ)⁻¹ • (a + aᵀ)
    map_add' a b := by ext; simp; ring
    map_smul' r a := by ext; simp; ring
  }
private theorem sym_sym (a : Mat) : (sym a).IsSymm := by
  change ((2 : ℝ)⁻¹ • (a + aᵀ))ᵀ = _
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  rfl
private theorem sym_eq {a : Mat} (h : a.IsSymm) : sym a = a := by
  change (2 : ℝ)⁻¹ • (a + aᵀ) = _
  rw [h.eq]; module

private def normal (i : Fin 4) : Param × E →L[ℝ] Mat :=
  sym.comp <| (ContinuousLinearMap.proj i).comp <|
    (ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.fst _ _ _)

private theorem normal_inv :
    ContDiffOn ℝ ∞ (fun z => (times (normal 0 z)).inverse) {z | PD (normal 0 z)} := by
  intro z hz
  obtain ⟨e, he⟩ := PD.inv hz
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.comp z (g := ContinuousLinearMap.inverse) (f := fun z => times (normal 0 z))
  · rw [← he]; exact contDiffAt_map_inverse _
  · exact (times.comp (normal 0)).contDiff.contDiffAt

private def law : PDE.VarSymSystem Param E where
  dom := {z | PD (normal 0 z)}
  A i z := -((times (normal 0 z)).inverse.comp (times (normal i.succ z)))
  F z := (times (normal 0 z)).inverse z.1.2
  B z := form (normal 0 z)
  open_dom := isOpen_PD.preimage (normal 0).continuous
  smooth_A i := (normal_inv.clm_comp (times.comp (normal i.succ)).contDiff.contDiffOn).neg
  smooth_F := normal_inv.clm_apply (contDiff_fst.snd.contDiffOn)
  smooth_B := by
    have d : ContDiff ℝ ∞ (form.comp (normal 0)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Param × E)
        (F := E →L[ℝ] E →L[ℝ] ℝ) (form.comp (normal 0))
    exact d.contDiffOn
  energy z h := ⟨form_sym (sym_sym _), h⟩
  sym i z h v w := by
    have n (j) := form_sym (a := normal j z) (sym_sym _)
    rw [n 0 v]
    simp only [form_apply, neg_apply, ContinuousLinearMap.comp_apply,
               map_neg, (PD.inv h).self_apply_inverse]
    have := n i.succ v w
    rw [form_apply, form_apply] at this
    rw [this]

def left (a : Current) (u : V 4 → E) (y : V 4) : E :=
  ∑ i, times (a i) (pd i u y)

variable {A : V 4 → Current}

private theorem of_law (G : V 4 → E) (u : V 4 → E) (y : V 4)
    (s : ∀ i, (A y i).IsSymm) (p : PD (A y 0))
    (h : law.resid (fun y => (A y, G y)) u y = 0) :
    left (A y) u y = G y := by
  have ne (i) : normal i ((A y, G y), u y) = A y i := sym_eq (s i)
  simp only [PDE.VarSymSystem.resid, law, ne, neg_apply,
    ContinuousLinearMap.comp_apply, Finset.sum_neg_distrib, sub_neg_eq_add, sub_eq_zero] at h
  have h' := congrArg (times (A y 0)) h
  rw [left, Fin.sum_univ_succ]
  simpa only [map_add, map_sum, p.inv.self_apply_inverse] using h'

/-- Time of initial values and time interval of estimation. -/
abbrev start : ℝ := -1 / 2
abbrev span : Set ℝ := Icc start (1 / 2)

structure Sol (A : V 4 → Current) (G u : V 4 → E) : Prop where
  cd : ContDiff ℝ 1 u
  per : PDE.PerOn univ u
  initial (x : V 3) : u (tx start x) = 0
  eqn (y : V 4) (hy : y 0 ∈ span) : left (A y) u y = G y

variable {G G' u u' : V 4 → E}

namespace Sol

theorem zero : Sol A 0 0 where
  cd := contDiff_const
  per := .const _
  initial _ := rfl
  eqn _ _ := by simp [left, pd]

theorem add (h : Sol A G u) (g : Sol A G' u') : Sol A (G + G') (u + u') where
  cd := h.cd.add g.cd
  per := h.per.add g.per
  initial x := by simp [h.initial, g.initial]
  eqn y hy := by
    rw [Pi.add_apply, ← h.eqn y hy, ← g.eqn y hy]
    simp only [left, pd_add (h.cd.differentiable one_ne_zero y) (g.cd.differentiable one_ne_zero y),
      map_add, Finset.sum_add_distrib]

theorem smul (h : Sol A G u) (c : ℂ) : Sol A (c • G) (c • u) where
  cd := contDiff_const.smul h.cd
  per := h.per.comp (c • ·)
  initial x := by simp [h.initial]
  eqn y hy := by
    rw [Pi.smul_apply, ← h.eqn y hy]
    rw [left, left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [times_apply, times_apply, ← Matrix.mulVec_smul]
    have g : pd i (c • u) y = c • pd i u y := by
      rw [pd, pd, fderiv_const_smul (h.cd.differentiable one_ne_zero y)]; rfl
    rw [g]

theorem rsmul (h : Sol A G u) (c : ℝ) : Sol A (c • G) (c • u) := by simpa using h.smul c

theorem sub (h : Sol A G u) (g : Sol A G' u') : Sol A (G - G') (u - u') := by
  simpa [sub_eq_add_neg] using h.add (g.rsmul (-1))

theorem sum {ι : Type} {s : Finset ι} {f g : ι → V 4 → E} (h : ∀ i ∈ s, Sol A (f i) (g i)) :
    Sol A (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (A := A))
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

private theorem extend
    (per : PDE.PerOn (Ioo (-3) 3) u)
    (cd : ContDiffOn ℝ 1 u (PDE.slab (Ioo (-3) 3)))
    (init : PDE.slice u start = 0)
    (he : ∀ y : V 4, y 0 ∈ span → left (A y) u y = G y) :
    ∃ v, Sol A G v := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let q (y : V 4) := tx (b (y 0) * y 0) (sp y)
  have qm (y : V 4) : q y ∈ PDE.slab (Ioo (-3) 3) := by
    change q y 0 ∈ Ioo (-3) 3
    simp only [q, tx_zero]
    have h : |b (y 0) * y 0| < 3 := by
      by_cases h : 2 ≤ |y 0|
      · rw [b.zero_of_le_dist (by rwa [dist_zero_right])]; norm_num
      rw [abs_mul, abs_of_nonneg b.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) b.le_one) (by linarith)
    exact abs_lt.mp h
  have qe (y : V 4) (hy : y 0 ∈ span) : u ∘ q =ᶠ[𝓝 y] u := by
    have h : |y 0| < 1 := abs_lt.mpr (by
      have := hy.1; have := hy.2; unfold start at *; constructor <;> linarith)
    filter_upwards [(continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds h)] with z hz
    simp only [Function.comp_apply, q]
    rw [b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hz), one_mul, tx_sp]
  refine ⟨u ∘ q, ?_, ?_, ?_, ?_⟩
  · have cb : ContDiff ℝ 1 b := b.contDiff (n := 1)
    have t : ContDiff ℝ 1 (fun y : V 4 => y 0) := by fun_prop
    exact cd.comp_contDiff (((cb.comp t).mul t).tx contDiff_sp) qm
  · exact .mk fun y _ n => by
      simp only [Function.comp_apply, q, PDE.time_add_latt4, PDE.sp_add_latt4, PDE.tx_add_latt]
      exact per.add_latt4 (qm y) _
  · intro x
    rw [(qe _ (by rw [tx_zero]; exact ⟨le_rfl, by norm_num [start]⟩)).eq_of_nhds]
    exact congrFun init x
  · intro y hy
    rw [← he y hy]
    simp only [left, pd, (qe y hy).fderiv_eq]

theorem exists_sol [PDE.VarSymAPI]
    (pa : PDE.PerOn univ A) (pg : PDE.PerOn univ G)
    (ca : ContDiff ℝ 16 A) (cg : ContDiff ℝ 16 G)
    (s : ∀ y i, (A y i).IsSymm) (pos : ∀ y, PD (A y 0)) :
    ∃ u, Sol A G u := by
  let p (c : ℝ) (y : V 4) : Param := (A y, c • G y)
  let l := 𝓝[>] (0 : ℝ)
  have tp : TendsCOn 16 l p (p 0) (PDE.slab univ) := by
    intro y _
    apply ca.contDiffAt.tendsCAt.prodMk
    exact ((tendsCAt_const (show Tendsto id l (𝓝 0) from tendsto_id.mono_right
      nhdsWithin_le_nhds)).prodMk cg.contDiffAt.tendsCAt).andThen
        ((contDiff_fst.smul contDiff_snd).contDiffAt.tendsCAt)
  have eq : law.resid (p 0) (fun _ => (0 : E)) = (fun _ => 0) := by
    funext y; simp [PDE.VarSymSystem.resid, law, p, pd_const]
  have tg : TendsCOn 16 l (fun _ _ => 0) (law.resid (p 0) (fun _ => (0 : E))) (PDE.slab univ) := by
    rw [eq]; exact fun _ _ => contDiffAt_const.tendsCAt
  have pp (c) : PDE.PerOn univ (p c) := pa.prodMk (pg.comp (c • ·))
  have dom (y) : (p 0 y, (0 : E)) ∈ law.dom := by
    change PD (sym (A y 0)); rw [sym_eq (s y 0)]; exact pos y
  obtain ⟨v, -, ev⟩ := PDE.VarSymAPI.solve law (le_refl 6) isOpen_univ
    (subset_univ (Icc (-3) 3)) (show start ∈ Ioo (-3) 3 from by constructor <;> norm_num [start])
    (pp 0) (.const 0) contDiffOn_const (fun y _ => dom y)
    (d := fun _ _ => 0) tp (fun _ _ => contDiffAt_const.tendsCAt) tg
    (.of_forall fun c => ⟨pp c, by intro _ _; rfl, .const _⟩)
  obtain ⟨c, ⟨pv, cv, -, init, r, -⟩, hc⟩ :=
    (ev.and (show ∀ᶠ c in l, 0 < c from self_mem_nhdsWithin)).exists
  obtain ⟨u, hu⟩ := extend (A := A) (G := c • G) pv (cv.of_le (by norm_num)) init (by
    intro y hy
    apply of_law _ _ _ (s y) (pos y)
    apply r
    change y 0 ∈ Ioo (-3) 3
    exact ⟨lt_of_lt_of_le (by norm_num [start]) hy.1, lt_of_le_of_lt hy.2 (by norm_num)⟩)
  have := hu.rsmul c⁻¹
  rw [inv_smul_smul₀ hc.ne'] at this
  exact ⟨_, this⟩

end Sol

/-! ### Divergence integration -/

private theorem c_slice {F : Type} [TopologicalSpace F] {f : V 4 → F}
    (c : Continuous f) (s : ℝ) : Continuous (fun x => f (tx s x)) :=
  c.comp (continuous_const.tx continuous_id)

private theorem int_d {f g : V 4 → ℝ} (cf : Continuous f) (cg : Continuous g)
    (d : ∀ s x, HasDerivAt (fun t => f (tx t x)) (g (tx s x)) s)
    (s : ℝ) :
    HasDerivAt (fun t => ∫ x, f (tx t x) ∂tvol) (∫ x, g (tx s x) ∂tvol) s := by
  let S := Metric.closedBall s 1
  have c : Continuous (fun z : ℝ × V 3 => g (tx z.1 z.2)) :=
    cg.comp (continuous_fst.tx continuous_snd)
  have k : IsCompact (S ×ˢ (Icc (0 : V 3) 1)) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨b, hb⟩ := k.exists_bound_of_continuousOn c.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (show S ∈ 𝓝 s from Metric.closedBall_mem_nhds s zero_lt_one)
    (.of_forall fun t => (c_slice cf t).aestronglyMeasurable)
    (integrable_tvol (c_slice cf s))
    (F' := fun t x => g (tx t x)) (c_slice cg s).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx t ht => hb (t, x) ⟨ht, hx⟩)
    (integrable_const b)
    (.of_forall fun x t _ => d t x)).2

private theorem int_div {J : Fin 4 → V 4 → ℝ} {f g : V 4 → ℝ}
    (per : ∀ i, PDE.PerOn univ (J i)) (cd : ∀ i, ContDiff ℝ 1 (J i))
    (cf : Continuous f) (cg : Continuous g)
    (d : ∀ s x, HasDerivAt (fun t => f (tx t x)) (g (tx s x)) s)
    (bound : ∀ y : V 4, y 0 ∈ span → (∑ i, pd i (J i) y) ≤ g y) :
    AntitoneOn (fun s => ∫ x, J 0 (tx s x) - f (tx s x) ∂tvol) span := by
  have cp (i) : Continuous (pd i (J i)) := ((cd i).pd (m := 0) _ (by simp)).continuous
  have diff (i) := (cd i).differentiable one_ne_zero
  have der (s : ℝ) : HasDerivAt (fun s => ∫ x, J 0 (tx s x) - f (tx s x) ∂tvol)
      (∫ x, pd 0 (J 0) (tx s x) - g (tx s x) ∂tvol) s :=
    int_d ((cd 0).continuous.sub cf) ((cp 0).sub cg)
      (fun t x => (hasDerivAt_tx_left (diff 0 _)).sub (d t x)) s
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun s _ => (der s).continuousAt.continuousWithinAt)
    (fun s _ => (der s).hasDerivWithinAt) ?_
  intro s hs
  have z (i : Fin 3) : ∫ x, pd i.succ (J i.succ) (tx s x) ∂tvol = 0 := by
    have h : TPer (fun x => J i.succ (tx s x)) := per _ s (mem_univ s)
    simp_rw [← pd_tx_right (diff i.succ _)]
    exact h.integral_pd ((cd _).comp (contDiff_const.tx contDiff_id)) _
  have h := integral_mono
    (f := fun x => ∑ i, pd i (J i) (tx s x))
    (integrable_finsetSum _ (fun i _ => integrable_tvol (c_slice (cp i) s)))
    (integrable_tvol (c_slice cg s))
    (fun x => bound (tx s x) (by rw [tx_zero]; exact interior_subset hs))
  rw [integral_finsetSum _ (fun i _ => integrable_tvol (c_slice (cp i) s)),
    Fin.sum_univ_succ] at h
  rw [integral_sub (integrable_tvol (c_slice (cp _) s)) (integrable_tvol (c_slice cg s)),
    sub_nonpos]
  simpa [z] using h

/-! ### Crossing estimate -/

def contract (a : Current) (ξ : V 4) : Mat := ∑ i, ξ i • a i

def div (A : V 4 → Current) (y : V 4) : Mat :=
  ∑ i, pd i (fun z => A z i) y

structure Control (A : V 4 → Current) (h : V 4 → ℝ) (L : ℝ) : Prop where
  cd : ContDiff ℝ 16 A
  per : PDE.PerOn univ A
  sym (y : V 4) (i : Fin 4) : (A y i).IsSymm
  cd_h : ContDiff ℝ 16 h
  per_h : PDE.PerOn univ h
  diff_h (y : V 4) : pd 0 h y = 1
  range_h (y : V 4) (hy : y 0 ∈ span) : |h y| ≤ 3 / 5
  large : 1 ≤ L
  size : ‖dot‖ ≤ L
  coercive (y : V 4) (v : E) : ‖v‖^2 ≤ L * form (A y 0) v v
  cross (y : V 4) (v : E) :
    ‖v‖^2 ≤ L * form (contract (A y) (fun i => pd i h y)) v v
  divergence (y : V 4) (v : E) : form (div A y) v v ≤ L * ‖v‖^2

structure Pulse (P Q : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ 16 P
  reg : ContDiff ℝ 1 Q
  diff (t : ℝ) : HasDerivAt Q (P t) t
  pos (t : ℝ) : 0 ≤ P t
  val (t : ℝ) (ht : |t| ≤ 3 / 5) : Q t ∈ Icc 0 2

private def flow (A : V 4 → Current) (u : V 4 → E) (i : Fin 4) (y : V 4) : ℝ :=
  form (A y i) (u y) (u y)

variable {h : V 4 → ℝ} {L : ℝ}

section

variable (c : Control A h L) (sol : Sol A G u)
include c

private theorem cA (i) : ContDiff ℝ 1 (fun y => A y i) :=
  (contDiff_pi.mp c.cd i).of_le (by norm_num)

include sol

private theorem flow_cd (i) : ContDiff ℝ 1 (flow A u i) := by
  unfold flow; simp only [form_apply]
  exact (dot.contDiff.comp ((times.contDiff.comp (cA c i)).clm_apply sol.cd)).clm_apply sol.cd

private theorem flow_pd (i) (y : V 4) :
    pd i (flow A u i) y =
      2 * dot (times (A y i) (pd i u y)) (u y) +
      form (pd i (fun z => A z i) y) (u y) (u y) := by
  have da := (cA c i).differentiable one_ne_zero y
  have dt := times.differentiableAt.comp y da
  have du := sol.cd.differentiable one_ne_zero y
  have de := dt.clm_apply du
  have sym := form_sym (c.sym y i) (u y) (pd i u y)
  unfold flow; simp only [form_apply] at sym ⊢
  erw [pd_clm_apply (dot.differentiableAt.comp y de) du, pd_clm_comp dot de,
    pd_clm_apply dt du, pd_clm_comp times da]
  simp only [Function.comp_apply, map_add, add_apply]
  rw [sym]; ring

private theorem flow_div (y : V 4) (hy : y 0 ∈ span) :
    (∑ i, pd i (flow A u i) y) =
      2 * dot (G y) (u y) + form (div A y) (u y) (u y) := by
  simp_rw [flow_pd c sol]
  rw [← sol.eqn y hy, left, div]
  simp only [map_sum, sum_apply, Finset.sum_add_distrib, Finset.mul_sum]

end

private def weight (L : ℝ) (Q : ℝ → ℝ) (h : V 4 → ℝ) (y : V 4) : ℝ :=
  Real.exp (-(L ^ 2) * (y 0 - start + Q (h y)))

private theorem chain {f : V 4 → ℝ} {y : V 4} (d : DifferentiableAt ℝ f y)
    {g : ℝ → ℝ} {g' : ℝ} (e : HasDerivAt g g' (f y)) (i) :
    pd i (g ∘ f) y = pd i f y * g' := by
  rw [pd_comp e.differentiableAt d, e.hasFDerivAt.fderiv]; rfl

variable {P Q : ℝ → ℝ}

section

variable (c : Control A h L) (p : Pulse P Q)
include c p

private theorem weight_cd : ContDiff ℝ 1 (weight L Q h) :=
  (contDiff_const.mul (((contDiff_apply ℝ ℝ 0).sub contDiff_const).add
    (p.reg.comp (c.cd_h.of_le (by norm_num))))).exp

private theorem weight_bd (y : V 4) (hy : y 0 ∈ span) :
    weight L Q h y ∈ Icc (Real.exp (-(3 * L ^ 2))) 1 := by
  have hy' : y 0 - start ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr hy.1, by have := hy.2; unfold start; linarith⟩
  obtain ⟨n, b⟩ := p.val _ (c.range_h y hy)
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_one_iff.mpr ?_⟩
  · rw [mul_comm 3, ← neg_mul]
    exact mul_le_mul_of_nonpos_left (by linarith [hy'.2]) (neg_nonpos.mpr (sq_nonneg _))
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (add_nonneg hy'.1 n)

private theorem weight_pd (i) (y : V 4) :
    pd i (weight L Q h) y =
      -(L ^ 2) * ((if 0 = i then 1 else 0) + pd i h y * P (h y)) * weight L Q h y := by
  have dt := differentiableAt_apply (𝕜 := ℝ) 0 y
  have dh := c.cd_h.differentiable (by norm_num) y
  have dq := (p.diff _).differentiableAt.comp y dh
  have ds := dt.sub (differentiableAt_const start)
  have d := (differentiableAt_const (-(L ^ 2))).mul (ds.add dq)
  erw [chain d (Real.hasDerivAt_exp _), pd_mul (differentiableAt_const _) (ds.add dq),
    pd_add ds dq, pd_sub dt (differentiableAt_const _), pd_const, pd_const, pd_proj,
    chain dh (p.diff _), zero_mul, zero_add, sub_zero]
  rfl

private theorem dot_bound {y : V 4} {b : ℝ} (hb : ‖G y‖ ≤ P (h y) * b) (v : E) :
    2 * dot (G y) v ≤ L * P (h y) * (‖v‖^2 + b ^ 2) := by
  have l := zero_le_one.trans c.large
  calc
    _ ≤ 2 * (L * (P (h y) * b) * ‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (le_abs_self _).trans ((dot.le_opNorm₂ _ _).trans ?_)
      gcongr; exact c.size
    _ = L * P (h y) * (2 * b * ‖v‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖v‖-b)]) (mul_nonneg l (p.pos _))

private theorem weight_div (sol : Sol A G u)
    (y : V 4) (hy : y 0 ∈ span)
    {b : ℝ} (hb : ‖G y‖ ≤ P (h y) * b) :
    (∑ i, pd i (weight L Q h * flow A u i) y) ≤ L * P (h y) * b ^ 2 := by
  have one (i) : pd i (weight L Q h * flow A u i) y =
      weight L Q h y * (pd i (flow A u i) y -
        (L ^ 2 * (if 0 = i then flow A u i y else 0) +
           (P (h y) * L ^ 2) * (pd i h y * flow A u i y))) := by
    rw [pd_mul ((weight_cd c p).differentiable one_ne_zero y)
      ((flow_cd c sol i).differentiable one_ne_zero y), weight_pd c p]
    split <;> ring
  simp only [one, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [flow_div c sol y hy]
  have l := zero_le_one.trans c.large
  have lp := mul_nonneg l (p.pos (h y))
  refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left (mul_nonneg lp (sq_nonneg b)) (weight_bd c p y hy).2)
  have e : (∑ i, pd i h y * flow A u i y) =
      form (contract (A y) (fun i => pd i h y)) (u y) (u y) := by
    simp only [contract, flow, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [e]; unfold flow
  linarith only [dot_bound c p hb (u y), c.divergence y (u y),
    mul_le_mul_of_nonneg_left (c.coercive y (u y)) l,
    mul_le_mul_of_nonneg_left (c.cross y (u y)) lp]

/-- Pulse energy bound, independent of the concentration of the pulse. -/
theorem energy (sol : Sol A G u)
    {b : V 3 → ℝ} (cb : Continuous b)
    (hb : ∀ y : V 4, y 0 ∈ span → ‖G y‖ ≤ P (h y) * b (sp y))
    {s : ℝ} (hs : s ∈ span) :
    (∫ x, ‖u (tx s x)‖^2 ∂tvol) ≤
      2 * L ^ 2 * Real.exp (3 * L ^ 2) * ∫ x, b x ^2 ∂tvol := by
  let J i := weight L Q h * flow A u i
  let F (y : V 4) := L * Q (h y) * b (sp y) ^ 2
  let R (y : V 4) := L * P (h y) * b (sp y) ^ 2
  have cJ (i) : ContDiff ℝ 1 (J i) := (weight_cd c p).mul (flow_cd c sol _)
  have per (i) : PDE.PerOn univ (J i) := .mk fun y hy n => by
    simp only [J, Pi.mul_apply, weight, flow, PDE.time_add_latt4, c.per.add_latt4 hy,
      c.per_h.add_latt4 hy, sol.per.add_latt4 hy]
  have cb' := (cb.comp (continuous_sp (n := 3))).pow 2
  have cf : Continuous F :=
    (continuous_const.mul (p.reg.continuous.comp c.cd_h.continuous)).mul cb'
  have cr : Continuous R :=
    (continuous_const.mul (p.cd.continuous.comp c.cd_h.continuous)).mul cb'
  have d (t : ℝ) (x) : HasDerivAt (fun s => F (tx s x)) (R (tx t x)) t := by
    have e := hasDerivAt_tx_left (c.cd_h.differentiable (by norm_num) (tx t x))
    rw [c.diff_h] at e
    simp only [F, R, sp_tx]
    have a := (p.diff _).comp t e
    rw [mul_one] at a
    exact (a.const_mul L).mul_const _
  have initial : start ∈ span := ⟨le_rfl, by norm_num [start]⟩
  have debt := int_div per cJ cf cr d (fun y hy => weight_div c p sol y hy (hb y hy))
    initial hs hs.1
  have l := zero_le_one.trans c.large
  have out : ∫ x, J 0 (tx s x) ∂tvol ≤ ∫ x, F (tx s x) ∂tvol := by
    rw [← sub_nonpos, ← integral_sub (integrable_tvol (c_slice (cJ 0).continuous _))
      (integrable_tvol (c_slice cf _))]
    exact debt.trans (integral_nonpos fun x => by
      simp [J, flow, sol.initial, F]
      exact mul_nonneg (mul_nonneg l
        (p.val _ (c.range_h _ (by rwa [tx_zero]))).1) (sq_nonneg _))
  have r : ∫ x, J 0 (tx s x) ∂tvol ≤ L * 2 * ∫ x, b x ^ 2 ∂tvol := by
    rw [← integral_const_mul]
    refine out.trans (integral_mono (integrable_tvol (c_slice cf _))
      ((integrable_tvol (cb.pow 2)).const_mul _) fun x => ?_)
    simp only [F, sp_tx]
    gcongr
    exact (p.val _ (c.range_h _ (by rwa [tx_zero]))).2
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (-(3 * L ^ 2)))).mp
  calc
    _ ≤ L * ∫ x, J 0 (tx s x) ∂tvol := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_mono
        ((integrable_tvol ((c_slice sol.cd.continuous s).norm.pow 2)).const_mul _)
        ((integrable_tvol (c_slice (cJ 0).continuous s)).const_mul _) (fun x => by
          simp only [J, Pi.mul_apply]
          rw [mul_left_comm]
          exact mul_le_mul (weight_bd c p _ (by rwa [tx_zero])).1
            (c.coercive _ _) (sq_nonneg _) (Real.exp_pos _).le)
    _ ≤ _ := (mul_le_mul_of_nonneg_left r l).trans_eq (by
      rw [Real.exp_neg]; field_simp)

end

theorem Control.pd (c : Control A h L) (y : V 4) : PD (A y 0) := by
  intro v hv
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (c.coercive y v))
    (zero_le_one.trans c.large)

end Flux
end

/-!
# From two-slicing forcing to a tilted estimate

Resolve a forcing field, which is weakly priced, into pulses on its own
slicing, up to a uniformly tiny error (`playback_ok`):

* Use a smooth time partition of width dt to freeze the field at sample times.
* Also project the frozen spatial data to a finite Fourier box.

For a single pulse (normalized at height O(1/dt)), there is a linear
solution operator on its spatial Fourier data, by existence. After
recording the solution on the tilted slice, in spatial Fourier variables,
this operator has controlled norm by energy (`price`). Thus the sum of
responses has strong price by definition of the weak price (`answer`).
And a solution driven by a uniformly tiny forcing has negligible price
(also by energy).

We allow forcing terms on two clocks simultaneously (`transfer`).
The key point is that each clock has its own time grid: we don't have to
estimate a horizontal pulse as a tilted one or vice versa.
-/

section

open Ultra Stat Micro
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

namespace Flux
open scoped FilterAll

open MeasureTheory _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff

section

open Real

private def bump (s : ℝ) := smoothTransition s - smoothTransition (s - 1)

private def ink (s : ℝ) := ∫ t in s - 1..s, smoothTransition t

private theorem ink_der (s : ℝ) : HasDerivAt ink (bump s) s := by
  have c := smoothTransition.continuous
  have d := intervalIntegral.integral_hasFDerivAt (c.intervalIntegrable (s - 1) s)
    (c.stronglyMeasurableAtFilter _ _) (c.stronglyMeasurableAtFilter _ _)
    c.continuousAt c.continuousAt
  have := d.comp_hasDerivAt s (f := fun x => (x - 1, x))
    (((hasDerivAt_id s).sub_const 1).prodMk (hasDerivAt_id s))
  simp at this
  exact this

private theorem ink_bd (s : ℝ) : ink s ∈ Icc 0 2 := by
  have le : s - 1 ≤ s := by linarith
  refine ⟨intervalIntegral.integral_nonneg le (fun u _ => smoothTransition.nonneg _), ?_⟩
  refine (intervalIntegral.integral_mono le
    (smoothTransition.continuous.intervalIntegrable _ _) intervalIntegrable_const
    (fun u => smoothTransition.le_one u)).trans ?_
  simp

private theorem bump_cd : ContDiff ℝ 16 bump := by
  have c : ContDiff ℝ 16 smoothTransition := smoothTransition.contDiff (n := 16)
  exact c.sub (c.comp (contDiff_id.sub contDiff_const))

private theorem ink_cd : ContDiff ℝ 1 ink := by
  rw [contDiff_one_iff_deriv, show deriv ink = bump by exact funext fun s => (ink_der s).deriv]
  exact ⟨fun s => (ink_der s).differentiableAt, bump_cd.continuous⟩

variable [Stat.Freq] [UIdx]

def time (j : ℕ) : ℝ := -1 + j * dt

private def localTime (j : ℕ) (s : ℝ) := (s + 1) / dt - j

private def wave (j : ℕ) (s : ℝ) := bump (localTime j s) / dt

private def primitive (j : ℕ) (s : ℝ) := ink (localTime j s)

private theorem pulse (j : ℕ) : Pulse (wave j) (primitive j) where
  cd :=
    (bump_cd.comp (((contDiff_id.add contDiff_const).div_const _).sub contDiff_const)).div_const _
  reg := ink_cd.comp (((contDiff_id.add contDiff_const).div_const _).sub contDiff_const)
  diff t := by
    have d : HasDerivAt (localTime j) (1 / dt) t :=
      (((hasDerivAt_id t).add_const 1).div_const dt).sub_const _
    have := (ink_der _).comp t d
    rw [← mul_div_assoc, mul_one] at this
    exact this
  pos _ := div_nonneg (sub_nonneg.mpr (smoothTransition.monotone (by linarith))) dt_pos.le
  val _ _ := ink_bd _

private theorem wave_ne {j : ℕ} {s : ℝ} (h : wave j s ≠ 0) :
    |s - time j| ≤ 2 * dt := by
  have m : 0 < localTime j s := by
    by_contra! m
    apply h
    rw [wave, bump, smoothTransition.zero_of_nonpos m,
        smoothTransition.zero_of_nonpos (by linarith)]
    simp
  have k : localTime j s < 2 := by
    by_contra! k
    apply h
    rw [wave, bump, smoothTransition.one_of_one_le (by linarith),
        smoothTransition.one_of_one_le (by linarith)]
    simp
  have e : s - time j = localTime j s * dt := by
    rw [time, localTime, sub_mul, div_mul_cancel₀ _ dt_pos.ne']; ring
  rw [e, abs_of_pos (mul_pos m dt_pos)]
  exact mul_le_mul_of_nonneg_right k.le dt_pos.le

private theorem wave_sum {s : ℝ} (hs : |s| ≤ 3 / 5) (d : dt ≤ 2 / 5) :
    ∑ j ∈ ticks, dt * wave j s = 1 := by
  have e (j) : dt * wave j s =
      smoothTransition (localTime j s) - smoothTransition (localTime (j + 1) s) := by
    rw [wave, mul_div_cancel₀ _ dt_pos.ne', bump]
    simp [localTime, sub_sub]
  simp_rw [e]
  rw [ticks, Finset.sum_range_sub' (fun j => smoothTransition (localTime j s)),
    smoothTransition.one_of_one_le, smoothTransition.zero_of_nonpos, sub_zero]
  · rw [localTime, sub_nonpos, div_le_iff₀ dt_pos, steps_dt]
    linarith [(abs_le.mp hs).2]
  · rw [localTime, Nat.cast_zero, sub_zero, le_div_iff₀ dt_pos]
    linarith [(abs_le.mp hs).1]

end

/-! ### Response -/

variable {ι : Type} [Fintype ι]

abbrev Link (ι : Type) := Matrix (Fin 4) ι ℂ

def source (M : V 4 → Link ι) : Film4 ι →ₗ[ℂ] (V 4 → E) :=
  LinearMap.pi fun y => (M y).mulVecLin ∘ₗ LinearMap.proj y

theorem source_apply (M : V 4 → Link ι) (f : Film4 ι) (y : V 4) :
    source M f y = M y *ᵥ f y := rfl

structure Connected (M : V 4 → Link ι) (C : ℝ) : Prop where
  cd : ContDiff ℝ 16 M
  per : PDE.PerOn univ M
  pos : 0 ≤ C
  bound (y : V 4) (v : ι → ℂ) : ‖M y *ᵥ v‖ ≤ C * ‖v‖

section

variable {A : V 4 → Current}

private theorem responses {X : Type} [AddCommGroup X] [Module ℂ X]
    (g : X →ₗ[ℂ] (V 4 → E)) (h : ∀ x, ∃ u, Sol A (g x) u) :
    ∃ R : X →ₗ[ℂ] (V 4 → E), ∀ x, Sol A (g x) (R x) := by
  let B : Submodule ℂ (X × (V 4 → E)) := {
    carrier := {z | Sol A (g z.1) z.2}
    zero_mem' := show Sol A (g 0) 0 by rw [map_zero]; exact .zero
    add_mem' := fun {x y} hx hy => show Sol A (g (x.1 + y.1)) _ by rw [map_add];exact Sol.add hx hy
    smul_mem' := fun c x hx => show Sol A (g (c • x.1)) _ by rw [map_smul];exact Sol.smul hx _
  }
  let f := LinearMap.fst _ _ _ ∘ₗ B.subtype
  have surj (x) : ∃ z, f z = x := by obtain ⟨u, hu⟩ := h x; exact ⟨⟨(x, u), hu⟩, rfl⟩
  obtain ⟨i, e⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  refine ⟨LinearMap.snd _ _ _ ∘ₗ B.subtype ∘ₗ i, fun x => ?_⟩
  have hi : Sol A (g (f (i x))) (i x).val.2 := (i x).property
  rwa [show f (i x) = x from DFunLike.congr_fun e x] at hi

variable [Freq] [UIdx]

private def burst (h : V 4 → ℝ) (j : ℕ) : FSeq 3 ι →ₗ[ℂ] Film4 ι where
  toFun z y := wave j (h y) • render capFreq z (sp y)
  map_add' z z' := by funext; simp [smul_add]
  map_smul' c z := by funext; simp; rw [mul_left_comm]

private theorem render_cd (z : FSeq 3 ι) : ContDiff ℝ 16 (render capFreq z) := by
  let w := projOp (portBox capFreq) z
  have f : FinSupp w := Supported.finSupp (fun _ h => projOp_notMem _ h) (portBox_finite _)
  rw [render, LinearMap.comp_apply]
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ 16 (synth (pr i w))
  have g : (Function.support (pr i w)).Finite := f.pr i
  rw [show synth (pr i w) = _ from funext (synth_sum g.toFinset (by simp))]
  exact ContDiff.sum fun p _ => (contDiff_osc p).mul contDiff_const

variable {M : V 4 → Link ι} {h : V 4 → ℝ} {L C : ℝ}

private abbrev Player (ι) := (FSeq 3 ι →ₗ[ℂ] (V 4 → E))

private theorem play [PDE.VarSymAPI] (c : Control A h L) (m : Connected M C)
    (j : ℕ) :
    ∃ R : Player ι, ∀ z, Sol A (source M (burst h j z)) (R z) := by
  apply responses (source M ∘ₗ burst h j)
  intro z
  have per : TPer (render capFreq z) := by rw [render]; exact tper_vsynth _
  change ∃ u, Sol A (fun y => M y *ᵥ (wave j (h y) • render capFreq z (sp y))) u
  apply Sol.exists_sol c.per _ c.cd _ c.sym c.pd
  · exact .mk fun y hy n => by
      have pp : PDE.IsPeriodic (render capFreq z) := per
      rw [m.per.add_latt4 hy, c.per_h.add_latt4 hy, PDE.sp_add_latt4, pp.add_latt]
  · simp only [← Desk.vmul_apply]
    exact (Desk.vmul.contDiff.comp m.cd).clm_apply
      (((pulse j).cd.comp c.cd_h).smul ((render_cd z).comp contDiff_sp))

end

private theorem int_le {f : V 3 → ι → ℂ} (cf : Continuous f) {r : ℝ}
    (h : Ball 1 (vanalyze f) r) :
    ∫ x, ‖f x‖^2 ∂tvol ≤ r ^ 2 := by
  have ih := ((ball_vanalyze_iff (memLp_tvol cf _)).mp h).2
  refine le_trans (integral_mono (integrable_tvol (cf.norm.pow 2)) ?_ ?_) ih
  · exact integrable_tvol (by fun_prop)
  · intro x
    rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun i => ?_)
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖f x j‖) (Finset.mem_univ i)

private def gain (L : ℝ) := Real.sqrt (4 * (2 * L ^ 2 * Real.exp (3 * L ^ 2)))

private theorem recording {A : V 4 → Current} {h : V 4 → ℝ} {L : ℝ} (c : Control A h L)
    {P Q : ℝ → ℝ} (p : Pulse P Q) {G u : V 4 → E} (sol : Sol A G u)
    {b : V 3 → ℝ} (cb : Continuous b)
    (hb : ∀ y : V 4, y 0 ∈ span → ‖G y‖ ≤ P (h y) * b (sp y))
    {r : ℝ} (hr : 0 ≤ r) (ih : ∫ x, b x ^ 2 ∂tvol ≤ r ^ 2)
    {s : ℝ} (hs : s ∈ span) :
    Ball 1 (vanalyze (snap s u)) (gain L * r) := by
  have cu : Continuous (snap s u) := sol.cd.continuous.comp (continuous_const.tx continuous_id)
  rw [ball_vanalyze_iff (memLp_tvol cu _), gain, mul_pow, Real.sq_sqrt (by positivity),
    mul_assoc 4 _ (r ^ 2)]
  refine ⟨by positivity, le_trans ?_ (mul_le_mul_of_nonneg_left
    ((energy c p sol cb hb hs).trans (mul_le_mul_of_nonneg_left ih (by positivity))) (by simp))⟩
  rw [← integral_const_mul]
  refine integral_mono (integrable_tvol (continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp cu).norm.pow _)))
    ((integrable_tvol (cu.norm.pow 2)).const_mul _) fun x => ?_
  calc
    _ ≤ ∑ _i : Fin 4, ‖snap s u x‖^2 := Finset.sum_le_sum fun i _ => by
      gcongr; exact norm_le_pi_norm _ _
    _ = _ := by simp; rfl

private theorem price [Freq] [UIdx] {A : V 4 → Current} {M : V 4 → Link ι} {h : V 4 → ℝ}
    {L C : ℝ} (c : Control A h L) (m : Connected M C)
    {j : ℕ} {R : Player ι}
    (sol : ∀ z, Sol A (source M (burst h j z)) (R z))
    {s : ℝ} (hs : s ∈ span) :
    Bd 1 1 (vanalyze ∘ₗ snap s ∘ₗ R) (gain L * C) where
  nonneg := mul_nonneg (Real.sqrt_nonneg _) m.pos
  ap {z r} hz := by
    rw [mul_assoc]
    refine recording c (pulse j) (sol z)
      (b := fun x => C * ‖render capFreq z x‖)
      (continuous_const.mul (render_cd z).continuous.norm) ?_ (mul_nonneg m.pos hz.nonneg) ?_ hs
    · intro y _
      rw [source_apply]
      exact (m.bound _ _).trans (by
        change C * ‖wave j _ • render capFreq z _‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((pulse j).pos _), mul_left_comm])
    · simp only [mul_pow, integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (int_le (render_cd z).continuous (by rw [vanalyze_render]; exact hz.proj _)) (sq_nonneg _)

variable [Freq]

/-! ### Approximate reconstruction -/

private def sample [UIdx] (f : Film4 ι) (j : ℕ) := vanalyze (snap (time j) f)

private def playback [UIdx] (h : V 4 → ℝ) (f : Film4 ι) : Film4 ι :=
  dt • ∑ j ∈ ticks, burst h j (sample f j)

variable {h : Hy (V 4 → ℝ)} {f : Hy (Film4 ι)}

private theorem sample_ok [PacketAPI] (hf : Low (N ^ 10) f)
    {s : Hy ℝ} {j : Hy ℕ} (ne : Ev (wave j s ≠ 0))
    (x : Hy (V 3)) :
    Tiny ‖f (tx s x) - render capFreq (sample f j) x‖ := by
  have safe : Safe (snap (time j) f) := (hf.slice _).safe roof_scale
  have b := (render_approx safe).1.symm x
  simp only [dist_eq_norm] at b
  have d : s - time j ≲[poly] dt := by
    exact poly.of_bound ⟨2, by norm_num, filter_all _ => by rw [abs_dt];exact wave_ne ¡ne⟩
  have a := dt_tiny.of_bound ((time_lip hf.reg (time j) s x).trans d)
  apply (a.add b).of_bound
  exact poly.of_bound (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le_norm_sub_add_norm_sub _ _ _)))

private theorem uniform_error {α : Type} [Nonempty α] (S : Hy (α → Prop)) (F : Hy (α → ℝ))
    (hf : ∀ a : Hy α, Ev (S a) → Tiny (F a)) :
    ∃ b : Hy ℝ, Tiny b ∧ Ev (0 < b) ∧ Ev (∀ a, S a → |F a| ≤ b) := by
  obtain ⟨b, t, p, e⟩ := GRel.uniform (R := poly.Little) S F (fun _ => 1)
    (fun a ha => Or.inr (hf a ha))
  exact ⟨b, t.elim Tiny.of_zero id, p, by simpa using e⟩

private theorem playback_ok [PacketAPI] (hf : Low (N ^ 10) f)
    (y : Hy (V 4)) (r : Ev (|h y| ≤ 3 / 5)) :
    Tiny ‖f (tx (h y) (sp y)) - playback h f y‖ := by
  obtain ⟨b, t, -, e⟩ := uniform_error (fun j => wave j (h y) ≠ 0)
    (fun j => ‖f (tx (h y) (sp y)) - render capFreq (sample f j) (sp y)‖)
    (fun j ne => sample_ok hf ne (sp y))
  simp only [abs_norm] at e
  have d : Ev (dt ≤ 2 / 5) := by
    filter_upwards [(dt_tiny.mul_left (x := 3) (by fgrow [])).strict.lt] with _ m
    rw [abs_mul, abs_dt] at m
    norm_num at m; linarith
  apply t.of_bound
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [d, r, e] with _ d r e
  let w (j : ℕ) := dt * wave j (h y)
  let v := f (tx (h y) (sp y))
  let u (j) := render capFreq (sample f j) (sp y)
  have ws : ∑ j ∈ ticks, w j = 1 := wave_sum r d
  have eq : v - playback h f y = ∑ j ∈ ticks, w j • (v - u j) := by
    simp only [playback, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ws, one_smul,
      Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
    simp only [w, mul_smul]
    rfl
  rw [eq]
  calc
    _ ≤ ∑ j ∈ ticks, ‖w j • (v - u j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ ticks, w j * b := by
      apply Finset.sum_le_sum; intro j _
      have p : 0 ≤ w j := mul_nonneg dt_pos.le ((pulse j).pos _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p]
      by_cases g : wave j (h y) = 0
      · simp [w, g]
      · exact mul_le_mul_of_nonneg_left (e j g) p
    _ = _ := by rw [← Finset.sum_mul, ws, one_mul]

variable {P I : Hy Type} {m : Family (Mask I)} {x : Bool} {B : Hy ℝ}
    {A : Hy (V 4 → Current)} {M : Hy (V 4 → Link ι)}

def Controlled (A : Hy (V 4 → Current)) (h : Hy (V 4 → ℝ)) : Prop :=
  ∃ L : Hy ℝ, L ≲[sharp] 1 ∧ Ev (Control A h L)

def Joined (M : Hy (V 4 → Link ι)) : Prop :=
  ∃ C : Hy ℝ, C ≲[sharp] 1 ∧ Ev (Connected M C)

omit [Freq] in
private theorem gain_cost {L : Hy ℝ} (l : L ≲[sharp] 1) : gain L ≲[sharp] 1 := by
  have g : Real.exp (3 * L ^ 2) ≲[sharp] 1 := sharp_exp (by fgrow [l])
  unfold gain; fgrow [l, g]

private theorem answer [Later] [PDE.VarSymAPI]
    (c : Controlled A h) (k : Joined M)
    {f : Family (P × I → Film4 ι)} (hf : WeakField m x f B) :
    ∃ v : Family (P × I → V 4 → E),
      (∀ i : Family (P × I), Ev (Sol A (source M (playback h (f i))) (v i))) ∧
      (∀ s : Hy ℝ, Ev (s ∈ span) →
        (masked subpow m x).FieldCost (fun i => snap s (v i)) B) := by
  obtain ⟨L, l, c⟩ := c
  obtain ⟨C, v, k⟩ := k
  have ex : Ev (∃ R : ℕ → Player ι, ∀ j z, Sol A (source M (burst h j z)) (R j z)) := by
    filter_upwards [c, k] with _ c k
    exact Classical.skolem.mp (play c k)
  obtain ⟨R, hr⟩ := ev_exists.mp ex
  refine ⟨(fun i => dt • ∑ j ∈ ticks, R j (sample (f i) j)), ?_, ?_⟩
  · intro i
    filter_upwards [hr] with _ hr
    rw [playback, LinearMap.map_smul_of_tower, map_sum]
    exact (Sol.sum fun j _ => hr j _).rsmul dt
  · intro s hs
    apply (hf.array.integrate (fun j => vanalyze ∘ₗ snap s ∘ₗ R j) (-1) ?_).congr
    · exact .of_forall (by
        intro
        funext i; dsimp only
        rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, map_sum, map_sum,
          Pi.smul_apply, Finset.sum_apply]
        rfl)
    · intro j _
      refine ⟨gain L * C, ?_, ?_⟩
      · filter_upwards [c, k, hr, hs] with _ c k hr hs
        exact price c k (hr j) hs
      · fgrow [gain_cost l, v, sharp_le]

omit [Freq] in
private theorem quiet_pulse : Pulse (fun _ => 1) (fun t => t + 1) where
  cd := contDiff_const
  reg := contDiff_id.add contDiff_const
  diff t := (hasDerivAt_id t).add_const 1
  pos _ := zero_le_one
  val t h := by obtain ⟨a, b⟩ := abs_le.mp h; constructor <;> linarith

private theorem quiet [Later] (c : Controlled A h)
    {G u : Hy (V 4 → E)} (sol : Ev (Sol A G u))
    (e : ∀ y : Hy (V 4), Ev (y 0 ∈ span) → Tiny ‖G y‖)
    {s : Hy ℝ} (hs : Ev (s ∈ span)) :
    Dust (vanalyze (snap s u)) := by
  obtain ⟨L, l, c⟩ := c
  obtain ⟨b, t, p, g⟩ := uniform_error (fun y => y 0 ∈ span) (fun y => ‖G y‖) e
  simp only [abs_norm] at g
  refine ⟨gain L * b, ?_, Or.inr (t.mul_left ((gain_cost l).mono (sharp_le.trans subpow_le_poly)))⟩
  filter_upwards [c, sol, p, g, hs] with _ c sol p g hs
  exact recording c quiet_pulse sol continuous_const (b := fun _ => b)
    (by simpa using g) p.le (by simp) hs

def place (h : V 4 → ℝ) (f : Film4 ι) : Film4 ι :=
  fun y => f (tx (h y) (sp y))

private theorem mismatch [Later] [PacketAPI] (c : Controlled A h) (k : Joined M)
    (hf : Low (N ^ 10) f) {y : Hy (V 4)} (hy : Ev (y 0 ∈ span)) :
    Tiny ‖source M (place h f) y - source M (playback h f) y‖ := by
  obtain ⟨_, -, c⟩ := c
  obtain ⟨C, v, k⟩ := k
  simp only [source_apply, ← Matrix.mulVec_sub]
  apply ((playback_ok (h := h) hf y (filter_all _ => (¡c).range_h y ¡hy)).mul_left
    (x := C) (v.mono (sharp_le.trans subpow_le_poly))).of_bound
  exact .of_le (.of_forall (norm_nonneg _)) (filter_all _ => (¡k).bound _ _)

private theorem two [Later] [PDE.VarSymAPI] [PacketAPI]
    {k : Hy (V 4 → ℝ)}
    (ch : Controlled A h) (ck : Controlled A k) (cm : Joined M)
    {f g : Family (P × I → Film4 ι)}
    (hf : WeakField m x f B) (lf : ∀ i : Family (P × I), Low (N ^ 10) (f i))
    (hg : WeakField m x g B) (lg : ∀ i : Family (P × I), Low (N ^ 10) (g i))
    {u : Family (P × I → V 4 → E)}
    (sol : ∀ i : Family (P × I),
      Ev (Sol A (source M (place h (f i) + place k (g i))) (u i)))
    {s : Hy ℝ} (hs : Ev (s ∈ span)) :
    (masked subpow m x).FieldCost (fun i => snap s (u i)) B := by
  obtain ⟨v, sv, pv⟩ := answer ch cm hf
  obtain ⟨w, sw, pw⟩ := answer ck cm hg
  have r : (masked subpow m x).FieldCost (fun i => snap s (u i - (v i + w i))) B := by
    refine Tariff.Cost.free hf.tame fun i =>
      quiet (G := source M (place h (f i) + place k (g i)) -
        (source M (playback h (f i)) + source M (playback k (g i))))
        ch (filter_all _ => (¡(sol i)).sub ((¡(sv i)).add ¡(sw i))) ?_ hs
    intro y hy
    apply ((mismatch ch cm (lf i) hy).add (mismatch ck cm (lg i) hy)).of_bound
    refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
    intro
    rw [map_add, Pi.sub_apply, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact norm_add_le _ _
  apply (r.add ((pv s hs).add (pw s hs))).congr
  exact .of_forall (by intro; funext i; simp)

omit [Freq] in
theorem per_slabs {F : Type} {u : V 4 → F} (p : TPer u) : PDE.PerOn univ u := by
  intro t _ x n
  let a : Λ 4 := Fin.cons 0 n
  change u (tx t (x + PDE.latt n)) = _
  rw [PDE.tx_add_latt, show PDE.latt4 n = grid a from by
    ext i; cases i using Fin.cases <;> simp [PDE.latt4, grid, a, PDE.latt]]
  exact p _ _

omit [Freq] in
private theorem snap_round {u : V 4 → E} (p : TPer u) (s : ℝ) :
    snap (s - round s) u = snap s u := by
  funext x
  let a : Λ 4 := Fin.cons (-round s) 0
  rw [show snap (s - round s) u x = u (tx (s - round s) x) from rfl,
    show tx (s - round s) x = tx s x + grid a from by
      ext i; cases i using Fin.cases <;> simp [grid, a, sub_eq_add_neg]]
  exact p _ _

/-- Forcing on two clocks. The force is the sum of two fields sampled
at the two clock times, with the spatial variable unchanged, and then
multiplied by a matrix. Each field is weakly priced on its own slicing.
A periodic solution that vanishes on the initial slice has strong price. -/
theorem transfer [Later] [PDE.VarSymAPI] [PacketAPI] [∀ [UIdx], Nonempty (P × I)]
    {k : Hy (V 4 → ℝ)}
    (ch : Controlled A h) (ck : Controlled A k) (cm : Joined M)
    {f g : Family (P × I → Film4 ι)}
    (hf : WeakField m x f B) (lf : ∀ i : Family (P × I), Low (N ^ 10) (f i))
    (hg : WeakField m x g B) (lg : ∀ i : Family (P × I), Low (N ^ 10) (g i))
    {u : Family (P × I → V 4 → E)}
    (per : ∀ i : Family (P × I), Ev (TPer (u i)))
    (sol : ∀ i : Family (P × I),
      Ev (Sol A (source M (place h (f i) + place k (g i))) (u i))) :
    (masked subpow m x).SliceCost u B := by
  intro s
  apply (two ch ck cm hf lf hg lg sol (s := s - round s)
    (.of_forall (by
      intro
      simpa [span, start, neg_div] using (abs_le.mp (abs_sub_round s))))).congr
  exact (ev_forall'.mpr per).mono (fun p => funext fun i => snap_round (p i) _)

end Flux
end

/-!
# Two-slicing currents for the local form

Build symmetric currents for the differentiated field in terms of a
scalar-wave source. If the co-metric is k, the current uses its time
column a and has coefficients

`A^i_lj = a_l k^ij + a_j k^il - a_i k^lj`.

Applying this symmetric system to a gradient gives the scalar box
times a. We show positivity along each clock with an elementary
Lorentzian inequality; the halo hypotheses lead to quantitative
coercivity. For global coefficients we weight this current by the
square of the veil (wrapped cutoff) and add a multiple of the idle
current (time derivative with identity coefficient). We only use
the system for fields supported where the veil is 1.

See `box_transfer` for the resulting transfer estimate.
-/

open Ultra Stat Micro
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

open EAlg Render Stat.D Flux
open _root_.Set _root_.Filter
open scoped _root_.ContDiff

local notation "sharp" => Stat.sharp

abbrev Metric4 := Matrix (Fin 4) (Fin 4) ℝ

def first : V 4 := Pi.single 0 1

def co (s : Setting) : Metric4 :=
  pull ((EAlg.mat s.arg.g0)⁻¹) s.W

def stress (k : Metric4) : Current :=
  fun i => let a := k *ᵥ first
           Matrix.of fun l m => a l * k i m + a m * k i l - a i * k l m

private theorem dominant {k : Metric4} (hk : Lorentz k) {p q v : V 4}
    (hp : bil k p p < 0) (hq : bil k q q < 0) (pq : bil k p q < 0)
    (ne : v ≠ 0) :
    0 < 2 * bil k v p * bil k q v - bil k q p * bil k v v := by
  rw [bil_comm hk.isSymm q p, bil_comm hk.isSymm v p]
  let r := bil k p v / bil k p q
  have e : bil k p v = r * bil k p q := (div_mul_cancel₀ _ pq.ne).symm
  let w := v - r • q
  have z : bil k p w = 0 := by
    rw [bil_sub_right, bil_smul_right, e, sub_self]
  calc
    _ < (-bil k p q) * (bil k w w - r ^ 2 * bil k q q) := by
      apply mul_pos (neg_pos.mpr pq)
      by_cases h : r = 0
      · have : w = v := by simp [w, h]
        rw [h]
        simpa using hk.perp_pos hp z (this.symm ▸ ne)
      · exact sub_pos.mpr (lt_of_lt_of_le
          (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h) hq) (hk.perp_nonneg hp z))
    _ = _ := by
      simp only [w, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right,
        bil_comm hk.isSymm v q, e]
      ring

private theorem bil_stress (k : Metric4) (ξ v : V 4) :
    bil (contract (stress k) ξ) v v =
      2 * bil k v first * bil k ξ v - bil k ξ first * bil k v v := by
  let a := k *ᵥ first
  let r := k *ᵥ v
  have e (i l) : (stress k i *ᵥ v) l =
      a l * r i + k i l * (v ⬝ᵥ a) - a i * r l := by
    change (∑ m, (a l * k i m + a m * k i l - a i * k l m) * v m) = _
    simp only [r, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have t (i) : bil (stress k i) v v =
      2 * (v ⬝ᵥ a) * r i - a i * (v ⬝ᵥ r) := by
    let b := v ⬝ᵥ a
    calc
      _ = (v ⬝ᵥ a) * r i + (∑ l, k i l * v l) * b - a i * (v ⬝ᵥ r) := by
        rw [bil]
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by rw [e]; dsimp [b]; ring
      _ = _ := by change b * r i + r i * b - _ = 2 * b * r i - _; ring
  rw [bil, Flux.contract, Matrix.sum_mulVec, dotProduct_sum]
  conv_rhs => enter [1, 2]; rw [bil, dotProduct]
  conv_rhs => enter [2, 1]; rw [bil, dotProduct]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← bil, t]
  unfold bil a r; ring

private def Temporal (s : Setting) (ξ : V 4) : Prop :=
  (Cone.ofSlice (EAlg.mat s.arg.g0)).temporal (s.W *ᵥ ξ)

private theorem co_lor {s : Setting} (hs : s.Valid) : Lorentz (co s) :=
  lorentz_pull_iff.mpr ⟨lorentz_inv_iff.mpr hs.adm.sliced.toLorentz, hs.det⟩

private theorem positive_stress {s : Setting} (hs : s.Valid)
    {ξ : V 4} (hξ : Temporal s ξ) :
    PD (Flux.contract (stress (co s)) ξ) := by
  have neg {p q : V 4} (hp : Temporal s p) (hq : Temporal s q) :
      bil (co s) p q < 0 := by
    rw [co, bil_pull]
    exact hs.adm.sliced.good.temporal_bil hp hq
  have h : Temporal s first := hs.temporal
  apply PD.real
  intro v hv
  rw [← bil, bil_stress]
  exact dominant (co_lor hs) (neg h h) (neg hξ hξ) (neg h hξ) hv

private def rest : Current := Pi.single 0 (1 : Metric4)

private theorem contract_rest {ξ : V 4} (h : ξ 0 = 1) :
    Flux.contract rest ξ = 1 := by
  simp [Flux.contract, rest, Pi.single_apply, h]

private theorem pd_one : PD 1 := PD.real fun x hx => by
  rw [Matrix.one_mulVec]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))

private theorem pd_with_rest {s : Setting} (hs : s.Valid)
    {ξ : V 4} (hξ : Temporal s ξ) (h : ξ 0 = 1) (χ : ℝ) :
    PD (Flux.contract
      (χ ^ 2 • stress (co s) + (1 - χ) ^ 2 • rest) ξ) := by
  have e (a b : Current) (r t : ℝ) :
      Flux.contract (r • a + t • b) ξ = r • Flux.contract a ξ + t • Flux.contract b ξ := by
    simp only [Flux.contract, Pi.add_apply, Pi.smul_apply, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_add, smul_comm _ r, smul_comm _ t]
  rw [e, contract_rest h]
  by_cases z : χ = 0
  · simpa [z] using pd_one
  intro v hv
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (sq_pos_of_ne_zero z) (positive_stress hs hξ v hv))
    (mul_nonneg (sq_nonneg _) (pd_one _ hv).le)

theorem co_cd {s : Setting} (hs : s.Valid) : ContDiffAt ℝ ∞ co s := by
  have w : ContDiffAt ℝ ∞ (fun z : Setting => z.W) s := contDiffAt_snd.fst
  have g := ((EAlg.mat.contDiff.comp (RowArg.g0_cd (n := ∞))).comp contDiff_fst).contDiffAt
    (x := s)
  exact (w.matrix_transpose.matrix_mul (g.matrix_inv hs.adm.sliced.toLorentz.det_ne)).matrix_mul w

private theorem stress_cd : ContDiff ℝ ∞ stress := by
  have k (i j) : ContDiff ℝ ∞ (fun a : Metric4 => a i j) :=
    contDiff_pi.mp (contDiff_pi.mp contDiff_id i) j
  have v (i) : ContDiff ℝ ∞ (fun a : Metric4 => (a *ᵥ first) i) :=
    contDiff_pi.mp (contDiff_id.matrix_mulVec contDiff_const) i
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun l => contDiff_pi.mpr fun m =>
    (((v l).mul (k i m)).add ((v m).mul (k i l))).sub ((v i).mul (k l m))

def veil (F : Form) : V 4 → ℝ := Cyl.wrapFun F.cut

/-- Cutoff co-metric. -/
def shell (F : Form) : V 4 → Metric4 := F.wrap co

private def current (F : Form) (y : V 4) : Current :=
  veil F y • F.wrap (stress ∘ co) y + (1 - veil F y) ^ 2 • rest

private theorem current_eq (F : Form) (y : V 4) :
    current F y =
      (veil F y) ^ 2 • stress (co (F.val (Cyl.wrap y))) + (1 - veil F y) ^ 2 • rest := by
  rw [sq, mul_smul]; rfl

theorem per_veil (F : Form) : TPer (veil F) :=
  fun y n => congrArg F.cut (Cyl.wrap_grid y n)

private theorem per_current (F : Form) : TPer (current F) := by
  intro y n; rw [current_eq, current_eq, per_veil _ y n, Cyl.wrap_grid]

variable [Freq] {F : Hy Form} {φ : Hy (V 3 → ℝ)}

section
variable (hf : Form.Good F) (d : DualTime φ F)
include hf d

theorem wrap_sharp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : Setting → X} (hp : ∀ s : Setting, s.Valid → ContDiffAt ℝ ∞ p s) :
    Nice sharp 1 1 (F.wrap p) := by
  apply (hf.wrap_natural (p := fun s _ => p s)
    (fun s hs t _ => (hp s hs).comp (s, t) contDiffAt_fst)).congr
  filter_upwards [d.rate] with _ r
  funext; rw [Function.comp_apply, r, stretch_one]

theorem nice_shell : Nice sharp 1 1 (shell F) := wrap_sharp hf d fun _ => co_cd

theorem nice_veil : Nice sharp 1 1 (veil F) := by
  apply (wrap_sharp hf d (p := fun _ => (1 : ℝ)) fun _ _ => contDiffAt_const).congr
  exact .of_forall (by intro; funext; rw [Form.wrap_apply, smul_eq_mul, mul_one]; rfl)

private theorem nice_current : Nice sharp 1 1 (current F) := by
  have v := nice_veil hf d
  apply Nice.add
  · simpa only [mul_one] using v.smul
      (wrap_sharp hf d (p := stress ∘ co) (fun _ hs => stress_cd.contDiffAt.comp _ (co_cd hs)))
  · have n := (Nice.const (v := 1) (by fgrow [])).sub v
    simpa only [mul_one, sq] using (n.mul n).smul (.const (v := rest) (A := 1) (by fgrow []))

attribute [local irreducible] stress co

private def base : Set ((Setting × V 4) × ℝ) :=
  (({s : Setting | s.Valid} ×ˢ {v : V 4 | v 0 = 1}) ∩ {p | Temporal p.1 p.2}) ×ˢ univ

private def launch (p : (Setting × V 4) × ℝ) :=
  Flux.contract (p.2 ^ 2 • stress (co p.1.1) + (1 - p.2) ^ 2 • rest) p.1.2

omit hf d [Freq] in
private theorem launch_maps : MapsTo launch base {k | PD k} :=
  fun p hp => pd_with_rest hp.1.1.1 hp.1.2 hp.1.1.2 p.2

omit hf d [Freq] in
private theorem launch_cont : ∀ a ∈ base, ContinuousAt launch a := by
  unfold launch
  intro a ha
  have k : ContinuousAt (fun p : (Setting × V 4) × ℝ =>
      p.2 ^ 2 • stress (co p.1.1) + (1 - p.2) ^ 2 • rest) a :=
    ((continuousAt_snd.pow _).smul
      (stress_cd.continuous.continuousAt.comp
        ((co_cd ha.1.1.1).continuousAt.comp (x := a) (f := fun p => p.1.1)
          continuousAt_fst.fst))).add
      (((continuousAt_const.sub continuousAt_snd).pow _).smul continuousAt_const)
  have c : Continuous (Function.uncurry Flux.contract) := by
    unfold Flux.contract Function.uncurry
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)
  have u := k.prodMk (show ContinuousAt (fun p => p.1.2) a from continuousAt_fst.snd)
  have := c.continuousAt.comp u
  exact this

private theorem halo_current (y : Hy (V 4)) (ξ : Hy (V 4))
    (bound : ‖ξ‖ ≲[sharp] 1) (t : Ev (ξ 0 = 1))
    (temp : let z : Hy (V 4) := Cyl.wrap y
      Ev (z ∈ tsupport F.cut) → Halo 2 {p : Setting × V 4 | Temporal p.1 p.2} (F.val z, ξ)) :
    Halo 2 {k | PD k} (Flux.contract (current F y) ξ) := by
  let z : Hy (V 4) := Cyl.wrap y
  by_cases hy : Ev (z ∈ tsupport F.cut)
  swap
  · refine (Halo.const pd_one).congr ?_
    filter_upwards [ev_not.mpr hy, t] with _ hy t
    have v : veil F y = 0 := show F.cut z = 0 from image_eq_zero_of_notMem_tsupport hy
    rw [current_eq, v]
    simpa using (contract_rest t).symm
  have ht := (Halo.univ_of_norm bound).of_closed (s' := {b : V 4 | b 0 = 1})
    (isClosed_eq (continuous_apply _) continuous_const) t
  have hs := (((hf.halo hy).prod ht).inter (temp hy)).prod
    (Halo.univ_of_norm ((nice_veil hf d).val y))
  simp only [current_eq]
  exact hs.map launch_cont launch_maps

private theorem halo_time (y : Hy (V 4)) : Halo 2 {k | PD k} (current F y 0) := by
  have e (a : Current) : Flux.contract a first = a 0 := by
    simp [Flux.contract, first, Pi.single_apply]
  simp_rw [← e]
  exact halo_current hf d y first (by fgrow []) (.of_forall (by simp [first]))
    (fun hy => (hf.halo hy).map (f := fun s => (s, first))
      (fun _ _ => continuousAt_id.prodMk continuousAt_const) (fun _ h => h.temporal))

omit hf d [Freq] in
private theorem horiz_wrap (φ : V 3 → ℝ) (h : TPer φ) (y : V 4) :
    horizontal φ (sp (Cyl.wrap y)) = horizontal φ (sp y) := by
  let n : Λ 3 := -(fun i => ⌊y i.succ + 1 / 2⌋)
  have e : sp (Cyl.wrap y) = sp y + grid n := by
    ext; simp [Cyl.wrap, sp, grid, n, sub_eq_add_neg]
  rw [e]
  unfold horizontal
  exact congrArg (tx 1) (funext fun j => h.pd j _ _)

private theorem halo_cross (y : Hy (V 4)) :
    Halo 2 {k | PD k} (Flux.contract (current F y) (horizontal φ (sp y))) := by
  have n : Nice sharp 1 1 (horizontal φ) := by
    apply Nice.pi
    intro i
    cases i using Fin.cases with
    | zero => simp only [horizontal, tx_zero]; exact .const (by fgrow [])
    | succ i =>
        simpa [horizontal] using d.slope.nice.pd (.of_forall one_ne_zero) i
  have b := n.val (sp y)
  apply halo_current hf d y _ b (.of_forall (by simp [horizontal]))
  intro z hz
  let f (p : Setting × V 4) := (p.1.arg.g0, p.1.W *ᵥ p.2)
  have cf : Continuous f :=
    ((RowArg.g0_cd (n := 1)).continuous.comp continuous_fst.fst).prodMk
      (continuous_fst.snd.fst.matrix_mulVec continuous_snd)
  have hs := (hf.halo hz).prod (Halo.univ_of_norm b)
  refine (hs.preimage (f := f) (fun _ _ => cf.continuousAt)
    ((d.temporal z hz).congr ?_)).mono (fun _ h => h.2)
  filter_upwards [d.slope.per] with _ per
  rw [show horizontal φ (sp z) = horizontal φ (sp y) from horiz_wrap _ per _]

omit d in
private theorem sym_current : Ev (∀ y i, (current F y i).IsSymm) := by
  filter_upwards [hf.valid] with _ v y i
  rw [current_eq]
  have r : (rest i).IsSymm := by
    by_cases e : i = 0
    · simp [rest, e, Matrix.IsSymm]
    · simp [rest, e, Matrix.IsSymm]
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  apply Matrix.IsSymm.add _ (r.smul _)
  by_cases h : veil F y = 0
  · simp [h, Matrix.IsSymm]
  apply Matrix.IsSymm.smul
  have k := (co_lor (v _ (subset_tsupport F.cut h))).isSymm
  unfold stress
  ext l m
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [k.apply m l]
  ring

end

section
omit [Freq]

private theorem inv_of_positive {X : Type} [TopologicalSpace X] {s : Set X}
    {x : Hy X} (h : Halo 2 s x) (f : X → ℝ) (c : Continuous f)
    (p : ∀ y ∈ s, 0 < f y) : (f x)⁻¹ ≲[sharp] 1 := by
  have b := (h.map (f := fun y => (f y)⁻¹)
    (fun y hy => c.continuousAt.inv₀ (p y hy).ne') (mapsTo_univ ..)).bound
  fgrow [b]

private theorem lower_unit {k : Hy Metric4} (h : Halo 2 {k | PD k} k)
    {v : Hy E} (n : Ev (‖v‖ = 1)) : (form k v v)⁻¹ ≲[sharp] 1 := by
  have g := h.prod (Halo.of_isCompact (isCompact_sphere (0 : E) 1)
    (n.mono fun hn => mem_sphere_zero_iff_norm.mpr hn))
  have c : Continuous (fun p : Metric4 × E => form p.1 p.2 p.2) :=
    ((form.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have t (p : Metric4 × E) (hp : p ∈ {k | PD k} ×ˢ Metric.sphere 0 1) :
      0 < form p.1 p.2 p.2 :=
    (PD.sphere_iff _).mp hp.1 p.2 hp.2
  have := inv_of_positive g _ c t
  exact this

private theorem lower {k : Hy (V 4 → Metric4)}
    (h : ∀ y : Hy (V 4), Halo 2 {k | PD k} (k y)) :
    ∃ L : Hy ℝ, L ≲[sharp] 1 ∧ Ev (0 < L) ∧
      Ev (∀ y v, ‖v‖^2 ≤ L * form (k y) v v) := by
  obtain ⟨L, l, p, g⟩ := GRel.uniform (R := sharp.Bound)
    (fun x : V 4 × E => ‖x.2‖ = 1) (fun x => (form (k x.1) x.2 x.2)⁻¹) (fun _ => 1)
    (fun x n => lower_unit (h _) n)
  have hk : Ev (∀ y, PD (k y)) := ev_forall.mpr (fun y => (h y).mem isOpen_PD)
  simp only [abs_one, mul_one] at g
  refine ⟨L, l, p, ?_⟩
  filter_upwards [g, hk] with _ g hk y v
  by_cases z : v = 0
  · simp [z]
  have n := norm_ne_zero_iff.mpr z
  let w := ‖v‖⁻¹ • v
  have nw : ‖w‖ = 1 := by simp [w, norm_smul, n]
  have q := (PD.sphere_iff _).mp (hk y) w (mem_sphere_zero_iff_norm.mpr nw)
  have b := (div_le_iff₀ q).mp (show 1/_ ≤ L by
    rw [one_div]; exact le_trans (le_abs_self _) (g (y, w) nw))
  calc
    _ ≤ ‖v‖^2 * (L * form (k y) w w) := le_mul_of_one_le_right (sq_nonneg _) b
    _ = _ := by
      unfold w; rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; field_simp

private theorem current_control {A : Hy (V 4 → Current)} {h : Hy (V 4 → ℝ)}
    (n : Nice sharp 1 1 A) (per : Ev (TPer A))
    (sym : Ev (∀ y i, (A y i).IsSymm))
    (cd : Ev (ContDiff ℝ 16 h))
    (ph : Ev (PDE.PerOn univ h))
    (dh : Ev (∀ y, pd 0 h y = 1))
    (rh : Ev (∀ y : V 4, y 0 ∈ span → |h y| ≤ 3 / 5))
    (t : ∀ y : Hy (V 4), Halo 2 {k | PD k} (A y 0))
    (s : ∀ y : Hy (V 4), Halo 2 {k | PD k}
      (Flux.contract (A y) (fun i => pd i h y))) :
    Controlled A h := by
  obtain ⟨r, cr, pr, lr⟩ := lower (k := fun y => A y 0) t
  obtain ⟨q, cq, pq, lq⟩ := lower (k := fun y => Flux.contract (A y) (fun i => pd i h y)) s
  have nd : Nice sharp 1 1 (Flux.div A) :=
    .sum (f := fun i => pd i (fun y => A y i)) fun i _ => by
      simpa using (n.apply i).pd (.of_forall one_ne_zero) i
  obtain ⟨b, cb, pb, lb⟩ := GRel.uniform (fun _ => True) (fun y => ‖Flux.div A y‖) (fun _ => 1)
    (fun y _ => nd.val y)
  simp only [abs_norm, abs_one, mul_one, true_implies] at lb
  refine ⟨1 + ‖dot‖+r + q + (‖dot‖*‖times‖) * b, by fgrow [cr, cq, cb], ?_⟩
  filter_upwards [n.cd (.of_forall one_ne_zero) 16, per, sym, cd, ph, dh, rh,
    pr, pq, pb, lr, lq, lb] with _ ca per sym cd ph dh rh pr pq pb lr lq lb
  let z := (‖dot‖*‖times‖) * b
  let w := ‖dot‖
  have pz : 0 ≤ z := mul_nonneg (mul_nonneg (norm_nonneg dot) (norm_nonneg times)) pb.le
  have pw : 0 ≤ w := norm_nonneg dot
  let L := 1 + w + r + q + z
  have Lw : 1 + w ≤ L := le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right pr.le) pq.le) pz
  have Lr : r ≤ L := by dsimp [L]; linarith only [pz, pq, pw]
  have Lq : q ≤ L := by dsimp [L]; linarith only [pz, pr, pw]
  have Lz : z ≤ L := le_add_of_nonneg_left (by positivity)
  have aux {x y a : ℝ} (pa : 0 < a) (la : a ≤ L) (e : x ^ 2 ≤ a * y) : x ^ 2 ≤ L * y :=
    e.trans (mul_le_mul_of_nonneg_right la (nonneg_of_mul_nonneg_right ((sq_nonneg x).trans e) pa))
  refine ⟨ca, per_slabs per, sym, cd, ph, dh, rh,
    (le_add_of_nonneg_right pw).trans Lw,
    (le_add_of_nonneg_left zero_le_one).trans Lw,
    fun y v => aux pr Lr (lr y v), fun y v => aux pq Lq (lq y v), fun y v => ?_⟩
  rw [form_apply]
  calc
    _ ≤ ‖dot‖ * ‖times (Flux.div A y) v‖ * ‖v‖ :=
      (le_abs_self _).trans (dot.le_opNorm₂ _ _)
    _ ≤ (‖dot‖*‖times‖) * ‖Flux.div A y‖ * ‖v‖ * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
      rw [mul_assoc ‖dot‖, mul_assoc ‖dot‖]
      exact mul_le_mul_of_nonneg_left (times.le_opNorm₂ _ _) pw
    _ ≤ L * ‖v‖^2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (lb y) (mul_nonneg pw (norm_nonneg times))).trans Lz)
        (norm_nonneg v)) (norm_nonneg v)

end

section
def clock (φ : V 3 → ℝ) (y : V 4) := y 0 + φ (sp y)

omit [Freq] in
private theorem grad_clock {φ : V 3 → ℝ} (cd : ContDiff ℝ 16 φ) (y : V 4) (i) :
    pd i (clock φ) y = horizontal φ (sp y) i := by
  have g := (cd.differentiable (by norm_num)).comp
    (contDiff_sp.differentiable (n := 1) one_ne_zero)
  erw [pd_add (differentiableAt_apply 0 y) (g y), pd_proj,
    pd_comp (cd.differentiable (by norm_num) _) (contDiff_sp.differentiable (n := 1) one_ne_zero _),
    pd_sp]
  cases i using Fin.cases with
  | zero =>
    rw [show sp (Pi.single (0 : Fin 4) (1 : ℝ)) = 0 from by ext; simp [sp]]
    simp [horizontal]
  | succ i =>
    rw [show sp (Pi.single i.succ (1 : ℝ)) = Pi.single i 1 from by
      ext; simp [sp, Pi.single_apply]]
    simp [horizontal, pd]
    exact (Fin.succ_ne_zero _).symm

variable (hf : Form.Good F) (d : DualTime φ F)
include hf d

private theorem level_control : Controlled (current F) (clock φ) := by
  have g : Ev (ContDiff ℝ 16 φ) := d.slope.cd 16
  apply current_control (nice_current hf d) (.of_forall (per_current F)) (sym_current hf)
    _ _ _ _ (halo_time hf d)
  · intro y
    exact (halo_cross hf d y).congr (g.mono fun g => by
      rw [← show (fun i => pd i (clock φ) y) = horizontal φ (sp y)
        from funext (grad_clock g y)])
  · exact g.mono fun g => (contDiff_apply ℝ ℝ 0).add (g.comp contDiff_sp)
  · exact d.slope.per.mono fun p => .mk fun y _ n => by
      unfold clock; rw [PDE.time_add_latt4, PDE.sp_add_latt4]
      exact congrArg _ (p (sp y) n)
  · exact g.mono fun g y => by rw [grad_clock g]; rfl
  · exact d.slope.small.mono fun h y hy => by
      have t : |y 0| ≤ 1 / 2 := abs_le.mpr ⟨by simpa [Flux.start, neg_div] using hy.1, hy.2⟩
      exact (abs_add_le ..).trans (by linarith [h (sp y)])

private theorem tilt_control : Controlled (current F) (fun y => y 0) := by
  apply current_control (nice_current hf d) (.of_forall (per_current F)) (sym_current hf)
    (.of_forall (contDiff_apply ℝ ℝ 0))
    (.of_forall (.mk fun y _ n => PDE.time_add_latt4 y n))
    (.of_forall (by simp [pd_proj])) _ (halo_time hf d)
  · intro y
    simpa [Flux.contract, pd_proj] using halo_time hf d y
  · exact .of_forall fun y hy => abs_le.mpr ⟨le_trans (by norm_num [Flux.start]) hy.1,
        hy.2.trans (by norm_num)⟩
end

/-! ### From scalar box to current system -/

def material (F : Form) (y : V 4) : Metric4 := veil F y • shell F y

theorem material_nice (hf : Form.Good F) (d : DualTime φ F) :
    Nice sharp 1 1 (material F) := by
  unfold material
  simpa only [mul_one] using (nice_veil hf d).smul (nice_shell hf d)

omit [Freq] in
theorem material_per (F : Form) : TPer (material F) := by
  intro y k; simp only [material, shell, per_veil _ y k, F.per_wrap _ y k]

variable {ι : Type} [Fintype ι]

def box (F : Form) (u : Film4 ι) : Film4 ι :=
  fun y => ∑ i, ∑ j, material F y i j • pd i (pd j u) y

def column (r : ι) (u : Film4 ι) : V 4 → E := fun y i => pd i u y r

open Classical in
private def tap (r : ι) : Metric4 →L[ℝ] Link ι :=
  LinearMap.toContinuousLinearMap {
    toFun k := Matrix.of fun l j => if j = r then (k l 0 : ℂ) else 0
    map_add' _ _ := by ext; simp; split <;> simp
    map_smul' _ _ := by ext; simp
  }

omit [Freq] in
private theorem tap_mul (r : ι) (k : Metric4) (v : ι → ℂ) (l) :
    (tap r k *ᵥ v) l = ((k *ᵥ first) l : ℂ) * v r := by
  classical
  change (∑ j, (if j = r then (k l 0 : ℂ) else 0) * v j) = _
  simp [first, Matrix.mulVec, dotProduct, Pi.single_apply]

attribute [irreducible] tap

omit [Freq] in
private theorem stress_hess {k : Metric4} (sk : k.IsSymm)
    (H : Fin 4 → Fin 4 → ℂ) (sym : ∀ i j, H i j = H j i) (l : Fin 4) :
    (∑ i, times (stress k i) (H i)) l =
      ((k *ᵥ first) l : ℂ) * ∑ i, ∑ j, (k i j : ℂ) * H i j := by
  let a := k *ᵥ first
  simp only [Finset.sum_apply, times_apply, stress, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Matrix.of_apply, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e : (∑ i, ∑ j, (a j : ℂ) * (k i l : ℂ) * H i j) =
      ∑ i, ∑ j, (a i : ℂ) * (k l j : ℂ) * H i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [sk.apply j l, sym j i]
  erw [e, add_sub_cancel_right]
  simp only [mul_assoc, Finset.mul_sum]

open scoped Topology

/-- Regular periodic field; chart equation used where veil equals one,
otherwise the whole field vanishes locally. -/
structure Interior (F : Form) (u : Film4 ι) : Prop where
  cd : ContDiff ℝ 2 u
  per : TPer u
  vanish (y : V 4) (hy : y 0 = Flux.start ∨ veil F y ≠ 1) : u =ᶠ[𝓝 y] 0

section
omit [Freq]

private theorem column_per {u : Film4 ι} (per : TPer u) (r : ι) : TPer (column r u) :=
  fun y n => funext fun i => congrFun (per.pd i y n) r

private theorem column_sol {F : Form} (valid : ∀ y ∈ tsupport F.cut, (F.val y).Valid)
    {u : Film4 ι} (w : Interior F u) (r : ι) :
    Sol (current F) (source (tap r ∘ material F) (box F u)) (column r u) := by
  have cp (j) := w.cd.pd j (m := 1) (by norm_num)
  have c : ContDiff ℝ 1 (column r u) := contDiff_pi.mpr fun i => contDiff_pi.mp (cp i) r
  refine ⟨c, per_slabs (column_per w.per r), ?_, ?_⟩
  · intro x
    funext i
    simp [column, pd, (w.vanish (tx Flux.start x) (.inl (by simp))).fderiv_eq]
  intro y _
  have dp (i) : pd i (column r u) y = fun j => pd i (pd j u) y r := by
    funext j
    rw [← pd_apply (c.differentiable one_ne_zero y)]
    exact pd_apply ((cp j).differentiable one_ne_zero y) _
  funext l
  rw [left, source_apply, Function.comp_apply, tap_mul]
  simp only [dp, box, Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
  by_cases t : veil F y = 1
  · have z : F.cut (Cyl.wrap y) = 1 := t
    have v := valid _ (subset_tsupport _ (z.symm ▸ one_ne_zero))
    have a : current F y = stress (co (F.val (Cyl.wrap y))) := by simp [current_eq, t]
    have b : material F y = co (F.val (Cyl.wrap y)) := by
      simp [material, shell, t, Form.wrap_apply, z]
    simp only [a, b]
    simpa only [Finset.sum_apply] using stress_hess (co_lor v).isSymm
      (fun i j => pd i (pd j u) y r)
      (fun i j => congrFun (pd_comm w.cd.contDiffAt i j) r) l
  · have h (i j) : pd i (pd j u) y = 0 := by
      have g : pd j u =ᶠ[𝓝 y] 0 := by
        filter_upwards [(w.vanish y (.inr t)).fderiv (𝕜 := ℝ)] with z hz
        simp [pd, hz]
      simp [pd, g.fderiv_eq]
    simp only [h]
    simp
    change (∑ x, times (current F y x) 0 l) = 0
    simp

end

private theorem tap_joined (hf : Form.Good F) (d : DualTime φ F)
    (r : ι) : Joined (tap r ∘ material F) := by
  have n := material_nice hf d
  obtain ⟨b, cb, p, g⟩ := GRel.uniform (fun _ => True) (fun y => ‖material F y‖) (fun _ => 1)
    (fun y _ => n.val y)
  simp only [abs_norm, abs_one, mul_one, true_implies] at g
  refine ⟨b, cb, ?_⟩
  filter_upwards [p, g, n.cd (.of_forall one_ne_zero) 16] with _ p g cd
  refine ⟨(tap r).contDiff.comp cd,
    (per_slabs (material_per F)).comp _, p.le, fun y v => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg p.le (norm_nonneg _))).mpr (fun l => ?_)
  rw [Function.comp_apply, tap_mul, norm_mul, Complex.norm_real]
  have e : (material F y *ᵥ first) l = material F y l 0 := by
    simp [Matrix.mulVec, first, dotProduct, Pi.single_apply]
  rw [e]
  exact mul_le_mul ((norm_le_pi_norm (material F y l) 0).trans
    ((norm_le_pi_norm (fun i => material F y i) l).trans (g y)))
    (norm_le_pi_norm _ _) (norm_nonneg _) p.le

/--
Two-clock energy transfer, at the box level. The source splits as the
sum of a weakly priced field in tilted time and a (strongly) priced field
in the horizontal time. All spatial slices of the whole gradient have
strong price in tilted time.

The box here acts componentwise (scalar-wave estimate), with the
twice-screened co-metric, and no lower order terms in these coordinates.
-/
theorem box_transfer [Later] [PacketAPI] [BridgeAPI] [PDE.VarSymAPI]
    {P I : Hy Type} [∀ [UIdx], Nonempty (P × I)]
    {m : Family (Mask I)} {x : Bool} {B : Hy ℝ}
    (hf : Form.Good F) (d : DualTime φ F)
    {u f g : Family (P × I → Film4 ι)}
    (cu : ∀ i : Family (P × I), Ev (Interior F (u i)))
    (e : ∀ i : Family (P × I), Ev (box F (u i) = f i + g i))
    (wf : WeakField m x f B) (lf : ∀ i : Family (P × I), Low (N ^ 10) (f i))
    (wg : (levelDesk φ (masked subpow m x)).cost g B)
    (lg : ∀ i : Family (P × I), Low (N ^ 10) (g i))
    (j : Fin 4) :
    (masked subpow m x).SliceCost (fun i => pd j (u i)) B := by
  classical
  let L (r : ι) : E →L[ℂ] (ι → ℂ) :=
    (ContinuousLinearMap.single ℂ _ r).comp (ContinuousLinearMap.proj j)
  have one (r : ι) : (masked subpow m x).SliceCost
      (fun i y => L r (column r (u i) y)) B := by
    have sol (i : Family (P × I)) :=
      (cu i).and hf.valid
    have h : (masked subpow m x).SliceCost (fun i => column r (u i)) B := by
      refine transfer (tilt_control hf d) (level_control hf d) (tap_joined hf d r)
        wf lf (g := fun i => g i ∘ fromLevel φ) (.strong wg.1 wg.2)
        (fun i => d.slope.low roof_scale (lg i))
        (fun i => (cu i).mono fun h => column_per h.per r)
        (fun i => ?_)
      filter_upwards [cu i, hf.valid, e i] with _ w v e
      rw [show place (fun y => y 0) (f i) = f i from funext fun y => by simp [place, tx_sp],
        show place (clock φ) (g i ∘ fromLevel φ) = g i from
          funext fun y => by simp [place, clock, fromLevel, tx_sp],
        ← e]
      exact column_sol v w r
    simpa using h.clm (m := fun _ => L r) (B := 1) (.of_forall one_ne_zero)
      (fun i => (sol i).mono fun ⟨a, b⟩ => (column_sol b a r).cd.continuous)
      (.of_forall continuous_const) (fun _ => by fgrow [])
  apply (Tariff.SliceCost.sum (s := Finset.univ)
    (f := fun r i y => L r (column r (u i) y)) wf.tame.nz (fun r _ => one r)).congr
  exact .of_forall (by intro; funext i y r; simp [L, column, Pi.single_apply])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt
