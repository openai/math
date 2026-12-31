module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.WC.SignWaveRegion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.WC

open scoped Names

open_stabilization_methods

/-!
# Agreement of microlocal and spacetime transports

In three spatial dimensions, consider a sufficiently regular family
of wave coefficients (`WC.Region`, in particular normalized).
`Region.ray_bichar` identifies our Hamilton rays with the null ray flow
of the corresponding spacetime metric (sign `false`).
`ray_lc`, `amp_lc`, `amp_lc_shift` compare to transport defined using
real spacetime wave coefficients `l` that match along a ray.
`along_lc` lets us use these lemmas when we only know matching
along the microlocal ray.

* `Region` smoothness index ≥ 2.
* `MatchLC` requires equality of values of principal and first-order
  coefficients, also derivatives of principal. No condition on `pot`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Micro SmoothBranching.Micro.WC

open Filter Set SmoothBranching.Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Branching.WJ SmoothBranching.WJ

variable {I : Type}

/-- The associated spacetime dual metric. -/
def spDual (w : ℝ → WC 3 I) (z : V 4) : Mat 4 4 :=
  (Ground.uncurry w z).1

/-- The associated spacetime metric. -/
def spMetric (w : ℝ → WC 3 I) : Bichar.Met :=
  fun z => (spDual w z)⁻¹

lemma spDual_tx (w : ℝ → WC 3 I) (t x) : spDual w (tx t x) = (w t).a x := by
  rw [spDual, Ground.uncurry_tx]
  rfl

namespace Hyp
open SmoothBranching.Micro.WC.Hyp

variable {v : WC 3 I} {M : ℝ} (hv : v.Hyp M)
include hv

lemma inv_inv (x) : (v.a x)⁻¹⁻¹ = v.a x :=
  mat_inv_inv (hv.goodA x).1.det_ne

lemma sliced (x) : Sliced (v.a x)⁻¹ :=
  ⟨(hv.goodA x).1.inv, by rw [hv.inv_inv x, hv.time x]; norm_num⟩

lemma p_false (e : PS 3) : v.p false e = Bichar.ham (v.a e.1)⁻¹ e.2 := by
  let k : V 4 := Pi.single 0 1
  have h1 : bil (v.a e.1) k k = -1 := by
    simp only [bil, k, single_dotProduct, one_mul, Matrix.mulVec, dotProduct_single, mul_one]
    exact hv.time _
  have h2 : bil (v.a e.1) (tx 0 e.2) k = v.D e := by
    rw [bil_comm (hv.symm _), bil, single_dotProduct, one_mul, Matrix.mulVec, Bichar.dot_tx_zero]
    rfl
  have h3 : bil (v.a e.1) (tx 0 e.2) (tx 0 e.2) = e.2 ⬝ᵥ v.c e.1 *ᵥ e.2 := by
    rw [bil, dotProduct_comm, Bichar.dot_tx_zero, dotProduct_comm]
    apply congrArg
    funext i
    exact Bichar.dot_tx_zero _ _
  rw [Bichar.ham, minSpeed, hv.inv_inv, h1, h2, h3]
  simp [p, H, Hsq, pol_false, sub_eq_add_neg, div_neg, add_comm]

lemma lift_time (e : PS 3) :
    (v.a e.1 *ᵥ tx (-v.p false e) e.2) 0 = -v.H e := by
  rw [Matrix.mulVec, Bichar.dot_tx, hv.time]
  change -1 * _ + v.D e = _
  rw [p, pol_false]
  ring

end Hyp

variable [Fintype I]
variable {w : ℝ → WC 3 I} {T : Set ℝ} {k : ℕ} {s t : ℝ} {e : PS 3}

namespace Region
open SmoothBranching.Extensions
open SmoothBranching.Micro.WC.Region

variable (h : Region T k w)
include h

lemma p_bichar (ht : t ∈ T) (e : PS 3) :
    (w t).p false e = Bichar.ham (spMetric w (tx t e.1)) e.2 := by
  rw [spMetric, spDual_tx]
  exact (h.hyp ht).choose_spec.p_false e

lemma sliced_tx (ht : t ∈ T) (x) : Sliced (spMetric w (tx t x)) := by
  rw [spMetric, spDual_tx]
  exact (h.hyp ht).choose_spec.sliced x

lemma det_dual (ht : t ∈ T) (x) : (spDual w (tx t x)).det ≠ 0 := by
  rw [spDual_tx]
  exact ((h.hyp ht).choose_spec.goodA x).1.det_ne

lemma cd_dual (ht : t ∈ T) (x) : ContDiffAt ℝ k (spDual w) (tx t x) :=
  (h.cd ht x).fst

lemma cd_metric (ht : t ∈ T) (x) : ContDiffAt ℝ k (spMetric w) (tx t x) :=
  (h.cd_dual ht x).matrix_inv (h.det_dual ht x)

lemma regular (hk : 2 ≤ k) (ht : t ∈ T) (x) :
    Bichar.Regular (spMetric w) (tx t x) := by
  refine ⟨(h.cd_metric ht x).of_le (by exact_mod_cast hk), ?_⟩
  have j : tx t x 0 ∈ T := ht
  filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt (h.isOpen.mem_nhds j)] with z hz
  simpa using h.sliced_tx hz (sp z)

lemma hamVF_eq (hk : 2 ≤ k) (ht : t ∈ T) (he : e.2 ≠ 0) :
    hamVF ((w t).p false) e = Bichar.field (spMetric w) (t, e) := by
  have hs := h.sliced_tx ht e.1
  have hr := h.regular hk ht e.1
  have hd := (((h.path_p false).slice ht).cd he).differentiableAt
    (by exact_mod_cast show k ≠ 0 by omega)
  unfold hamVF Bichar.field
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have hp : (fun ξ => (w t).p false (e.1, ξ)) =
        Bichar.ham (spMetric w (tx t e.1)) :=
      funext fun _ => h.p_bichar ht _
    have hq := fderiv_slice2 hd
    rw [hp] at hq
    have hv := Bichar.fderiv_ham hs he (Pi.single i 1)
    rw [hq, single_dotProduct, one_mul] at hv
    exact hv
  · let f := fun z => Bichar.ham (spMetric w z) e.2
    have hp : (fun x => (w t).p false (x, e.2)) = fun x => f (tx t x) :=
      funext fun _ => h.p_bichar ht _
    have hf : ContDiffAt ℝ 2 f (tx t e.1) :=
      (Bichar.cd_ham hs he).comp (f := fun z => (spMetric w z, e.2)) _
        (hr.cd.prodMk contDiffAt_const)
    have hj := ((hf.differentiableAt (by decide)).hasFDerivAt.comp e.1
      ((txCLE 3).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right t e.1))).fderiv
    change fderiv ℝ (fun x => f (tx t x)) e.1 = _ at hj
    rw [← hp, fderiv_slice1 hd] at hj
    have hv := Bichar.force_dot (spMetric w) (tx t e.1) e.2 (Pi.single i 1)
    rw [dotProduct_single, mul_one] at hv
    exact (congrArg (fun L : V 3 →L[ℝ] ℝ => -L (Pi.single i 1)) hj).trans hv.symm

lemma follows (hk : 2 ≤ k) (hs : s ∈ T) (he : e.2 ≠ 0) (ht : t ∈ T) :
    Bichar.Lives (spMetric w) s e t ∧
      Bichar.ray (spMetric w) s e t = ray (fun u => (w u).p false) s e t := by
  have hp := (h.of_le hk).hamilton (k := 1) le_rfl false
  refine Bichar.follows ?_ (ray_self ..)
  intro u hu
  have hu' := hp.uIcc_subset hs ht hu
  have hn := hp.ray_ne hs he hu'
  refine ⟨⟨h.regular hk hu' _, hn⟩, ?_⟩
  rw [← h.hamVF_eq hk hu' hn]
  exact (hp.ray_deriv hs he hu').hasDerivWithinAt

lemma lives (hk : 2 ≤ k) (hs : s ∈ T) (he : e.2 ≠ 0) (ht : t ∈ T) :
    Bichar.Lives (spMetric w) s e t :=
  (h.follows hk hs he ht).1

lemma ray_bichar (hk : 2 ≤ k) (hs : s ∈ T) (he : e.2 ≠ 0) (ht : t ∈ T) :
    ray (fun u => (w u).p false) s e t = Bichar.ray (spMetric w) s e t :=
  (h.follows hk hs he ht).2.symm

end Region

/-! ## Matching another spacetime along a ray -/

section

variable {g g' : Bichar.Met}

structure MatchMetric (g g' : Bichar.Met) (z : V 4) : Prop where
  first : Bichar.Regular g z
  second : Bichar.Regular g' z
  val : g z = g' z
  deriv : fderiv ℝ g z = fderiv ℝ g' z

namespace MatchMetric

lemma symm {z} (m : MatchMetric g g' z) : MatchMetric g' g z :=
  ⟨m.second, m.first, m.val.symm, m.deriv.symm⟩

lemma of_germ {z} (r : Bichar.Regular g z) (h : g =ᶠ[𝓝 z] g') :
    MatchMetric g g' z :=
  ⟨r, r.congr h.symm, h.eq_of_nhds, h.fderiv_eq⟩

lemma field (m : MatchMetric g g' (tx t e.1)) (he : e.2 ≠ 0) :
    Bichar.field g (t,e) = Bichar.field g' (t,e) := by
  simp only [Bichar.field]
  rw [m.val]
  refine Prod.ext rfl (funext fun i => ?_)
  have hdot (x : V 3) :
      Bichar.force g (tx t e.1) e.2 ⬝ᵥ x = Bichar.force g' (tx t e.1) e.2 ⬝ᵥ x := by
    rw [m.first.force he, m.second.force he, m.val, m.deriv]
  simpa using hdot (Pi.single i 1)

lemma follows (hl : Bichar.Lives g s e t)
    (m : ∀ u ∈ uIcc s t, MatchMetric g g' (tx u (Bichar.ray g s e u).1)) :
    Bichar.Lives g' s e t ∧ Bichar.ray g' s e t = Bichar.ray g s e t := by
  refine Bichar.follows ?_ (Bichar.ray_self ..)
  intro u hu
  have hn := (hl.sub hu).finish.2
  refine ⟨⟨(m u hu).second, hn⟩, ?_⟩
  rw [← (m u hu).field hn]
  exact (hl.sub hu).deriv.hasDerivWithinAt

end MatchMetric
end

/-! ## Divergence correction -/

omit [Fintype I] in
def spDiv (w : ℝ → WC 3 I) (z : V 4) (j : Fin 4) : ℝ :=
  ∑ i, pd i (spDual w) z i j

namespace Region
open SmoothBranching.Micro.WC.Region

variable (h : Region T k w) (hk : 1 ≤ k) (ht : t ∈ T) (x : V 3)
include h hk ht

private lemma diff : DifferentiableAt ℝ (spDual w) (tx t x) :=
  (h.cd_dual ht x).differentiableAt (by exact_mod_cast show k ≠ 0 by omega)

lemma dual_time :
    pd 0 (spDual w) (tx t x) = a (timeJet w t 1) x := by
  have hm := hasDerivAt_tx_left (h.diff hk ht x)
  have hw := hasDerivAt_tx_left ((h.cd ht x).differentiableAt
    (by exact_mod_cast show k ≠ 0 by omega))
  simp only [spDual_tx, Ground.uncurry_tx] at hm hw
  change _ = (deriv (fun s => w s x) t).1
  rw [hw.deriv]
  exact hm.unique hw.fst

private def entry (i j : Fin 4) : Mat 4 4 →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private lemma dual_time_zero : pd 0 (spDual w) (tx t x) 0 0 = 0 := by
  have hm := hasDerivAt_tx_left (h.diff hk ht x)
  simp only [spDual_tx] at hm
  refine ((entry 0 0).hasFDerivAt.comp_hasDerivAt t hm).unique
    ((hasDerivAt_const t (-1)).congr_of_eventuallyEq ?_)
  exact eventually_of_mem (h.isOpen.mem_nhds ht) fun s hs => (h.hyp hs).choose_spec.time x

lemma dual_space (r : Fin 3) (i j : Fin 4) :
    pd r.succ (spDual w) (tx t x) i j = pd r (fun y => (w t).a y i j) x := by
  have hd := h.diff hk ht x
  change entry i j (pd r.succ (spDual w) (tx t x)) = _
  rw [← pd_clm_comp (entry i j) hd, ← pd_tx_right (f := fun y => entry i j (spDual w y))
    ((entry i j).differentiableAt.comp _ hd)]
  simp only [spDual_tx]
  rfl

lemma div_time :
    spDiv w (tx t x) 0 = ∑ j, pd j (fun y => (w t).d y j) x := by
  rw [spDiv, Fin.sum_univ_succ, h.dual_time_zero hk ht x, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [h.dual_space hk ht x]
  congr 2
  funext y
  exact ((h.hyp ht).choose_spec.symm y).apply _ _

lemma div_space (r : Fin 3) :
    spDiv w (tx t x) r.succ =
      d (timeJet w t 1) x r + ∑ j, pd j (fun y => (w t).c y j r) x := by
  rw [spDiv, Fin.sum_univ_succ, h.dual_time hk ht x]
  simp only [h.dual_space hk ht x]
  rfl

end Region

lemma Region.rayRate_sp [DecidableEq I] (h : Region T k w) (hk : 1 ≤ k)
    (ht : t ∈ T) (σ) (e : PS 3) :
    (w t).rayRate (timeJet w t 1) σ e =
      (2 * (pol σ * (w t).H e))⁻¹ •
        ∑ i, tx (-(w t).p σ e) e.2 i •
          ((w t).b e.1 i - spDiv w (tx t e.1) i • (1 : Matrix I I ℂ)) := by
  rw [Fin.sum_univ_succ, rayRate]
  simp only [h.div_time hk ht, h.div_space hk ht, tx_zero, tx_succ, neg_smul]
  rw [sub_eq_neg_add]
  rfl

/-! ## Comparing to real spacetime transport -/

variable {l : V 4 → LC I ℝ}

/-- Pointwise agreement at the level needed for ray and half-density transport.
No condition on zeroth order coefficients. -/
structure MatchLC (w : ℝ → WC 3 I) (l : V 4 → LC I ℝ) (z : V 4) : Prop where
  val : spDual w z = (l z).a
  deriv : fderiv ℝ (spDual w) z = fderiv ℝ (fun y => (l y).a) z
  lower (i) : (Ground.uncurry w z).2.1 i = ((l z).b i).map Complex.ofReal

namespace MatchLC

variable {z : V 4}

omit [Fintype I] in
lemma met (m : MatchLC w l z) : spMetric w z = LC.met l z := by
  rw [spMetric, m.val]
  rfl

omit [Fintype I] in
lemma div (m : MatchLC w l z) : spDiv w z = LC.divA l z := by
  funext i
  simp only [spDiv, LC.divA, pd, m.deriv]

lemma metric {x} (m : MatchLC w l (tx t x))
    (h : Region T k w) (hk : 2 ≤ k) (ht : t ∈ T) (hr : Bichar.Regular (LC.met l) (tx t x)) :
    MatchMetric (spMetric w) (LC.met l) (tx t x) := by
  refine ⟨h.regular hk ht x, hr, m.met, ?_⟩
  have hw := differentiableAt_matrix_inv (h.det_dual ht x)
  have hw' := differentiableAt_matrix_inv (m.val ▸ h.det_dual ht x :
    (l (tx t x)).a.det ≠ 0)
  change fderiv ℝ ((fun g => g⁻¹) ∘ spDual w) _ =
    fderiv ℝ ((fun g => g⁻¹) ∘ fun z => (l z).a) _
  rw [fderiv_comp _ hw (h.diff (by omega) ht x),
    fderiv_comp (f := fun z => (l z).a) _ hw' ((LC.a_cd2 hr).differentiableAt (by decide)),
    m.val, m.deriv]

lemma cov (m : MatchLC w l (tx t e.1)) (h : Region T k w) (ht : t ∈ T) :
    Bichar.cov (LC.met l) t e = tx (-(w t).p false e) e.2 := by
  rw [Bichar.cov, h.p_bichar ht, m.met]
  rfl

lemma speed (m : MatchLC w l (tx t e.1)) (h : Region T k w) (ht : t ∈ T) :
    LC.speed l t e = (w t).H e := by
  rw [LC.speed, m.cov h ht, ← m.val, spDual_tx, (h.hyp ht).choose_spec.lift_time, neg_neg]

end MatchLC

private def liftM : Matrix I I ℝ →L[ℝ] Matrix I I ℂ :=
  Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap

variable [DecidableEq I]

private lemma lift_one : liftM 1 = (1 : Matrix I I ℂ) :=
  map_one (RingHom.mapMatrix (m := I) Complex.ofRealHom)

private lemma lift_mul (x y : Matrix I I ℝ) :
    liftM (x * y) = liftM x * liftM y :=
  map_mul (RingHom.mapMatrix (m := I) Complex.ofRealHom) x y

private lemma fiberRate' (l : V 4 → LC I ℝ) (t : ℝ) (e : PS 3) :
    LC.fiberRate l t e =
      (2 * LC.speed l t e)⁻¹ • ∑ i, Bichar.cov (LC.met l) t e i •
        ((l (tx t e.1)).b i - LC.divA l (tx t e.1) i • (1 : Matrix I I ℝ)) := by
  simp only [LC.fiberRate, LC.rate, LC.speed, mul_neg, inv_neg, neg_smul]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, neg_sub]
  rw [dotProduct_comm]
  rfl

lemma MatchLC.rayRate (m : MatchLC w l (tx t e.1))
    (h : Region T k w) (hk : 1 ≤ k) (ht : t ∈ T) :
    (w t).rayRate (timeJet w t 1) false e = (LC.fiberRate l t e).map Complex.ofReal := by
  change _ = liftM (LC.fiberRate l t e)
  have hl (i) : (w t).b e.1 i = liftM ((l (tx t e.1)).b i) := by
    simpa only [Ground.uncurry_tx] using! m.lower i
  simp only [fiberRate', h.rayRate_sp hk ht, m.speed h ht, m.cov h ht, m.div,
    pol_false, one_mul, map_smul, map_sum, map_sub, lift_one, hl]

lemma ampAlong_complex
    {a : ℝ → Matrix I I ℂ} {b : ℝ → Matrix I I ℝ}
    (hT : IsPreconnected T) (ha : ContinuousOn a T)
    (hm : ∀ u ∈ T, a u = (b u).map Complex.ofReal) (hs : s ∈ T) (ht : t ∈ T) :
    ampAlong a s t = (ampAlong b s t).map Complex.ofReal := by
  let R : Matrix I I ℂ →L[ℝ] Matrix I I ℝ :=
    Complex.reCLM.toLinearMap.mapMatrix.toContinuousLinearMap
  have hb : ContinuousOn b T :=
    (R.continuous.comp_continuousOn ha).congr fun u hu => by
      rw [Function.comp_apply, hm u hu]; rfl
  refine ampAlong_eq (g := fun u => liftM (ampAlong b s u))
    hT ha (fun u hu => ?_) hs (by rw [ampAlong_self, lift_one]) ht
  rw [show a u = liftM (b u) from hm u hu, ← lift_mul]
  exact liftM.hasFDerivAt.comp_hasDerivWithinAt _ (ampAlong_hasDerivWithinAt hT hb hs hu)

namespace Region
open SmoothBranching.Micro.WC.Region

variable (h : Region T k w) (hk : 2 ≤ k) (hs : s ∈ T) (ht : t ∈ T)
include h hk hs ht

local notation "pw" => (fun u => WC.p (w u) false)
local notation "rl" => Bichar.ray (LC.met l)

omit [DecidableEq I] in
lemma ray_lc (hl : Bichar.Lives (LC.met l) s e t)
    (m : ∀ u ∈ uIcc s t, MatchLC w l (tx u (rl s e u).1)) :
    ray pw s e t = rl s e t := by
  have sub := ((h.of_le hk).hamilton (k := 1) le_rfl false).uIcc_subset hs ht
  rw [h.ray_bichar hk hs hl.start.2 ht]
  exact (MatchMetric.follows hl fun u hu =>
    ((m u hu).metric h hk (sub hu) (hl.sub hu).finish.1).symm).2

lemma amp_lc (hl : Bichar.Lives (LC.met l) s e t)
    (m : ∀ u ∈ uIcc s t, MatchLC w l (tx u (rl s e u).1)) :
    rayAmp pw (fun u => (w u).rayRate (timeJet w u 1) false) s e t =
      (LC.transportHalf l s e t).map Complex.ofReal := by
  have hp := (h.of_le hk).hamilton (k := 1) le_rfl false
  have sub := hp.uIcc_subset hs ht
  rw [rayAmp, LC.transportHalf]
  refine ampAlong_complex isPreconnected_uIcc
    ((hp.cont_along ((h.of_le hk).path_rayRate false) hs hl.start.2).mono sub)
    (fun u hu => ?_) left_mem_uIcc right_mem_uIcc
  rw [h.ray_lc hk hs (sub hu) (hl.sub hu)
    (fun _ hv => m _ (uIcc_subset_uIcc_left hu hv))]
  exact (m u hu).rayRate h (by omega) (sub hu)

lemma amp_lc_shift (hl : Bichar.Lives (LC.met l) s e t)
    (m : ∀ u ∈ uIcc s t, MatchLC w l (tx u (rl s e u).1)) (j : ℝ) :
    rayAmp pw (fun u => (w u).rate (timeJet w u 1) j false) s e t =
      ((rad (rl s e t).2 / rad e.2) ^ (j-1/2)) •
        (LC.transportHalf l s e t).map Complex.ofReal := by
  have hp := (h.of_le hk).hamilton (k := 1) le_rfl false
  simp only [rate]
  rw [hp.amp_shift ((h.of_le hk).path_rayRate false) hs hl.start.2 ht,
    h.amp_lc hk hs ht hl m, h.ray_lc hk hs ht hl m,
    Real.div_rpow (rad_nonneg _) (rad_nonneg _)]
  rfl

omit [DecidableEq I] in
/-- When agreement is given along the microlocal ray,
produce the conditions of `ray_lc` and `amp_lc`. -/
lemma along_lc (he : e.2 ≠ 0)
    (r : ∀ u ∈ uIcc s t, Bichar.Regular (LC.met l) (tx u (ray pw s e u).1))
    (m : ∀ u ∈ uIcc s t, MatchLC w l (tx u (ray pw s e u).1)) :
    Bichar.Lives (LC.met l) s e t ∧
      ∀ u ∈ uIcc s t, MatchLC w l (tx u (rl s e u).1) := by
  have sub := ((h.of_le hk).hamilton (k := 1) le_rfl false).uIcc_subset hs ht
  have hh := h.lives hk hs he ht
  have mm (u) (hu : u ∈ uIcc s t) :
      MatchMetric (spMetric w) (LC.met l) (tx u (Bichar.ray (spMetric w) s e u).1) := by
    rw [← h.ray_bichar hk hs he (sub hu)]
    exact (m u hu).metric h hk (sub hu) (r u hu)
  refine ⟨(MatchMetric.follows hh mm).1, fun u hu => ?_⟩
  rw [(MatchMetric.follows (hh.sub hu) fun _ hv => mm _ (uIcc_subset_uIcc_left hu hv)).2,
    ← h.ray_bichar hk hs he (sub hu)]
  exact m u hu

end Region

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.WC
