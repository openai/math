module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Low
import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# Rough commutation: commutators at high and low frequencies

Consider a spatial scale `1/N`, and scalar coefficients `c` of amplitude `L/N`
with first and second derivatives costing `L` and `LN`. To control the commutator
`[R,c]` of a standard order-1 PDO on L², we can directly estimate low frequencies.
On higher frequencies here we peel off

```
 ∑ i, (∂_i c)/(∂_i φ_i) [R,φ_i],
```

where `φ_i` are fixed smooth periodic functions measuring the coordinate directions.
That whole expression is bounded by standard PDO calculus. The remainder can then
be summed in operator norm (no square functions), due to second-order cancellation
in the kernel.

First, an exact kernel framework (`Panel`). We'll encode a kernel by the multiplier
giving its action at given displacement. Thus one needs bounds from a single scale
at a time, integrated against a bounded-mass profile.

Main bound: `friction_cost`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Rough

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix FilterAll

section

open Ultra Micro Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I J : Type}

abbrev Coeff (n : ℕ) := V n → ℂ
abbrev Slice (n : ℕ) (I : Type) := V n → (I → ℂ)
abbrev Fabric (n : ℕ) (I J : Type) := V n → V n → Matrix J I ℂ

variable [Fintype I] [Fintype J]

def mult [DecidableEq I] (f : Coeff n) : FOp n I I :=
  vmulOp (fun x => f x • (1 : Matrix I I ℂ))

section
variable [DecidableEq I]

lemma mult_vanalyze {c : Coeff n} (hc : Continuous c)
    {f : Slice n I} (hf : Continuous f) :
    mult c (vanalyze f) = vanalyze (fun x => c x • f x) := by
  rw [mult, vmulOp_vanalyze _ (memLp_tvol hf _)]
  · simp only [smul_mulVec, one_mulVec]
  · exact fun i j => memLp_tvol (hc.mul continuous_const) _

lemma maps_mult {c : Coeff n} (hc : Continuous c) : Maps 1 1 (mult (I := I) c) :=
  maps_vmulOp (hc.smul continuous_const)

lemma bd_mult {b : Budget} {c : Hy (Coeff n)} {A : Hy ℝ}
    (hc : Ev (Continuous c)) (h : ∀ x : Hy (V n), ‖c x‖ ≲[b] A) :
    RBd b.Bound 1 1 (mult (I := I) c) A := by
  refine rBd_vmulOp_sup (hc.mono fun h => h.smul continuous_const) fun x => ?_
  simp only [norm_smul]
  exact (h x).mul_right (.const _)

end

local notation "vol" => Measure.restrict (volume : Measure (V n)) (Metric.closedBall 0 (1/2))

def stitch (K : Fabric n I J) (f : Slice n I) : Slice n J :=
  fun x => ∫ y, K y x *ᵥ f (y+x) ∂vol

structure Panel (T : FOp n I J) (K : Fabric n I J) : Prop where
  maps : Maps 1 1 T
  cont : Continuous (Function.uncurry K)
  act {f : Slice n I} (hp : TPer f) (hf : Continuous f) :
    T (vanalyze f) = vanalyze (stitch K f)

namespace Panel
variable {T S : FOp n I J} {K H : Fabric n I J} {f : Slice n I}

lemma joint (h : Panel T K) (hf : Continuous f) :
    Continuous (fun p : V n × V n => K p.1 p.2 *ᵥ f (p.1+p.2)) :=
  h.cont.matrix_mulVec (hf.comp (continuous_fst.add continuous_snd))

lemma continuous (h : Panel T K) (hf : Continuous f) : Continuous (stitch K f) :=
  continuous_parametric_integral_of_continuous (f := fun x y => K y x *ᵥ f (y+x))
    ((h.joint hf).comp continuous_swap)
    (isCompact_closedBall ..)

lemma integrable (h : Panel T K) (hf : Continuous f) (x) :
    Integrable (fun y => K y x *ᵥ f (y+x)) vol :=
  ((h.joint hf).comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
    (isCompact_closedBall ..)

lemma sub (h : Panel T K) (g : Panel S H) : Panel (T - S) (K - H) := by
  refine ⟨h.maps.sub g.maps, h.cont.sub g.cont, fun {f} hp hf => ?_⟩
  rw [LinearMap.sub_apply, h.act hp hf, g.act hp hf, ← map_sub]
  refine congrArg _ (funext fun x => ?_)
  simp only [Pi.sub_apply, stitch, sub_mulVec, integral_sub (h.integrable hf x) (g.integrable hf x)]

lemma zero : Panel (0 : FOp n I J) 0 := by
  refine ⟨.zero, continuous_const, fun {f} hp hf => ?_⟩
  have : stitch (0 : Fabric n I J) f = 0 := funext fun _ => by simp [stitch]
  rw [this, map_zero, LinearMap.zero_apply]

lemma congr (h : Panel T K) (e : ∀ y x, K y x = H y x) : Panel T H :=
  (funext fun y => funext (e y)) ▸ h

lemma add (h : Panel T K) (g : Panel S H) : Panel (T + S) (K + H) := by
  simpa using h.sub (zero.sub g)

lemma sum {α : Type} (A : α → FOp n I J) (L : α → Fabric n I J)
    (h : ∀ i, Panel (A i) (L i)) (s : Finset α) :
    Panel (∑ i ∈ s, A i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero (n := n) (I := I) (J := J))
  | insert i _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

variable {c : Coeff n}

lemma post [DecidableEq J] (h : Panel T K) (hc : Continuous c) :
    Panel (mult c ∘ₗ T) (fun y x => c x • K y x) := by
  refine ⟨(maps_mult hc).comp h.maps, (hc.comp continuous_snd).smul h.cont, fun {f} hp hf => ?_⟩
  rw [LinearMap.comp_apply, h.act hp hf, mult_vanalyze hc (h.continuous hf)]
  refine congrArg _ (funext fun x => ?_)
  simp only [stitch, smul_mulVec, integral_smul]

lemma pre [DecidableEq I] (h : Panel T K) (hc : Continuous c) (ht : TPer c) :
    Panel (T ∘ₗ mult c) (fun y x => c (y+x) • K y x) := by
  refine ⟨h.maps.comp (maps_mult hc),
    (hc.comp (continuous_fst.add continuous_snd)).smul h.cont, fun {f} hp hf => ?_⟩
  have per : TPer (fun x => c x • f x) := fun x k => by dsimp only; rw [ht, hp]
  rw [LinearMap.comp_apply, mult_vanalyze hc hf, h.act per (hc.smul hf)]
  refine congrArg _ (funext fun x => ?_)
  simp only [stitch, smul_mulVec, mulVec_smul]

lemma pair_formula (h : Panel T K) (hp : TPer f) (hf : Continuous f)
    {g : Slice n J} (hg : Continuous g) :
    pair (vanalyze g) (T (vanalyze f)) = ∫ y,
      pair (vanalyze g) (vmulOp (K y) (vanalyze (fun x => f (y+x)))) ∂vol := by
  let F (y x : V n) := star (g x) ⬝ᵥ (K y x *ᵥ f (y+x))
  have hF : Continuous (Function.uncurry F) :=
    (hg.comp continuous_snd).star.dotProduct (h.joint hf)
  have hi : Integrable (Function.uncurry F) ((vol).prod tvol) := by
    rw [tvol, Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact ((isCompact_closedBall ..).prod isCompact_Icc)
  have mg := memLp_tvol hg 2
  rw [h.act hp hf, pair_vanalyze mg (memLp_tvol (h.continuous hf) _)]
  refine Eq.trans ?_ ((integral_integral_swap hi).symm.trans ?_)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    let L : (J → ℂ) →L[ℂ] ℂ :=
      ⟨⟨⟨_, dotProduct_add (star (g x))⟩, fun _ _ => dotProduct_smul ..⟩,
        continuous_const.dotProduct continuous_id⟩
    exact (L.integral_comp_comm (h.integrable hf x)).symm
  · refine integral_congr_ae (.of_forall fun y => ?_)
    have ck : Continuous (K y) := h.cont.comp (continuous_const.prodMk continuous_id)
    have cf : Continuous (fun x => f (y+x)) := hf.comp (continuous_const.add continuous_id)
    dsimp only
    symm
    rw [vmulOp_vanalyze _ (memLp_tvol cf _)]
    · exact pair_vanalyze mg (memLp_tvol (ck.matrix_mulVec cf) _)
    · exact fun i j => memLp_tvol (ck.matrix_elem i j) _

lemma translate_ball (hp : TPer f) (hf : Continuous f)
    (hu : Ball 1 (vanalyze f) 1) (y) : Ball 1 (vanalyze (fun x => f (y+x))) 1 := by
  have cf : Continuous (fun x => f (x+y)) := hf.comp (continuous_id.add continuous_const)
  have per : TPer (fun x => ∑ i, ‖f x i‖ ^ 2) := fun x k => by dsimp only; rw [hp]
  rw [ball_vanalyze_iff (memLp_tvol hf _)] at hu
  simp only [add_comm y]
  apply (ball_vanalyze_iff (memLp_tvol cf _)).mpr
  exact ⟨hu.1, (per.integral_comp_add y).trans_le hu.2⟩

end Panel

variable {b : Budget} {p A : Hy ℝ}

lemma panel_bound {T : Hy (FOp n I J)} {K : Hy (Fabric n I J)}
    (h : Ev (Panel T K))
    (hp : Ev (1 ≤ p)) {D : ℝ} (hd : (n:ℝ) < D)
    (hK : ∀ y x : Hy (V n), Ev (‖y‖ ≤ 1/2) →
      ‖K y x‖ ≲[b] A * (p ^ n * brk (p • y) ^ (-D))) :
    RBd b.Bound 1 1 T A := by
  refine .of_pair (h.mono fun h => h.maps.byRows) fun u v hu hv bu bv => ?_
  let F : Hy (V n → ℂ) := fun y =>
    pair v (vmulOp (K y) (vanalyze (fun x => vsynth u (y+x))))
  have e : Ev (pair v (T u) = ∫ y, F y ∂vol) := by
    filter_upwards [h, hu, hv] with i h hu hv
    have eq := h.pair_formula (tper_vsynth u)
      (continuous_vsynth hu.summable) (continuous_vsynth hv.summable)
    simp only [vanalyze_vsynth' hu.summable, vanalyze_vsynth' hv.summable] at eq
    exact eq
  refine .trans (.of_abs_le (e.mono fun eq => (congrArg (fun x => |‖x‖|) eq).le))
    (kernel_integral_budget hp hd fun y hy => ?_)
  have uf : OBall b 1 (vanalyze (fun x => vsynth u (y+x))) 1 :=
    ⟨_, ((hu.and bu).mono fun h =>
      Panel.translate_ball (tper_vsynth _) (continuous_vsynth h.1.summable)
        (by rw [vanalyze_vsynth' h.1.summable]; exact h.2) _), .rfl⟩
  have ck : Ev (Continuous (K y)) :=
    h.mono fun h => h.cont.comp (continuous_const.prodMk continuous_id)
  have vb : OBall b (1⁻¹) v 1 := ⟨_, bv, .rfl⟩
  simpa only [one_mul] using
    vb.pair ((rBd_vmulOp_sup ck (fun x => hK y x hy)).ap_one uf)

lemma panel_annular [QTAPI] {m : ℝ} {T : Hy (FOp n I J)}
    (hp : Ev (1 ≤ p)) (ht : StdOp b m T) (ha : AnnularIn b p T) :
    Ev (Panel T (fun y x => physKernel T x (y+x))) := by
  have hm : Ev (Maps (vsob m) 1 T) := by simpa using (ht.ord.bd 0).maps
  have hg := ht.kernel_regular hp ha
  obtain ⟨s, hs, hin⟩ := ha
  filter_upwards [hin, hs.fiber_finite (I := I) hp, hm, hg] with i hin sf hm hg
  refine ⟨?_, ?_, fun {f} hp hf => ?_⟩
  · have e : T ∘ₗ projOp (Prod.fst ⁻¹' s) = T := LinearMap.ext hin.proj
    rw [← e]
    exact hm.comp (maps_projOp_finite _ _ sf)
  · have e : Continuous (fun p : V n × V n => (p.2,p.1+p.2)) :=
      continuous_snd.prodMk (continuous_fst.add continuous_snd)
    have q := (hin.kernel_cont sf (fun _ _ => continuous_vsynth (hg _))).comp e
    simp only [Function.comp_def, Function.uncurry] at q ⊢
    exact q
  · exact (vanalyze_vsynth' (hg _)).symm.trans
      (congrArg _ (funext (hin.kernel_vanalyze_center sf hf hp)))

/-! ## The coefficient class -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Edge (b : Budget) (N L : Hy ℝ) (c : Hy (V n → E)) : Prop where
  per : Ev (TPer c)
  two : Ev (ContDiff ℝ 2 c)
  val (x : Hy (V n)) : ‖c x‖ ≲[b] 1
  ripple (x y : Hy (V n)) : ‖c x - c y‖ ≲[b] L / N
  slope (i : Fin n) (x : Hy (V n)) : ‖pd i c x‖ ≲[b] L
  bend (i j : Fin n) (x : Hy (V n)) : ‖pd i (pd j c) x‖ ≲[b] L * N

lemma finite_cost {ι : Type} {f : Hy (ι → ℝ)}
    (h : ∀ i, f i ≲[b] A) (s : Finset ι) :
    ∑ i ∈ s, f i ≲[b] A := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (show 0 ≲[b] A from .zero)
  | insert i _ hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma ripple_ball {f : Hy (V n → E)} {x y : Hy (V n)}
    (hc : Ev (ContDiff ℝ 1 f))
    (h : ∀ (i : Fin n) (z : Hy (V n)), Ev (‖z-x‖ ≤ ‖y-x‖) → ‖pd i f z‖ ≲[b] A) :
    ‖f y - f x‖ ≲[b] A * ‖y-x‖ := by
  have cost (z : Hy (V n)) (hz : Ev (‖z-x‖ ≤ ‖y-x‖)) : ‖fderiv ℝ f z‖ ≲[b] A :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fderiv_le_sum_pd _ _)))
      (finite_cost (fun i => h i z hz) _)
  obtain ⟨C, hC, -, he⟩ := Testable.uniformOn (fun z => ‖z-x‖ ≤ ‖y-x‖)
    (fun z => ‖fderiv ℝ f z‖) (fun _ => A) cost
  have ca : C * |A| ≲[b] A := hC.mul_left (.abs .rfl)
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (ca.mul .rfl)
  filter_upwards [hc, he] with i hc he
  simp only [abs_norm] at he
  apply (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => hc.differentiable one_ne_zero _)
    (fun z hz => he z (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz))
  · simp
  · simp [Metric.mem_closedBall, dist_eq_norm]

lemma defect_ball {f : Hy (V n → E)} (hc : Ev (ContDiff ℝ 2 f))
    (h : ∀ i j (z : Hy (V n)), ‖pd i (pd j f) z‖ ≲[b] A)
    (x y : Hy (V n)) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≲[b] A * ‖y-x‖^2 := by
  let g : Hy (V n → E) := f - (fderiv ℝ f x : V n → E)
  have q (j : Fin n) (z : Hy (V n)) (hz : Ev (‖z-x‖ ≤ ‖y-x‖)) :
      ‖pd j g z‖ ≲[b] A * ‖y-x‖ := by
    have u : ‖pd j f z - pd j f x‖ ≲[b] A * ‖z-x‖ :=
      ripple_ball (hc.mono fun h => h.pd j le_rfl) (fun i v _ => h i j v)
    refine .trans (.of_abs_le ?_) (u.trans (.mul .rfl (.of_le (.of_forall (norm_nonneg _)) hz)))
    filter_upwards [hc] with i hc
    dsimp only [g]
    rw [pd_sub (hc.differentiable (by decide) _) (fderiv ℝ f x).differentiableAt]
    simp [pd]
  have cd : Ev (ContDiff ℝ 1 g) :=
    hc.mono fun h => (h.of_le (by decide)).sub (fderiv ℝ f x).contDiff
  simp only [sq, ← mul_assoc]
  refine .trans (.of_abs_le (.of_forall ?_)) (ripple_ball cd q)
  intro i
  simp only [g, Pi.sub_apply, map_sub]
  exact le_of_eq (congrArg (fun v => |‖v‖|) (by abel))

open scoped Real

def phi (i : Fin n) : Coeff n := osc (Pi.single i 1)
def unitSlope (i : Fin n) (x : V n) : ℂ :=
  (Complex.I * (2*π : ℝ)) * phi i x
def ratio (c : Coeff n) (i : Fin n) : Coeff n :=
  fun x => pd i c x / unitSlope i x

lemma phi_d (i : Fin n) (x v) : fderiv ℝ (phi i) x v = (v i) • unitSlope i x := by
  rw [fderiv_apply_eq_sum_pd, Finset.sum_eq_single i]
  · simp [phi, pd_osc, unitSlope, freq]
  · intro j _ h
    simp [phi, pd_osc, freq, h]
  · simp

lemma phi_defect (i : Fin n) (x y : Hy (V n)) :
    ‖phi i (y+x) - phi i x - (y i) • unitSlope i x‖ ≲[b] ‖y‖^2 := by
  have h (j l) (z : Hy (V n)) : ‖pd j (pd l (phi i)) z‖ ≲[b] 1 := by
    change ‖SmoothBranching.pds [j,l] (osc (Pi.single i 1)) z‖ ≲[b] 1
    simp only [pds_osc, norm_mul, norm_osc, mul_one]
    exact .const _
  simpa only [add_sub_cancel_right, phi_d, one_mul] using
    defect_ball (f := phi i) (.of_forall (contDiff_osc _)) h x (y+x)

lemma unitSlope_norm (i : Fin n) (x : V n) : ‖unitSlope i x‖ = 2*π := by
  simp [unitSlope, phi, abs_of_pos Real.pi_pos]

lemma unitSlope_ne (i : Fin n) (x : V n) : unitSlope i x ≠ 0 :=
  norm_pos_iff.mp (by rw [unitSlope_norm]; positivity)

lemma ratio_cont {c : Coeff n} (hc : ContDiff ℝ 2 c) (i : Fin n) :
    Continuous (ratio c i) :=
  ((hc.pd i (show 1+1 ≤ 2 from le_rfl)).continuous).div
    (continuous_const.mul (continuous_osc _)) (unitSlope_ne i)

variable {N L : Hy ℝ} {c : Hy (Coeff n)}

lemma Edge.ratio_cost (hc : Edge b N L c) (i : Fin n) (x : Hy (V n)) :
    ‖ratio c i x‖ ≲[b] L := by
  simp only [ratio, norm_mul, norm_inv, unitSlope_norm, div_eq_mul_inv]
  exact (hc.slope i x).mul_right (.const _)

def defect (c : Coeff n) (y x : V n) :=
  c (y+x) - c x - ∑ i, ratio c i x * (phi i (y+x) - phi i x)

lemma defect_eq (c : Coeff n) (y x : V n) :
    defect c y x =
      (c (y+x) - c x - fderiv ℝ c x y) -
      ∑ i, ratio c i x * (phi i (y+x) - phi i x - y i • unitSlope i x) := by
  have e (i) : ratio c i x * (y i • unitSlope i x) = y i • pd i c x := by
    rw [mul_smul_comm, ratio, div_mul_cancel₀ _ (unitSlope_ne i x)]
  simp only [defect, mul_sub, Finset.sum_sub_distrib, fderiv_apply_eq_sum_pd, e]
  abel

lemma Edge.defect_cost (hc : Edge b N L c) (hn : 1 ≲[b] N) (y x : Hy (V n)) :
    ‖defect c y x‖ ≲[b] L * N * ‖y‖^2 := by
  simp only [defect_eq]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le _ _))) (.add ?_ ?_)
  · simpa only [add_sub_cancel_right] using defect_ball hc.two hc.bend x (y+x)
  · refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sum_le _ _)))
      (finite_cost (fun i => ?_) _)
    simp only [norm_mul]
    have hz : L ≲[b] L * N := by simpa using (show L ≲[b] L from .rfl).mul hn
    exact .mul ((hc.ratio_cost i x).trans hz) (phi_defect i x y)

variable [DecidableEq I] [DecidableEq J]

/-! ## Taylor expansion of the commutator -/

def friction (c : Coeff n) : FOp n I J →+ FOp n I J where
  toFun T := T ∘ₗ mult c - mult c ∘ₗ T
  map_zero' := by simp
  map_add' := by intros; rw [LinearMap.comp_add, LinearMap.add_comp]; abel

def frictionPrincipal (c : Coeff n) : FOp n I J →+ FOp n I J where
  toFun T := ∑ i, mult (ratio c i) ∘ₗ friction (phi i) T
  map_zero' := by simp
  map_add' := by intros; simp only [map_add, LinearMap.comp_add, Finset.sum_add_distrib]

def frictionResidual (c : Coeff n) : FOp n I J →+ FOp n I J :=
  friction c - frictionPrincipal c

lemma Panel.friction {T : FOp n I J} {K : Fabric n I J} (h : Panel T K)
    {f : Coeff n} (hf : Continuous f) (ht : TPer f) :
    Panel (friction f T) (fun y x => (f (y+x)-f x) • K y x) :=
  ((h.pre hf ht).sub (h.post hf)).congr (fun _ _ => (sub_smul ..).symm)

lemma Panel.frictionResidual {T : FOp n I J} {K : Fabric n I J} (h : Panel T K)
    {f : Coeff n} (hf : ContDiff ℝ 2 f) (ht : TPer f) :
    Panel (frictionResidual f T) (fun y x => defect f y x • K y x) := by
  have p (i) := (h.friction (f := phi i) (continuous_osc _) (tper_osc _)).post (ratio_cont hf i)
  refine ((h.friction hf.continuous ht).sub (Panel.sum _ _ p Finset.univ)).congr (fun y x => ?_)
  simp only [Pi.sub_apply, Finset.sum_apply]
  rw [defect, sub_smul (_ - _) _ _, Finset.sum_smul]
  simp only [mul_smul]

lemma frictionResidual_bound [QTAPI] {T : Hy (FOp n I J)}
    (hc : Edge b N L c) (hn : 1 ≲[b] N)
    (hp : Ev (1 ≤ p)) (ht : StdOp b 1 T) (ha : AnnularIn b p T) :
    RBd b.Bound 1 1 (frictionResidual c T) (L * N / p) := by
  obtain ⟨D, hd⟩ := exists_gt (n : ℝ)
  have pan := ((panel_annular hp ht ha).and (hc.two.and hc.per)).mono
    fun h => h.1.frictionResidual h.2.1 h.2.2
  refine panel_bound pan hp hd (fun y x hy => ?_)
  simp only [norm_smul]
  have hk := ht.kernel_center hp ha (D+2) x hy
  simp only [Real.rpow_one] at hk
  have hr := hc.defect_cost hn y x
  have hz : ‖y‖^2 ≲[b] (brk (p • y) / p)^2 := by
    refine .of_le (.of_forall (sq_nonneg _)) ?_
    filter_upwards [hp] with i hp
    have hp' : 0 < p := zero_lt_one.trans_le hp
    have hg := norm_le_brk (p • y)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp', mul_comm] at hg
    gcongr
    exact (le_div_iff₀ hp').mpr hg
  refine .trans ((hr.trans (.mul .rfl hz)).mul hk) (.of_abs_le ?_)
  filter_upwards [hp] with i hp
  have hp' : 0 < p := zero_lt_one.trans_le hp
  refine le_of_eq (congrArg abs ?_)
  have hb := brk_pos (p • y)
  rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub hb, Real.rpow_two]
  field_simp

/-! ## Summing and recombining -/

lemma tail_cost {X : Type} [AddCommGroup X] [Module ℝ X] {w : Hy (Gauge X)}
    (hw : EvValid w) {f : Hy (ℕ → X)}
    (h : ∀ k : Hy ℕ, GBound b.Bound w (f (k+1)-f k) (A / 2^(k+1)))
    (m : Hy ℕ) :
    GBound b.Bound w (f m-f 0) A := by
  obtain ⟨C,hC,pos,he⟩ := hw.uniform (fun _ => True)
    (fun k => f (k+1)-f k) (fun k => A / 2^(k+1)) (fun k _ => h k)
  refine ⟨_, ?_, hC.mul_left (.abs .rfl)⟩
  filter_upwards [hw.ev,he,pos] with i hw he pos
  have u (j : ℕ) : w (f j-f 0) (C*|A| - C*|A|/2^j) := by
    induction j with
    | zero => simpa using hw.zero
    | succ j ih =>
      have z := hw.add (he j trivial) ih
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^(j+1)), sub_add_sub_cancel] at z
      have money : C * (|A| / 2^(j+1)) + (C*|A|-C*|A|/2^j) = C*|A|-C*|A|/2^(j+1) := by
        rw [pow_succ]; field_simp; ring
      rwa [money] at z
  exact hw.mono (u m) (sub_le_self _ (by positivity))

lemma phi_leading (i : Fin n) :
    Leading b 0 (mult (I := I) (phi i)) (fun z => phi i z.1 • 1) :=
  Leading.vmul (((symb_position_fixed (tper_osc _) (contDiff_osc _)).smul .matrix_one).cong_order
    (zero_add _))

lemma frictionPrincipal_cost [QTAPI] {T : Hy (FOp n I J)}
    (hc : Edge b N L c) (ht : StdOp b 1 T) :
    RBd b.Bound 1 1 (frictionPrincipal c T) L := by
  suffices ∀ i, RBd b.Bound 1 1 (mult (ratio c i) ∘ₗ friction (phi i) T) L from
    RBd.sum (t := Finset.univ) (fun i _ => this i)
  intro i
  have f : RBd b.Bound 1 1 (friction (phi i) T) 1 := by
    have q : StdOp b (1+0-1) (friction (phi i) T) :=
      ht.comm_scalar (phi_leading i) (phi_leading i)
    simpa using q.ord.bd 0
  simpa only [mul_one] using
    (bd_mult (hc.two.mono fun h => ratio_cont h i) (hc.ratio_cost i)).comp f

lemma mult_const (z : ℂ) :
    mult (n := n) (I := I) (fun _ => z) = z • LinearMap.id := by
  rw [mult, vmulOp_const]
  change mmulOp (z • (1 : Λ n → Matrix I I ℂ)) = _
  rw [map_smul, mmulOp_one]

lemma mult_sub (a d : Coeff n) :
    mult (I := I) (a-d) = mult a - mult d := by
  unfold mult
  rw [← map_sub]
  exact congrArg _ (funext fun _ => sub_smul ..)

lemma friction_center (a : Coeff n) (z : ℂ) (T : FOp n I J) :
    friction (a - fun _ => z) T = friction a T := by
  simp only [friction, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mult_sub, mult_const,
    LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_smul, LinearMap.smul_comp,
    LinearMap.comp_id, LinearMap.id_comp, sub_sub_sub_cancel_right]

omit [Fintype I] [DecidableEq I] in
lemma low_one (hn : Ev (1 ≤ N)) :
    RBd b.Bound 1 (vsob 1) (lpLow N : Hy (FOp n I I)) N := by
  refine rBd_diagOp (fun i => ?_)
  simp only [vsob_apply, sob_apply, Real.rpow_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (lpLowSym_nonneg _ _), Wt.one_apply, mul_one]
  refine .trans (.of_le (.of_forall (mul_nonneg (brk_nonneg _) (lpLowSym_nonneg ..))) ?_)
    (.mul_left (.const 3) .rfl)
  filter_upwards [hn] with j hn
  by_cases hz : lpLowSym N (freq i.1) = 0
  · rw [hz, mul_zero]
    exact mul_nonneg (by norm_num) (zero_le_one.trans hn)
  · refine (mul_le_of_le_one_right (brk_nonneg _) (lpLowSym_le_one ..)).trans
      ((brk_le_one_add_eucl _).trans ?_)
    linarith only [hn, lpLowSym_support (zero_lt_one.trans_le hn) hz]

lemma Edge.mult_center (hc : Edge b N L c) :
    RBd b.Bound 1 1 (mult (I := I) (c - fun _ => c 0)) (L/N) :=
  bd_mult (hc.two.mono fun h => h.continuous.sub continuous_const) fun x =>
    hc.ripple x 0

lemma friction_low [QTAPI] {T : Hy (FOp n I J)}
    (hc : Edge b N L c) (hn : Ev (1 ≤ N)) (ht : StdOp b 1 T) :
    RBd b.Bound 1 1 (friction c (T ∘ₗ lpLow N)) L := by
  have q : RBd b.Bound (vsob 1) 1 T 1 := by simpa using ht.ord.bd 0
  have r := q.comp (low_one hn)
  simp only [one_mul] at r
  have a := r.comp hc.mult_center
  have hz : N * (L / N) ≲[b] (L / N) * N :=
    .of_abs_le (.of_forall (by intro i; rw [mul_comm]))
  have a := a.trans hz
  have j := a.sub (hc.mult_center.comp r)
  have e := j.congr (S := friction c (T ∘ₗ lpLow N))
    (.of_forall (friction_center c (c 0) (T ∘ₗ lpLow N)))
  refine e.trans (.of_abs_le ?_)
  filter_upwards [hn] with i hn
  rw [div_mul_cancel₀ _ (zero_lt_one.trans_le hn).ne']

omit [Fintype I] [DecidableEq I] in
lemma band_diff {p : ℝ} (hp : 1 ≤ p) :
    lpLow (p * 2) - lpLow p = (lpBand (p * 2) : FOp n I I) := by
  ext x i
  rw [LinearMap.sub_apply, Pi.sub_apply, lpLow_apply, lpLow_apply, lpBand_apply,
    lpBandSym_sub _ (by linarith), mul_div_cancel_right₀ _ (by norm_num),
    Complex.ofReal_sub, sub_mul]

lemma frictionResidual_high [QTAPI] {T : Hy (FOp n I J)}
    (hc : Edge b N L c) (hn : Ev (1 ≤ N)) (ht : StdOp b 1 T)
    (k : Hy ℕ) :
    RBd b.Bound 1 1 (frictionResidual c (T ∘ₗ lpLow (N * 2^k)) - frictionResidual c (T ∘ₗ lpLow N)) L := by
  let f : Hy (ℕ → FOp n I J) := fun j => frictionResidual c (T ∘ₗ lpLow (N * 2^j))
  have d (j : Hy ℕ) : RBd b.Bound 1 1 (f (j+1)-f j) (L/2^(j+1)) := by
    let p : Hy ℝ := N*2^(j+1)
    have hp : Ev (1 ≤ p) := hn.mono fun h =>
      one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))
    have ha := (AnnularIn.band (b := b) hp).comp T
    have hq := ht.comp (StdOp.lpBand (.of_le (.of_forall zero_le_one) hp))
    have r := frictionResidual_bound hc (.of_le (.of_forall zero_le_one) hn) hp
      (hq.cong_order (add_zero 1)) ha
    refine (r.congr ?_).trans (.of_abs_le ?_)
    · filter_upwards [hn] with i hn
      dsimp only [p, f]
      rw [← map_sub, ← LinearMap.comp_sub, pow_succ, ← mul_assoc, band_diff]
      exact one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ (by norm_num))
    · filter_upwards [hn] with i hn
      refine le_of_eq (congrArg abs ?_)
      dsimp only [p]
      have hn' := zero_lt_one.trans_le hn
      field_simp
  have z : RBd b.Bound 1 1 (f k-f 0) L :=
    tail_cost (w := opGauge 1 1) (Ev.of_forall (opGauge_valid _ _)) (f := f) d k
  simpa only [f, pow_zero, mul_one] using z

open _root_.Filter

def Stops (T : FOp n I J) :=
  ∀ᶠ p in atTop, T ∘ₗ lpLow p = T

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma Stops.post {T : FOp n I J} {X : Type} (h : Stops T) (S : FOp n J X) :
    Stops (S ∘ₗ T) := by
  filter_upwards [h] with p hp
  rw [LinearMap.comp_assoc, hp]

/-- Sharp rough commutator estimate up to any final cutoff. -/
lemma friction_cost [QTAPI] {T : Hy (FOp n I J)}
    (hc : Edge b N L c) (hn : Ev (1 ≤ N)) (ht : StdOp b 1 T)
    (hs : Ev (Stops T)) :
    RBd b.Bound 1 1 (friction c T) L := by
  have ex : Ev (∃ k : ℕ, T ∘ₗ lpLow (N * 2^k) = T) := by
    filter_upwards [hs, hn] with i hs hn
    have t : Tendsto (fun k : ℕ => N * 2^k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2) |>.const_mul_atTop
        (zero_lt_one.trans_le hn)
    exact (t.eventually hs).exists
  obtain ⟨k, he⟩ := ev_exists.mp ex
  have low := friction_low hc hn ht
  have cut := (ht.comp (StdOp.lpLow (.of_le (.of_forall zero_le_one) hn))).cong_order (add_zero 1)
  have lead := (frictionPrincipal_cost hc ht).sub (frictionPrincipal_cost hc cut)
  refine ((low.add lead).add (frictionResidual_high hc hn ht k)).congr ?_
  filter_upwards [he] with i he
  rw [he]
  simp only [frictionResidual, AddMonoidHom.sub_apply]
  abel

/-! ## Basic closure of Edge -/

namespace Edge

lemma const {z : Hy E} (hz : ‖z‖ ≲[b] 1) :
    Edge b N L (fun _ : V n => z) where
  per := .of_forall (fun _ _ => rfl)
  two := .of_forall contDiff_const
  val _ := hz
  ripple _ _ := by simp only [sub_self, norm_zero]; exact .zero
  slope _ _ := by simp only [pd_const, norm_zero]; exact .zero
  bend i j _ := by
    refine .trans (.of_abs_le (.of_forall ?_)) .zero
    intro u
    rw [show pd j (fun _ : V n => z) = fun _ => 0 from funext fun _ => pd_const _,
        pd_const, norm_zero]

lemma hyclm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (V n → E)} (h : Edge b N L f) (T : Hy (E →L[ℝ] F)) (hT : ‖T‖ ≲[b] 1) :
    Edge b N L (fun x => T (f x)) := by
  have cost {x : Hy E} {A : Hy ℝ} (hx : ‖x‖ ≲[b] A) : ‖T x‖ ≲[b] A :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (T.le_opNorm _)))
      (.mul_left hT hx)
  refine ⟨h.per.mono (fun p x k => congrArg _ (p x k)),
    h.two.mono (fun d => T.contDiff.comp d), fun x => cost (h.val x),
    fun x y => by simpa only [map_sub] using cost (h.ripple x y), ?_, ?_⟩
  · intro i x
    refine .trans (.of_abs_le ?_) (cost (h.slope i x))
    filter_upwards [h.two] with u d
    rw [pd_clm_comp T (d.differentiable (by decide) _)]
  · intro i j x
    refine .trans (.of_abs_le ?_) (cost (h.bend i j x))
    filter_upwards [h.two] with u d
    have d' : ContDiff ℝ 1 (pd j f) := d.pd j le_rfl
    have e : pd j (fun x => T (f x)) = fun x => T (pd j f x) :=
      funext fun _ => pd_clm_comp T (d.differentiable (by decide) _)
    rw [e, pd_clm_comp T (d'.differentiable one_ne_zero _)]

lemma clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (V n → E)} (h : Edge b N L f) (T : E →L[ℝ] F) :
    Edge b N L (fun x => T (f x)) :=
  h.hyclm T (.const _)

lemma plus_cost {x y : Hy ℂ} (hx : ‖x‖ ≲[b] A) (hy : ‖y‖ ≲[b] A) :
    ‖x+y‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (.add hx hy)

lemma mul {d : Hy (Coeff n)} (h : Edge b N L c) (g : Edge b N L d)
    (hL : L ≲[b] N) : Edge b N L (c*d) := by
  have diff : Ev (Differentiable ℝ c ∧ Differentiable ℝ d) :=
    (h.two.and g.two).mono fun ⟨a,b⟩ => ⟨a.differentiable (by decide), b.differentiable (by decide)⟩
  have first (i) : Ev (pd i (c*d) = pd i c * d + c * pd i d) :=
    diff.mono fun q => funext fun _ => pd_mul (q.1 _) (q.2 _)
  have left {x y : Hy ℂ} {A : Hy ℝ} (a : ‖x‖ ≲[b] 1) (z : ‖y‖ ≲[b] A) :
      ‖x*y‖ ≲[b] A := by simp only [norm_mul]; exact a.mul_left z
  have right {x y : Hy ℂ} {A : Hy ℝ} (a : ‖x‖ ≲[b] A) (z : ‖y‖ ≲[b] 1) :
      ‖x*y‖ ≲[b] A := by simp only [norm_mul]; exact a.mul_right z
  have both {x y : Hy ℂ} (a : ‖x‖ ≲[b] L) (z : ‖y‖ ≲[b] L) :
      ‖x*y‖ ≲[b] L*N := by simp only [norm_mul]; exact a.mul (z.trans hL)
  refine ⟨(h.per.and g.per).mono (fun q x k => congrArg₂ (·*·) (q.1 x k) (q.2 x k)),
    (h.two.and g.two).mono (fun q => q.1.mul q.2), fun x => left (h.val x) (g.val x),
    ?_, ?_, ?_⟩
  · intro x y
    refine .trans (.of_abs_le (.of_forall ?_))
      (plus_cost (left (h.val x) (g.ripple x y)) (right (h.ripple x y) (g.val y)))
    intro u
    rw [mul_sub, sub_mul, sub_add_sub_cancel]
    exact le_rfl
  · intro i x
    refine .trans (.of_abs_le ?_)
      (plus_cost (right (h.slope i x) (g.val x)) (left (h.val x) (g.slope i x)))
    filter_upwards [first i] with u e
    rw [e]
    exact le_rfl
  · intro i j x
    refine .trans (.of_abs_le ?_)
      (plus_cost
        (plus_cost (right (h.bend i j x) (g.val x)) (both (h.slope j x) (g.slope i x)))
        (plus_cost (both (h.slope i x) (g.slope j x)) (left (h.val x) (g.bend i j x))))
    filter_upwards [first j, diff, h.two, g.two] with u e q cd dd
    have a := (cd.pd j (show 1+1 ≤ 2 from le_rfl)).differentiable one_ne_zero x
    have r := (dd.pd j (show 1+1 ≤ 2 from le_rfl)).differentiable one_ne_zero x
    rw [e, pd_add (a.mul (q.2 _)) ((q.1 _).mul r),
      pd_mul a (q.2 _), pd_mul (q.1 _) r]

end Edge

end

/-!
# Rough commutation: the calculus from separated atoms

Applies the commutator estimates `Panel` to build a `Bench` as in `Low`.
Take as candidates for principal symbols the products of

* a scalar coefficient subject to rough bounds `Edge`,
* a matrix-valued macro-symbol of order zero.

Their quantization is regular and respects multiplication and adjoint modulo low.
We then use the probing results of `Trace` to admit into the hull symbols that
depend on rough arguments, via parameter families with standard bounds. Also
compare quantizations at different arguments.

* `Shop`: a height satisfying standard hypotheses, and scales L and N.
* `Shop.bench`: use the separated atoms.
* `Shop.rep`: representation given a smooth principal symbol, order zero.
* `Shop.High`: order-one version via a model.
* `Shop.plate`: turn a pointwise dissipation identity into a Plate.
* `Crate.hull`, `Crate.change`: the endpoint trace results here.
-/

section

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {a : Hy (MSym 3 I J)}

abbrev FlatSym (a : Hy (MSym 3 I J)) := Symb sharp 1 0 0 a

def pairUp (c : Coeff 3) (a : MSym 3 I J) : MSym 3 I J :=
  fun z => c z.1 • a z

omit [Fintype J] in
lemma left_column (a : MSym 3 I J) (p : Port I) :
    qt 0 a (unit p) = vmulOp (fun x => a (x, freq p.1)) (unit p) := by
  funext q
  change mat _ q p = mat _ q p
  rcases p with ⟨k, i⟩
  rcases q with ⟨l, j⟩
  rw [mat_qt, mat_vmulOp, qtCenter_zero]
  rfl

lemma pairUp_action [DecidableEq J] {a : MSym 3 I J} {c : Coeff 3}
    (hc : Continuous c) (ha : Continuous a) (hm : Maps 1 1 (qt 0 a))
    {x : FSeq 3 I} (hx : Fits 1 x) :
    (mult c ∘ₗ qt 0 a) x = qt 0 (pairUp c a) x := by
  refine ((maps_mult hc).comp hm).eq_of_mat (produces_qt _ _).byRows ?_ hx
  intro q p
  change mult c (qt 0 a (unit p)) q = qt 0 (pairUp c a) (unit p) q
  rw [left_column, left_column, mult, vmulOp_vmulOp _ _ ((FinSupp.unit p).fits _)]
  · simp only [pairUp, Matrix.smul_mul, Matrix.one_mul]
  · exact hc.smul continuous_const
  · exact ha.comp (continuous_id.prodMk continuous_const)

lemma plain_cost [QTAPI] {T : Hy (FOp 3 I J)} (h : StdOp sharp 0 T) :
    MaxFee T 1 := by
  simpa only [add_zero, vsob_zero] using h.ord.bd 0

lemma pairUp_cost [QTAPI] {r : Hy ℝ} {c : Hy (Coeff 3)}
    (hc : Ev (Continuous c)) (hf : ∀ x : Hy (V 3), ‖c x‖ ≲[sharp] r)
    (ha : FlatSym a) :
    MaxFee (qt 0 (pairUp c a)) r := by
  classical
  have h := plain_cost (ha.std 0)
  exact (MaxFee.pre (bd_mult hc hf) h).congr_fit (filter_all _i => fun _ hx =>
    pairUp_action ¡hc ¡ha.continuous ¡h.maps hx)

structure Shop where
  s : Hy Ruler
  valid : Ev s.Valid
  p : Hy ℝ
  cover : Ev (Covered s p)
  N : Hy ℝ
  one : Ev (1 ≤ N)
  bound : s.L ≲[sharp] N
  key : Hy (PS 3 → ℂ)
  height {I : Type} [Fintype I] [DecidableEq I] :
    Leading sharp 1 (s.H (I := I)) (fun z => key z • 1)

namespace Shop
variable (S : Shop)

lemma price : 1 ≲[sharp] S.s.L :=
  .of_le (.of_forall zero_le_one) (S.valid.mono (·.one))

abbrev Soft {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Hy (V 3 → E)) :=
  Edge sharp S.N S.s.L c

omit [Fintype I] in
lemma stops : Ev (Stops (S.s.H (I := I))) :=
  filter_all _i => by
    unfold Stops
    filter_upwards [Filter.eventually_gt_atTop 0, Filter.eventually_ge_atTop S.p] with p hp h
    ext x k
    change (↑(S.s.h k.1) : ℂ) * lpLow p x k = ↑(S.s.h k.1) * x k
    by_cases hb : S.s.h k.1 = 0
    · rw [hb, Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [lpLow_apply, lpLowSym_eq_one hp
        (((eucl_le_brk _).trans ((¡S.cover) _ hb)).trans h), Complex.ofReal_one, one_mul]

variable {c d : Hy (Coeff 3)} {T : Hy (FOp 3 I J)}

section
variable [QTAPI]

lemma smooth (h : StdOp sharp 0 T) : Regular S.s T := by
  classical
  exact ⟨plain_cost h, (plain_cost
    ((h.comm_scalar S.height S.height).sub_symm.cong_order (by norm_num))).trans S.price⟩

lemma approximate (h : Leading sharp 0 T a) :
    Near S.s T (qt 0 a) := by
  classical
  exact ⟨S.smooth h.std, S.smooth (h.sym.std 0),
    (plain_cost ((h.sub_qt.comp S.height.std).cong_order (by ring))).trans S.price⟩

lemma scalar [DecidableEq I] (hc : S.Soft c) :
    Regular S.s (mult c : Hy (FOp 3 I I)) where
  fee := bd_mult (hc.two.mono (·.continuous)) hc.val
  comm := friction_cost hc S.one S.height.std S.stops

lemma pairUp_near [DecidableEq J] (hc : S.Soft c) (ha : FlatSym a) :
    Near S.s (mult c ∘ₗ qt 0 a) (qt 0 (pairUp c a)) :=
  let h := S.smooth (ha.std 0)
  Near.of_fit ((S.scalar hc).comp h) S.valid
    (filter_all _i => fun _ hx =>
      pairUp_action (¡hc.two).continuous ¡ha.continuous ¡h.fee.maps hx)

lemma scalar_adj [DecidableEq I] (hc : S.Soft c) :
    Near S.s (adj (mult c)) (mult (star c) : Hy (FOp 3 I I)) :=
  Near.of_fit (S.scalar hc).adjoint S.valid (filter_all _i => fun x hx => by
    have h : Maps 1 1 (mult (I := I) c) := maps_mult (¡hc.two).continuous
    unfold mult at *
    rw [h.adj_vmulOp (by rwa [inv_one])]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Pi.star_apply])

lemma scalar_mul [DecidableEq I] (hc : S.Soft c) (hd : S.Soft d) :
    Near S.s (mult c ∘ₗ mult d) (mult (c*d) : Hy (FOp 3 I I)) :=
  Near.of_fit ((S.scalar hc).comp (S.scalar hd)) S.valid (filter_all _i => fun x hx => by
    unfold mult
    rw [LinearMap.comp_apply, vmulOp_vmulOp _ _ hx]
    · simp only [Matrix.smul_mul, Matrix.one_mul, Pi.mul_apply, mul_smul]
    · exact (¡hc.two).continuous.smul continuous_const
    · exact (¡hd.two).continuous.smul continuous_const)

lemma commute [DecidableEq I] [DecidableEq J] (hc : S.Soft c) (ht : StdOp sharp 0 T) :
    Near S.s (T ∘ₗ mult c) (mult c ∘ₗ T) := by
  have g := S.smooth ht
  refine ⟨g.comp (S.scalar hc), (S.scalar hc).comp g, ?_⟩
  have h : MaxFee ((T ∘ₗ S.s.H) ∘ₗ mult c - mult c ∘ₗ T ∘ₗ S.s.H) S.s.L :=
    friction_cost hc S.one ((ht.comp S.height.std).cong_order (zero_add _))
      (S.stops.mono fun hs => hs.post T)
  exact (h.sub ((S.scalar hc).comm.post g.fee)).congr (.of_forall (by
    intro
    rw [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
        sub_sub_sub_cancel_left, LinearMap.comp_assoc, LinearMap.comp_assoc]))

end

def Separated (a : Hy (MSym 3 I J)) : Prop :=
  ∃ (c : Hy (Coeff 3)) (m : Hy (MSym 3 I J)),
    S.Soft c ∧ FlatSym m ∧ Ev (a = pairUp c m)

lemma separated_cont (ha : S.Separated a) : Ev (Continuous a) := by
  obtain ⟨c, m, hc, hm, e⟩ := ha
  exact filter_all _i => by
    rw [show a = pairUp c m from ¡e]
    exact ((¡hc.two).continuous.comp continuous_fst).smul ¡hm.continuous

variable [QTAPI]

lemma switch [DecidableEq J] {m : Hy (MSym 3 I J)}
    (hc : S.Soft c) (hm : FlatSym m) (e : Ev (a = pairUp c m)) :
    Near S.s (mult c ∘ₗ qt 0 m) (qt 0 a) :=
  let g := S.pairUp_near hc hm
  g.trans (.of_eq g.right (e.mono (fun e => congrArg _ e.symm)))

lemma separated_star (ha : S.Separated a) :
    S.Separated (fun z => (a z)ᴴ) ∧
    Near S.s (adj (qt 0 a)) (qt 0 (fun z => (a z)ᴴ)) := by
  classical
  obtain ⟨c, m, hc, hm, e⟩ := ha
  have h : S.Soft (star c) := hc.clm Complex.conjCLE.toContinuousLinearMap
  have g := (hm.leading 0).adj
  have e' : Ev ((fun z => (a z)ᴴ) = pairUp (star c) (fun z => (m z)ᴴ)) :=
    e.mono fun e => funext fun z =>
      (congrArg Matrix.conjTranspose (congrFun e z)).trans (Matrix.conjTranspose_smul ..)
  refine ⟨⟨_, _, h, g.sym, e'⟩, ?_⟩
  refine (S.switch hc hm e).adjoint.symm.trans ?_
  refine (Near.adj_comp S.valid (S.scalar hc) (S.smooth (hm.std 0))).trans ?_
  refine ((S.approximate g).comp (S.scalar_adj hc)).trans ?_
  exact (S.commute h (g.sym.std 0)).trans (S.switch h g.sym e')

lemma separated_mul {b : Hy (MSym 3 J K)}
    (hb : S.Separated b) (ha : S.Separated a) :
    S.Separated (fun z => b z * a z) ∧
    Near S.s (qt 0 b ∘ₗ qt 0 a) (qt 0 (fun z => b z * a z)) := by
  classical
  obtain ⟨c, m, hc, hm, e⟩ := ha
  obtain ⟨d, n, hd, hn, f⟩ := hb
  have h := hd.mul hc S.bound
  have g := (hn.leading_comp hm 0 0).cong_order (add_zero 0)
  have p : Ev ((fun z => b z * a z) = pairUp (d*c) (fun z => n z * m z)) :=
    filter_all _i => by
      rw [show a = pairUp c m from ¡e, show b = pairUp d n from ¡f]
      funext z
      rw [pairUp, pairUp, pairUp, Matrix.smul_mul, Matrix.mul_smul, Pi.mul_apply, mul_smul]
  refine ⟨⟨_, _, h, g.sym, p⟩, ?_⟩
  refine ((S.switch hd hn f).comp (S.switch hc hm e)).symm.trans ?_
  refine (((S.commute hc (hn.std 0)).pre (S.smooth (hm.std 0))).post (S.scalar hd)).trans ?_
  exact ((S.scalar_mul hd hc).comp (S.approximate g)).trans (S.switch h g.sym p)

def bench : Bench where
  s := S.s
  p := S.p
  valid := S.valid
  cover := S.cover
  atom := S.Separated
  cont := S.separated_cont
  mul := S.separated_mul
  star := S.separated_star
  reg := by
    intro I J _ _ a h
    classical
    obtain ⟨_, _, hc, hm, e⟩ := h
    exact (S.switch hc hm e).right

lemma hull (ha : FlatSym a) : S.bench.Hull a :=
  Bench.hull_atom ⟨fun _ => 1, a, Edge.const (.const _), ha,
    .of_forall (funext (fun _ => (one_smul ℂ _).symm))⟩

lemma rep (h : Leading sharp 0 T a) : S.bench.Rep T a :=
  (S.hull h.sym).rep_full.via (S.approximate h)

lemma vmul {f : Hy (V 3 → Matrix J I ℂ)}
    (h : S.bench.Hull (fun z => f z.1)) :
    S.bench.Rep (vmulOp f) (fun z => f z.1) :=
  h.rep_full.via (Near.of_eq h.full_reg (.of_forall (qt_position ..))).symm

/-- Order-one version of Rep: model the operator by something represented. -/
def High (T : Hy (FOp 3 I J)) (a : Hy (MSym 3 I J)) : Prop :=
  ∃ U : Hy (FOp 3 I J), Model S.s T U ∧ S.bench.Rep U a

lemma high {q : Hy (MSym 3 I J)}
    (h : Leading sharp 1 T q) (ha : FlatSym a)
    (e : ∀ z : Hy (PS 3), 1 ≺[sharp] brk z.2 → Ev (q z = S.key z • a z)) :
    S.High T a := by
  classical
  refine ⟨qt 0 a, ⟨S.smooth (ha.std 0), ?_⟩, (S.hull ha).rep_full⟩
  have g := h.sub (((ha.leading 0).comp S.height).cong_order (zero_add _))
  refine (plain_cost ((g.cancel_zero ?_).cong_order (sub_self _))).trans S.price
  intro z hz
  exact (e z hz).mono (fun e => by
    rw [Pi.sub_apply, Matrix.mul_smul, Matrix.mul_one, e, sub_self])

namespace High

variable {S}
variable {b : Hy (MSym 3 J K)} {V : Hy (FOp 3 J K)}

lemma add {T' : Hy (FOp 3 I J)} {a' : Hy (MSym 3 I J)}
    (h : S.High T a) (g : S.High T' a') : S.High (T+T') (a+a') :=
  let ⟨_, m, r⟩ := h
  let ⟨_, n, s⟩ := g
  ⟨_, m.add n, r.add s⟩

lemma post (h : S.High T a) (g : S.bench.Rep V b) :
    S.High (V ∘ₗ T) (fun z => b z * a z) :=
  let ⟨_, m, r⟩ := h
  ⟨_, m.post g.regular, g.comp r⟩

lemma pre (h : S.High V b) (g : S.bench.Rep T a) :
    S.High (V ∘ₗ T) (fun z => b z * a z) :=
  let ⟨_, m, r⟩ := h
  ⟨_, m.pre g.regular, r.comp g⟩

lemma congr (h : S.High T a) {T' : Hy (FOp 3 I J)} (e : Ev (T = T')) :
    S.High T' a :=
  let ⟨_, m, r⟩ := h
  ⟨_, m.congr e, r⟩

end High

/-- Criterion for a Plate via pointwise identities. -/
lemma plate [DecidableEq I]
    {A : Hy (FOp 3 I I)} {σ : Hy (MSym 3 I I)}
    {R : Hy (FOp 3 I J)} {r : Hy (MSym 3 I J)} {ri : Hy (MSym 3 J I)}
    {q : Hy (MSym 3 I K)}
    (ha : S.High A σ)
    (hr : S.bench.Rep R r)
    (hi : S.bench.Hull ri)
    (hq : S.bench.Hull q)
    (test : Ev (∀ k, S.s.h k ≠ 0 → ∀ x,
      let z := (x, freq k)
      let w := (r z)ᴴ * r z * σ z
      ri z * r z = 1 ∧ w + wᴴ + (q z)ᴴ * q z = 0)) :
    ∃ (B : Hy (FOp 3 I I)) (U : Hy (FOp 3 J I)) (Q : Hy (FOp 3 I K)),
      Plate S.s A B R U Q := by
  obtain ⟨_, m, s⟩ := ha
  refine ⟨_, _, _, m, hr.regular, hi.reg, ?_, hq.reg, ?_⟩
  · exact (hi.rep.comp hr).visible (S.rep .id) (test.mono fun h k hk x => (h k hk x).1)
  · have g := hr.gram.comp s
    exact ((g.add g.adjoint).add hq.rep.gram).invisible (test.mono fun h k hk x => (h k hk x).2)

end Shop

end

/-! ## From separated symbols to traces -/

open Micro Ultra _root_.Set Trace
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {u : ℝ → ℝ} {t : Hy ℝ}

def unitI : Set ℝ := Icc (-1) 1

lemma unit_diff {x y : ℝ} (hx : x ∈ unitI) (hy : y ∈ unitI) :
    x - y ∈ Icc (-2) 2 :=
  ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩

lemma unit_cost (hu : Continuous u) (ht : Ev (t ∈ unitI))
    {x : Hy ℝ} (hx : Ev (x ∈ unitI)) :
    u (x - t) ≲[sharp] 1 := by
  obtain ⟨c, h⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hu.continuousOn
  refine .trans (.of_abs_le ?_) (.const c)
  exact filter_all _i => (h _ (unit_diff ¡hx ¡ht)).trans (le_abs_self _)

lemma chain_step (hu : Differentiable ℝ u) {f : V 3 → ℝ} (hf : Differentiable ℝ f)
    (t : ℝ) (j : Fin 3) :
    pd j (fun x => u (f x - t)) = pd j f * fun x => deriv u (f x - t) := by
  funext x
  rw [show pd j (fun x => u (f x - t)) x = fderiv ℝ u (f x - t) (pd j (fun x => f x - t) x)
        from pd_comp (hu _) ((hf x).sub_const t),
      ← toSpanSingleton_deriv, pd_sub_const]
  rfl

lemma forget_norm {x y : Hy ℝ} (h : ‖x‖ ≲[sharp] y) : x ≲[sharp] y :=
  .trans (.of_abs_le (.of_forall (by intro; rw [Real.norm_eq_abs, abs_abs]))) h

lemma Shop.soft_comp (S : Shop) {f : Hy (V 3 → ℝ)} (hf : S.Soft f)
    (box : Ev (∀ x, f x ∈ unitI)) (hu : ContDiff ℝ 2 u) (ht : Ev (t ∈ unitI)) :
    S.Soft (fun x => u (f x - t)) := by
  have hd : ContDiff ℝ 1 (deriv u) :=
    (hu.fderiv_right le_rfl).clm_apply contDiff_const
  have he : ContDiff ℝ 0 (deriv (deriv u)) :=
    (hd.fderiv_right le_rfl).clm_apply contDiff_const
  have gu := hu.differentiable (by decide)
  have gd := hd.differentiable one_ne_zero
  have b (x : Hy (V 3)) := box.mono fun h => h x
  refine ⟨hf.per.mono (fun p x k => congrArg (fun y => u (y-t)) (p x k)),
    hf.two.mono (fun d => hu.comp (d.sub contDiff_const)),
    fun x => (unit_cost hu.continuous ht (b x)).abs, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨c, h⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hd.continuous.continuousOn
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.mul_left (.const c) (hf.ripple x y))
    exact filter_all _i => by
      simpa only [sub_sub_sub_cancel_right] using
        (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le (fun x _ => gu x) h
          (unit_diff ¡(b y) ¡ht) (unit_diff ¡(b x) ¡ht)
  · intro i x
    refine .trans (.of_ev_eq ?_) ((forget_norm (hf.slope i x)).mul_right
      (unit_cost hd.continuous ht (b x))).abs
    filter_upwards [hf.two] with k d
    rw [chain_step gu (d.differentiable (by decide))]
    rfl
  · intro i j x
    refine .trans (.of_ev_eq ?_) (Budget.Bound.add
      ((forget_norm (hf.bend i j x)).mul_right (unit_cost hd.continuous ht (b x)))
      ((forget_norm (hf.slope j x)).mul
        (((forget_norm (hf.slope i x)).mul_right
          (unit_cost he.continuous ht (b x))).trans S.bound))).abs
    filter_upwards [hf.two] with k d
    have df := d.differentiable (by decide)
    have dp := (d.pd j (m := 1) le_rfl).differentiable one_ne_zero
    have dc : Differentiable ℝ (fun x => deriv u (f x - t)) := gd.comp (df.sub_const t)
    rw [chain_step gu df, pd_mul (dp x) (dc x), chain_step gd df]
    rfl

variable {ι : Type}

/-- Argument for a parameterized symbol; we'll use time as one of the coordinates. -/
structure Spot (z : Hy (V 3 → ι → ℝ)) : Prop where
  cont : Ev (Continuous z)
  box : Ev (∀ x, InBox (z x))

structure Shop.Thread (S : Shop) (z : Hy (V 3 → ι → ℝ)) : Prop extends Spot z where
  soft (i) : S.Soft (fun x => z x i)

/-- Lift a continuous scalar-potential condition to trace prefactors. -/
def Front (C : Hy (Coeff 3) → Prop) (c : Hy (PS 3 → ℝ)) :=
  Ev (Continuous c) ∧
  ∃ d : Hy (Coeff 3), C d ∧ Ev (∀ w, (c w : ℂ) = d w.1)

variable {z w : Hy (V 3 → ι → ℝ)}

lemma Spot.front_cont (h : Spot z) :
    Ev (Continuous (fun a : PS 3 => z a.1)) :=
  h.cont.mono fun h => h.comp continuous_fst

lemma Spot.front_box (h : Spot z) :
    Ev (∀ a : PS 3, InBox (z a.1)) :=
  h.box.mono fun h _ => h _

lemma Spot.front (h : Spot z) {C : Hy (Coeff 3) → Prop}
    (mul : ∀ i : ι, ∀ {u : ℝ → ℝ} {t : Hy ℝ}, ContDiff ℝ 2 u → Ev (t ∈ unitI) →
      ∀ {d : Hy (Coeff 3)}, C d → C (fun x => d x * u (z x i - t))) :
    Prefactors (fun a => z a.1) (Front C) where
  cont hd := hd.1
  mul i {u t c} hu ht hc := by
    obtain ⟨r, _, hd, e⟩ := hc
    refine ⟨?_, _, mul i hu ht hd, ?_⟩
    · exact filter_all _j => (¡r).mul (hu.continuous.comp
        (((continuous_apply i).comp ¡h.front_cont).sub continuous_const))
    · exact filter_all _j => fun w => by rw [Complex.ofReal_mul, (¡e)]

lemma Shop.Thread.front {S : Shop} (h : S.Thread z) :
    Prefactors (fun a => z a.1) (Front S.Soft) :=
  h.toSpot.front fun i _ _ hu ht _ hd => hd.mul
    ((S.soft_comp (h.soft i) (h.box.mono fun b x => b x i) hu ht).clm Complex.ofRealCLM)
    S.bound

/-- Weaker prefactor test for comparing traces. -/
structure Breezy (r : Hy ℝ) (d : Hy (Coeff 3)) : Prop where
  cont : Ev (Continuous d)
  cost (x : Hy (V 3)) : ‖d x‖ ≲[sharp] r

lemma Spot.breeze (h : Spot z) {r : Hy ℝ} :
    Prefactors (fun a => z a.1) (Front (Breezy r)) := by
  apply h.front
  intro i u t hu ht d hd
  constructor
  · exact filter_all _j => (¡hd.cont).mul (Complex.continuous_ofReal.comp
      (hu.continuous.comp (((continuous_apply i).comp ¡h.cont).sub continuous_const)))
  · intro x
    simp only [norm_mul, Complex.norm_real]
    exact (hd.cost x).mul_right (unit_cost hu.continuous ht (h.box.mono fun b => b x i)).abs

lemma Spot.tween (hz : Spot z) (hw : Spot w) (ht : Ev (t ∈ Icc 0 1)) :
    Spot (fun x => Trace.tween (z x) (w x) t) where
  cont := filter_all _j => (¡hz.cont).add ((continuous_const (y := t)).smul ((¡hw.cont).sub ¡hz.cont))
  box := filter_all _j => fun x => ((¡hz.box) x).tween ((¡hw.box) x) ¡ht

lemma Spot.delta (hz : Spot z) (hw : Spot w) {r : Hy ℝ} {i : ι}
    (h : ∀ x : Hy (V 3), w x i - z x i ≲[sharp] r) :
    Front (Breezy r) (fun a => w a.1 i - z a.1 i) := by
  have c : Ev (Continuous (fun x => w x i - z x i)) :=
    filter_all _j => ((continuous_apply i).comp ¡hw.cont).sub
      ((continuous_apply i).comp ¡hz.cont)
  refine ⟨c.mono (fun g => g.comp continuous_fst), fun x => (↑(w x i - z x i) : ℂ),
    ⟨c.mono (fun g => Complex.continuous_ofReal.comp g), ?_⟩, .of_forall (fun _ => rfl)⟩
  intro x
  simp only [Complex.norm_real]
  exact (h x).abs

variable {I J : Type} [Fintype I] [Fintype J]
variable [Fintype ι] [DecidableEq ι]

abbrev Palette (P I J : Type) := P → MSym 3 I J

structure Cabinet (can : Hy (Palette (ι → ℝ) I J) → Prop) : Prop extends Families can where
  slice {f : Hy (Palette (ι → ℝ) I J)} : can f → ∀ a : Hy (ι → ℝ), FlatSym (f a)

variable {can : Hy (Palette (ι → ℝ) I J) → Prop} {f : Hy (Palette (ι → ℝ) I J)}

omit [Fintype I] [Fintype J] in
lemma front_eq {c : PS 3 → ℝ} {d : Coeff 3} (e : ∀ a, (c a : ℂ) = d a.1)
    (m : MSym 3 I J) :
    (fun a => c a • m a) = pairUp d m := by
  funext a
  rw [pairUp, ← e]
  rfl

lemma Cabinet.hull [QTAPI] (h : Cabinet can) (S : Shop) (hf : can f) (hz : S.Thread z) :
    S.bench.Hull (fun a => f (z a.1) a) where
  cont := filter_all _i => (¡(h.cont hf)).comp ((¡hz.front_cont).prodMk continuous_id)
  test := by
    intro r P hP test
    have one : Front S.Soft (fun _ => 1) :=
      ⟨.of_forall continuous_const, _, Edge.const (.const _), .of_forall (fun _ => rfl)⟩
    have sep : Tested sharp P can (Front S.Soft) r := by
      intro g hg c hc b _
      obtain ⟨_, _, hd, e⟩ := hc
      exact test _ ⟨_, _, hd, h.slice hg b, e.mono (fun e => front_eq e _)⟩
    simpa only [one_smul] using family_bound h.toFamilies hP hz.front_cont hz.front_box
      hz.front sep hf one

omit [Fintype I] in
lemma pane_cost {p : Hy ℝ} : MaxFee (pane (I := I) p) 1 :=
  RBd.of_ball (.of_forall (bd_projOp ..))

lemma Cabinet.change [QTAPI] (h : Cabinet can) (hf : can f)
    (hz : Spot z) (hw : Spot w)
    {r : Hy ℝ} (cost : ∀ i, ∀ x : Hy (V 3), w x i - z x i ≲[sharp] r)
    (p : Hy ℝ) :
    MaxFee (sketch p (fun a => f (w a.1) a) - sketch p (fun a => f (z a.1) a)) r := by
  refine g_family_change h.toFamilies (opGauge_evValid 1 1) (.of_forall (weak_sketch _))
    hz.front_cont hz.front_box hw.front_cont hw.front_box
    (fun _ ht => (hz.tween hw ht).breeze) ?_ hf (fun i => hz.delta hw (cost i))
  intro g hg c hc b _
  obtain ⟨_, _, hd, e⟩ := hc
  exact (((pairUp_cost hd.cont hd.cost (h.slice hg b)).pre pane_cost).post pane_cost).congr
    (filter_all _i => congrArg (sketch p) (front_eq ¡e _).symm)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def Drift (v : P) (f g : Palette P I J) : Prop :=
  ∀ p a s, HasDerivAt (fun t : ℝ => f (p + t • v) a) (g (p + s • v) a) s

/-- Smooth test class ignoring coordinates. -/
structure Crate (ok : Hy (Palette P I J) → Prop) : Prop where
  cont {f : Hy (Palette P I J)} : ok f → Ev (Continuous (Function.uncurry f))
  slice {f : Hy (Palette P I J)} : ok f → ∀ p : Hy P, FlatSym (f p)
  part {f : Hy (Palette P I J)} : ok f → ∀ v : P,
    ∃ g : Hy (Palette P I J), ok g ∧ Ev (Drift v f g)

variable (T : (ι → ℝ) →L[ℝ] P)

omit [Fintype ι] in
lemma drift_coord {i : ι} {f g : Palette P I J}
    (h : Drift (T (Pi.single i 1)) f g) :
    ParamDer i (fun a => f (T a)) (fun a => g (T a)) := by
  intro b a s
  have e (t : ℝ) :
      T (Function.update b i 0) + t • T (Pi.single i 1) = T (Function.update b i t) := by
    rw [← map_smul, ← map_add]
    apply congrArg T
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  simpa only [e] using h (T (Function.update b i 0)) a s

variable {ok : Hy (Palette P I J) → Prop}

omit [Fintype ι] in
lemma Crate.cabinet (h : Crate ok) :
    Cabinet (fun f => ∃ k : Hy (Palette P I J),
      ok k ∧ Eq (α := Hy (Palette (ι → ℝ) I J)) f (fun b => k (T b))) where
  cont := by
    rintro f ⟨k, hk, e⟩
    change @f = _ at e
    subst f
    exact (h.cont hk).mono fun g => g.comp ((T.continuous.comp continuous_fst).prodMk continuous_snd)
  slice := by
    rintro f ⟨k, hk, e⟩ b
    change @f = _ at e
    subst f
    exact h.slice hk (T b)
  part := by
    rintro f i ⟨k, hk, e⟩
    change @f = _ at e
    subst f
    obtain ⟨g, hg, d⟩ := h.part hk (T (Pi.single i 1))
    exact ⟨fun b => g (T b), ⟨g, hg, rfl⟩, d.mono (drift_coord T)⟩

lemma Crate.hull [QTAPI] (h : Crate ok) (S : Shop)
    {k : Hy (Palette P I J)} (hk : ok k) (hz : S.Thread z) :
    S.bench.Hull (fun a => k (T (z a.1)) a) :=
  (h.cabinet T).hull S ⟨k, hk, rfl⟩ hz

lemma Crate.change [QTAPI] (h : Crate ok)
    {k : Hy (Palette P I J)} (hk : ok k)
    (hz : Spot z) (hw : Spot w)
    {r : Hy ℝ} (cost : ∀ i, ∀ x : Hy (V 3), w x i - z x i ≲[sharp] r)
    (p : Hy ℝ) :
    MaxFee (sketch p (fun a => k (T (w a.1)) a) - sketch p (fun a => k (T (z a.1)) a)) r :=
  (h.cabinet T).change ⟨k, hk, rfl⟩ hz hw cost p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Rough
