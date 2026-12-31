module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish.Decoder
public import OAI.MathematicalPhysics.VacuumCollapse.VIJointInsertDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Marker design and dimension argument

For VI §21.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish

set_option autoImplicit false

open SmoothBranching
open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

/-!
## Marker

Explicit high-dimensional marker for VI §21.

First form Euclidean; second form a constant multiple of a projector of rank one,
in the 1,2-plane and depending on coordinate 0. So the momentum constraint is
automatic. Prescribing the off-diagonal entry realises `Tagged`.
-/

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

private def bump : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
private def p (t : ℝ) := bump t * t
private def q (t : ℝ) := Real.sqrt ((1/2)^2 - p t ^ 2)
private def tile (r t : ℝ) : Mat 3 3 := r •
  !![0,0,0; 0,1/2 + q t,p t; 0,p t,1/2 - q t]

private lemma radicand (t : ℝ) : 0 < (1/2)^2 - p t ^ 2 := by
  by_cases h : bump t = 0
  · unfold p; rw [h]; norm_num
  obtain ht : t ∈ Metric.ball 0 bump.rOut := bump.support_eq ▸ h
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have : |p t| < 1/2 := by
    rw [p, abs_mul, abs_of_nonneg bump.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) bump.le_one).trans_lt ht
  exact sub_pos.mpr (sq_lt_sq.mpr (this.trans_le (le_abs_self _)))

private lemma tile_cd : ContDiff ℝ ∞ (Function.uncurry tile) := by
  have hp : ContDiff ℝ ∞ p := bump.contDiff.mul contDiff_id
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_const.sub (hp.pow 2)).sqrt (fun t => (radicand t).ne')
  have p' := hp.comp (contDiff_snd (E := ℝ))
  have q' := hq.comp (contDiff_snd (E := ℝ))
  apply contDiff_fst.smul
  refine contDiff_matrix.mpr fun i j => ?_
  fin_cases i <;> fin_cases j <;> first
    | exact contDiff_const
    | exact p'
    | exact contDiff_const.add q'
    | exact contDiff_const.sub q'

private lemma tile_row (r t : ℝ) : tile r t 0 = 0 := by
  funext i; fin_cases i <;> exact mul_zero _

private lemma tile_symm (r t : ℝ) : (tile r t).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma tile_trace (r t : ℝ) : (tile r t).trace = r := by
  rw [tile, Matrix.trace_smul, Matrix.trace_fin_three]
  change r * (0 + (1/2 + q t) + (1/2 - q t)) = _
  ring

private lemma tile_trace_sq (r t : ℝ) : (tile r t * tile r t).trace = r ^ 2 := by
  have h : q t ^ 2 = (1/2)^2 - p t ^ 2 := Real.sq_sqrt (radicand t).le
  rw [tile, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul, smul_eq_mul,
    ← pow_two, Matrix.trace_fin_three]
  refine (congrArg (fun x => r ^ 2 * x) ?_).trans (mul_one _)
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  change (0*0+0*0+0*0) + (0*0 + (1/2 + q t)*(1/2 + q t) + p t*p t) +
    (0*0 + p t*p t + (1/2 - q t)*(1/2 - q t)) = 1
  linear_combination 2*h

private lemma stripe_vac (r : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : V 3) :
    Data.VacAt (fun y => (1, tile r (f (y 0)))) x := by
  let u t := tile r (f t)
  let k (y : V 3) := u (y 0)
  have du : Differentiable ℝ u :=
    (tile_cd.comp (contDiff_const.prodMk hf)).differentiable (by simp)
  have dk : DifferentiableAt ℝ k x := (du _).comp x (differentiableAt_apply 0 x)
  refine ⟨⟨Matrix.PosDef.one, tile_symm ..⟩, ?_, ?_⟩
  · change Coord.ham (fun _ => 1) k x = _
    simp [Coord.ham, Coord.scalar_const, k, u, tile_trace, tile_trace_sq]
  · funext i
    have hd (a : Fin 3) : pd a k x a i = 0 := by
      by_cases h : 0 = a
      · subst a
        have row : (fun y => k y 0 i) = fun _ => 0 := funext fun y => congrFun (tile_row ..) i
        rw [← pd_matrix_elem dk, row, pd_const]
      · have : pd a k x = 0 := by
          unfold k
          rw [pd_fun_comp (du _) (differentiableAt_apply 0 x), pd_proj, ite_eq_right h, map_zero]
        rw [this]; rfl
    let L := (Matrix.traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap
    have ht : ∑ a, pd i k x a a = 0 := by
      change L (pd i k x) = 0
      rw [← pd_clm_comp L dk, show (fun y => L (k y)) = (fun _ => r) from
        funext fun _ => tile_trace .., pd_const]
    change Coord.mom (fun _ => 1) k x i = 0
    simp [Coord.mom, Matrix.one_apply, Coord.nabla, Coord.christ_const, hd, ht]

variable {n : ℕ}

private def poly (a : V n) (t : ℝ) :=
  ∑ i : Fin n, (a i / (i.val+1).factorial) * t ^ (i.val+1)

private lemma poly_cd : ContDiff ℝ ∞ (Function.uncurry (poly (n := n))) := by
  unfold Function.uncurry poly
  exact ContDiff.sum fun i _ =>
    ((contDiff_pi.mp contDiff_fst i).div_const _).mul (contDiff_snd.pow _)

private lemma poly_deriv (a : V n) (i : Fin n) :
    iteratedDeriv (i.val+1) (poly a) 0 = a i := by
  unfold poly
  rw [iteratedDeriv_fun_sum]
  · simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, div_mul_cancel₀]
      exact_mod_cast Nat.factorial_ne_zero _
    · intro j _ h
      rw [ite_eq_right (fun e => h (Fin.ext (Nat.succ.inj e).symm)), Nat.cast_zero, mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · exact fun _ _ => contDiffAt_const.mul (contDiffAt_id.pow _)

private def ink (c : V 3) (P : ℝ × V n) : Data :=
  fun x => (1, tile P.1 (poly P.2 (x 0 - c 0)))

private lemma ink_cd (c : V 3) : ContDiff ℝ ∞ (Function.uncurry (ink (n := n) c)) :=
  contDiff_const.prodMk (tile_cd.comp (contDiff_fst.fst.prodMk
    (poly_cd.comp (contDiff_fst.snd.prodMk
      ((contDiff_pi.mp contDiff_snd 0).sub contDiff_const)))))

private lemma ink_vac (c : V 3) (P : ℝ × V n) : Data.SmoothVac (ink c P) where
  cd := (ink_cd (n := n) c).comp ((contDiff_const (c := P)).prodMk contDiff_id)
  vac := by
    have h : ContDiff ℝ ∞ (fun t => poly P.2 (t - c 0)) :=
      poly_cd.comp ((contDiff_const (c := P.2)).prodMk (contDiff_id.sub (contDiff_const (c := c 0))))
    exact stripe_vac (f := fun t => poly P.2 (t-c 0)) P.1 h

private lemma ink_zero (c : V 3) : ink (n := n) c (0,0) = Data.euclidean := by
  funext x
  simp [ink, tile, Data.euclidean]

private lemma ink_tagged (c : V 3) (a : V n) (r : ℝ) :
    Tagged c (r • a) (ink c (r,a)) where
  special := Eventually.of_forall fun _ => ⟨rfl,tile_row ..⟩
  tag i := by
    have ct : Tendsto (poly a) (𝓝 0) (𝓝 0) := by
      have : ContinuousAt (poly a) 0 :=
        poly_cd.continuous.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
      simpa [ContinuousAt, poly] using this
    have e : (fun t => (ink c (r,a)).k (axis c t) 1 2) =ᶠ[𝓝 0] fun t => r * poly a t := by
      filter_upwards [ct.eventually bump.eventuallyEq_one] with t ht
      change bump (poly a t) = 1 at ht
      change r * p (poly a (axis c t 0 - c 0)) = _
      simp [axis, p, ht]
    rw [e.iteratedDeriv_eq, iteratedDeriv_const_mul_field, poly_deriv]
    rfl

private lemma near_donor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Ball) (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (v : E → Data) (hc : ContDiff ℝ ∞ (Function.uncurry v))
    (vac : ∀ p, (v p).SmoothVac) (p : E) (hp : v p = Data.euclidean) :
    ∀ᶠ P in 𝓝 p, Insert.Donor B m ε (v P) := by
  let B' : Ball := ⟨B.c, 4*B.r, mul_pos (by norm_num) B.pos⟩
  have cd := contDiff_infty.mp hc m
  have h : TendsCOn m (𝓝 p) v Data.euclidean B'.closed := by
    intro x _
    rw [← hp]
    have in₀ : TendsCAt m (𝓝 p) (fun P y => (P,y)) (fun y => (p,y)) x :=
      (tendsCAt_const tendsto_id).prodMk contDiffAt_id.tendsCAt
    exact in₀.andThen cd.contDiffAt.tendsCAt
  have hh : ∀ᶠ z in 𝓝 p ×ˢ 𝓝ˢ B'.closed, jnorm m (v z.1 - Data.euclidean) z.2 ≤ ε :=
    (h.tendsto_jnorm_sub (k := m) B'.compact_closed le_rfl) (Iic_mem_nhds hε)
  refine hh.curry.mono fun P hP => ?_
  have ce : ContDiff ℝ m Data.euclidean := contDiff_const
  refine ⟨(vac P).on _, ⟨hε.le,
    fun _ _ => ((contDiff_infty.mp (vac P).cd m).sub ce).contDiffAt, ?_⟩⟩
  exact fun x hx => subset_of_mem_nhdsSet hP (show x ∈ B'.closed from hx.2.le)

open Joint.Insert

private lemma donor_tagged (n : ℕ) (B : Ball) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set (V n), IsOpen S ∧ 0 ∈ S ∧ ∃ v, Donors B m ε S v ∧ ∀ a, Tagged B.c a (v a) := by
  obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp
    (near_donor B m hε (ink (n := n) B.c) (ink_cd B.c) (ink_vac B.c) _ (ink_zero B.c))
  obtain ⟨r, rs, hr⟩ := (infinite_of_mem_nhds _ hs).nontrivial.exists_ne 0
  have ci : ContDiff ℝ ∞ (fun a : V n => r⁻¹ • a) := contDiff_id.const_smul _
  have inv : Tendsto (fun a : V n => r⁻¹ • a) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using ci.continuous.continuousAt (x := 0) |>.tendsto
  obtain ⟨S,sub,ho,h0⟩ := mem_nhds_iff.mp (inv ht)
  refine ⟨S, ho, h0, fun a => ink B.c (r,r⁻¹ • a), ⟨?_,?_⟩, ?_⟩
  · intro a ha
    exact h (show (r,r⁻¹ • a) ∈ s ×ˢ t from ⟨rs,sub ha⟩)
  · have cd : ContDiff ℝ ∞ (fun z : V n × V 3 => ((r,r⁻¹ • z.1), z.2)) :=
      (contDiff_const.prodMk (ci.comp contDiff_fst)).prodMk contDiff_snd
    exact ((ink_cd B.c).comp cd).contDiffOn
  · intro a
    have j := ink_tagged B.c (r⁻¹ • a) r
    rwa [smul_smul, mul_inv_cancel₀ hr, one_smul] at j

/-- Insert a family carrying `n` prescribed tags. -/
public theorem marker (n : ℕ) {w : Data} {K : Set (V 3)} {ι : Type}
    {B : Option ι → Ball} {m : ℕ} {ε : ℝ} (hp : Ports w K B m ε)
    (v : ι → Data) (hv : ∀ i, Donor (B (some i)) m ε (v i)) :
    ∃ S : Set (V n), IsOpen S ∧ 0 ∈ S ∧
      ∃ u : V n → Data,
        ContDiffOn ℝ ∞ (Function.uncurry u) (S ×ˢ univ) ∧
        ∀ a ∈ S, Over w K (u a) ∧
          (∀ i, EqOn (u a) (v i) (B (some i)).closed) ∧
          Tagged (B none).c a (u a) := by
  obtain ⟨S, ho, hz, tag, hd, ht⟩ := donor_tagged n (B none) m hp.pos
  let vv : Option ι → V n → Data := fun i => i.elim tag (fun j _ => v j)
  have ok : ∀ i, Donors (B i) m ε S (vv i)
    | none => hd
    | some i => (hv i).const S
  obtain ⟨u, cd, h⟩ := hp.fill ho vv ok
  refine ⟨S, ho, hz, u, cd, fun a ha => ⟨(h a ha).1, fun i => (h a ha).2 (some i), ?_⟩⟩
  have hb := (B none).isOpen_disk.mem_nhds (B none).center_mem
  exact (ht a).congr ((h a ha).2 none |>.eventuallyEq_of_mem
    (mem_of_superset hb (B none).disk_sub))

end

/-!
## Avoid

Generic d-plane avoiding germ matches (VI §21).
See `avoid`. Uses the rank argument from `thm:comparison`, with a locally
Lipschitz decoder and explicit parameterization instead of the submersion theorem.
-/

section

open Module
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {n d : ℕ}

private abbrev Aff (d n : ℕ) := V n × (V d →L[ℝ] V n)

private def val (b : Aff d n) (x : V d) : V n := b.1 + b.2 x

private lemma val_sub (b c : Aff d n) (x : V d) :
    val (b - c) x = val b x - val c x := by
  exact sub_add_sub_comm (b.1) (c.1) (b.2 x) (c.2 x)

/-- Perturbation that varies `val _ x` arbitrarily while fixing `val _ y`. -/
private def step (i : Fin d) (x y : V d) (t : V n) : Aff d n :=
  let v := (x i - y i)⁻¹ • t
  (- (y i • v), (ContinuousLinearMap.proj i).smulRight v)

private lemma step_y (i : Fin d) (x y : V d) (t : V n) : val (step i x y t) y = 0 :=
  neg_add_cancel _

private lemma step_x {i : Fin d} {x y : V d} (h : x i ≠ y i) (t : V n) :
    val (step i x y t) x = t := by
  change - (y i • (x i - y i)⁻¹ • t) + x i • (x i - y i)⁻¹ • t = t
  rw [add_comm, ← sub_eq_add_neg, ← sub_smul, smul_smul,
    mul_inv_cancel₀ (sub_ne_zero.mpr h), one_smul]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : E → Aff d n} {x y : E → V d} {t : E → V n} {z : E} {k : ℕ∞ω}

private lemma val_cd (hb : ContDiffAt ℝ k b z) (hx : ContDiffAt ℝ k x z) :
    ContDiffAt ℝ k (fun a => val (b a) (x a)) z :=
  hb.fst.add (hb.snd.clm_apply hx)

private lemma step_cd (hx : ContDiffAt ℝ k x z) (hy : ContDiffAt ℝ k y z)
    (ht : ContDiffAt ℝ k t z) {i : Fin d} (h : x z i ≠ y z i) :
    ContDiffAt ℝ k (fun a => step i (x a) (y a) (t a)) z := by
  have xi := contDiffAt_pi.mp hx i
  have yi := contDiffAt_pi.mp hy i
  have v := ((xi.sub yi).inv (sub_ne_zero.mpr h)).smul ht
  exact (yi.smul v).neg.prodMk
    (((ContinuousLinearMap.smulRightL ℝ (V d) (V n)) (ContinuousLinearMap.proj i)).contDiff.contDiffAt.comp z v)

end

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

private abbrev Inp (d n : ℕ) (W : Type) := (V d × V d) × W × Aff d n

section
variable (D : V n × W → V n) (i : Fin d)

/-- Temporarily adding a dummy variable (of dimension n) makes the dimension
count especially easy, with no fibers or uniform constants.
The "adjustment" projecting onto matches, paired with the adjustment vector.
Covers the product of the bad set with the entire dummy space, by `adjust_hit`. -/
private def adjust (p : Inp d n W) : Aff d n × V n :=
  let x := p.1.1
  let y := p.1.2
  let b := p.2.2
  let t := D (val b y, p.2.1) - val b x
  (b + step i x y t, t)

private lemma adjust_lip {p : Inp d n W} (h : p.1.1 i ≠ p.1.2 i)
    (hD : Lip D (val p.2.2 p.1.2, p.2.1)) : Lip (adjust D i) p := by
  have hp : ContDiffAt ℝ 1 (fun p => p) p := contDiffAt_id
  have l := lip ((val_cd hp.snd.snd hp.fst.snd).prodMk hp.snd.fst)
  have m := (lip hp).prodMk (l.andThen hD)
  have hq : ContDiffAt ℝ 1 (fun q => q) (p, D (val p.2.2 p.1.2, p.2.1)) := contDiffAt_id
  have ht := hq.snd.sub (val_cd hq.fst.snd.snd hq.fst.fst.fst)
  have hs := step_cd hq.fst.fst.fst hq.fst.fst.snd ht h
  exact m.post ((hq.fst.snd.snd.add hs).prodMk ht)

private lemma adjust_hit {b : Aff d n} {x y : V d} {w : W} (h : x i ≠ y i)
    (hD : Lip D (val b y, w)) (hm : val b x = D (val b y, w)) (t : V n) :
    (b,t) ∈ adjust D i '' {p | Lip (adjust D i) p} := by
  let b₀ := b - step i x y t
  have e : val b₀ y = val b y := by rw [val_sub, step_y, sub_zero]
  have : Lip D (val b₀ y, w) := by rwa [e]
  refine ⟨((x,y),w,b₀), adjust_lip D i h this, ?_⟩
  simp only [adjust]
  rw [e, ← hm, val_sub, step_x h, sub_sub_cancel, sub_add_cancel]

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private lemma evade {ι : Type} [Countable ι] (f : ι → E → F)
    (h : finrank ℝ E < finrank ℝ F) (z : F) {s : Set F} (hs : s ∈ 𝓝 z) :
    ∃ y ∈ s, ∀ i, y ∉ f i '' {x | Lip (f i) x} := by
  have hdim : dimH (⋃ i, f i '' {x | Lip (f i) x}) ≤ ↑(finrank ℝ E) := by
    rw [dimH_iUnion, ← Real.dimH_univ_eq_finrank]
    refine iSup_le fun i => (dimH_image_le_of_locally_lipschitzOn ?_).trans
      (dimH_mono (subset_univ _))
    rintro x ⟨_, _, hm, hl⟩
    exact ⟨_, _, mem_nhdsWithin_of_mem_nhds hm, hl⟩
  have hd := dense_compl_of_dimH_lt_finrank (hdim.trans_lt (Nat.cast_lt.mpr h))
  obtain ⟨y, ys, hm⟩ := mem_closure_iff_nhds.mp (hd z) s hs
  exact ⟨y, ys, fun i h => hm (mem_iUnion.mpr ⟨i,h⟩)⟩

end

variable [FiniteDimensional ℝ W]

private lemma pick_plane (hn : 2 * d + finrank ℝ W < n) {S : Set (V n)} (hS : S ∈ 𝓝 0)
    {A : Set (V n × W → V n)} (hA : A.Countable) :
    ∃ b : Aff d n, b.1 ∈ S ∧
      ∀ x y, x ≠ y → ∀ D ∈ A, ∀ w, Lip D (val b y,w) → val b x ≠ D (val b y,w) := by
  have := hA.to_subtype
  have hd : finrank ℝ (Inp d n W) < finrank ℝ (Aff d n × V n) := by
    simp [Inp, finrank_prod, V]
    omega
  have hs : (fun bt : Aff d n × V n => bt.1.1) ⁻¹' S ∈ 𝓝 0 :=
    continuous_fst.fst.continuousAt hS
  obtain ⟨⟨b,t⟩, hb, h⟩ := evade (fun p : A × Fin d => adjust p.1.val p.2) hd _ hs
  refine ⟨b, hb, ?_⟩
  intro x y hxy D hD w hl e
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
  exact h (⟨D,hD⟩,i) (adjust_hit D i hi hl e t)

open Real in
private lemma shrink {U : Set (V (d+1))} (hu : U ∈ 𝓝 0) :
    ∃ p : V d → V (d+1), ContDiff ℝ ∞ p ∧ (∀ x, p x ∈ U) ∧
      Function.Injective p ∧ ∀ x, p x ≠ 0 := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let δ := r / (π / 2)
  have hδ : 0 < δ := div_pos hr pi_div_two_pos
  let p (x : V d) : V (d+1) := Fin.cons r (fun i => δ * arctan (x i))
  refine ⟨p, contDiff_pi.mpr ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact contDiff_const
    | succ i =>
      exact contDiff_const.mul (contDiff_arctan.comp (contDiff_apply ℝ ℝ i))
  · intro x
    apply hs
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    cases i using Fin.cases with
    | zero => exact (norm_of_nonneg hr.le).le
    | succ i =>
      change |δ * arctan (x i)| ≤ r
      rw [abs_mul, abs_of_pos hδ]
      exact (mul_le_mul_of_nonneg_left (abs_lt.mpr (arctan_mem_Ioo _)).le hδ.le).trans
        (div_mul_cancel₀ _ pi_div_two_pos.ne').le
  · intro x y h
    funext i
    exact arctan_injective (mul_left_cancel₀ hδ.ne' (congrFun h i.succ))
  · exact fun x h => hr.ne' (congrFun h 0)

/-- Given countably many "decoders" `D(a,w)`, select a smooth family of labels
and an extra test label `c`, avoiding all decoded values from distinct members
or from `c` (when the decoder is Lipschitz near the input). -/
public theorem avoid (hn : 2 * (d+1) + finrank ℝ W < n) {S : Set (V n)} (hS : S ∈ 𝓝 0)
    {A : Set (V n × W → V n)} (hA : A.Countable) :
    ∃ a : V d → V n, ∃ c ∈ S, ContDiff ℝ ∞ a ∧ (∀ x, a x ∈ S) ∧
      ∀ x z, (z = c ∨ ∃ y, x ≠ y ∧ z = a y) →
        ∀ D ∈ A, ∀ w, Lip D (z,w) → a x ≠ D (z,w) := by
  obtain ⟨b, hb, h⟩ := pick_plane hn (interior_mem_nhds.mpr hS) hA
  have cd : ContDiff ℝ ∞ (val b) := contDiff_const.add b.2.contDiff
  have hz : S ∈ 𝓝 (val b 0) := by
    rw [val, map_zero, add_zero]; exact mem_interior_iff_mem_nhds.mp hb
  obtain ⟨p, hp, m, j, e⟩ := shrink (cd.continuous.continuousAt hz)
  refine ⟨val b ∘ p, val b 0, mem_of_mem_nhds hz, cd.comp hp, m, ?_⟩
  rintro x _ (rfl | ⟨y,hxy,rfl⟩)
  · exact h _ _ (e x)
  · exact h _ _ (j.ne hxy)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish
