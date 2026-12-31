module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Polynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Flat limit geometry

A vacuum metric conformal to Minkowski is flat, with polynomial reciprocal
length factor. Parallel functions in it are polynomial after weighting by
the same factor. Its connection on null vectors reads off this factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Coord

/-- Local metric form. -/
def Shape (m : Field) (q : Coeff) (x : X) :=
  ∀ᶠ y in 𝓝 x, 0 < Q q y ∧ eta 4 = Q q y ^ 2 • m y

/-- Null slope, when linear. -/
def Sharp (q : Coeff) :=
  q.2.2 = 0 → bil (eta 4) q.2.1 q.2.1 = 0

variable {m : Field} {q : Coeff} {u : X → ℝ} {x : X}

lemma Sharp.smul {r : ℝ} (hr : r ≠ 0) (h : Sharp q) : Sharp (r • q) := by
  intro e
  change bil _ (r • q.2.1) (r • q.2.1) = _
  rw [bil_smul_smul, h ((mul_eq_zero.mp e).resolve_left hr), mul_zero]

lemma Shape.pos (h : Shape m q x) : 0 < Q q x := h.self_of_nhds.1

lemma mink_metric (k : ℕ∞ω) (x : X) : IsMetricAt k (fun _ => eta 4) x :=
  ⟨contDiffAt_const, Eventually.of_forall (fun _ => isSymm_eta 4), (lorentz_eta 4).det_ne⟩

section
open SmoothBranching.Extensions
open scoped SmoothBranching.RealArith
variable [ConformalAPI]

private lemma flat_step (hm : IsMetricAt 2 m x) (hv : ricci m x = 0)
    (du : ContDiffAt ℝ 2 u x) (hn : u x ≠ 0)
    (e : ∀ᶠ y in 𝓝 x, eta 4 = u y ^ 2 • m y) :
    riemann m x = 0 ∧ ∀ i j,
      pd i (pd j u) x = (bil (eta 4) (fun a => pd a u x) (fun a => pd a u x) /
        (2 * u x)) * eta 4 i j := by
  have s : schouten m x = 0 := by simp [schouten, Coord.scalar, hv]
  constructor
  · have w := (mink_metric 2 x).conformal_weyl hm du hn e
    rw [weyl_const, weyl, s, kulkarni_zero, sub_zero] at w
    exact (smul_eq_zero.mp w.symm).resolve_left (pow_ne_zero 2 hn)
  · intro i j
    have t := (mink_metric 2 x).conformal_schouten hm du hn e
    rw [s, schouten_const, Pi.zero_apply, sub_self, smul_zero] at t
    have tij := congrArg (fun g => g i j) (sub_eq_zero.mp t.symm)
    simp only [Matrix.smul_apply, smul_eq_mul, hessian, christ_const, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, of_apply, sub_zero, gradUp, inv_eta] at tij
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hn), mul_comm]
    exact tij

theorem shape_of_vacuum
    (h : ∀ᶠ y in 𝓝 x, IsMetricAt 3 m y ∧ ricci m y = 0 ∧
      ∃ r : ℝ, 0 < r ∧ m y = r • eta 4) :
    riemann m x = 0 ∧ ∃ q, Shape m q x ∧ Sharp q := by
  let u (y : X) := (√(-m y 0 0))⁻¹
  have k : ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 3 u y ∧ 0 < u y ∧ eta 4 = u y ^ 2 • m y := by
    filter_upwards [h] with y hy
    obtain ⟨r, hr, e⟩ := hy.2.2
    have er : -m y 0 0 = r := by rw [e, Matrix.smul_apply, eta_zero]; simp
    have p : 0 < -m y 0 0 := er.symm ▸ hr
    have s := Real.sqrt_pos.mpr p
    refine ⟨(((hy.1.contDiffAt.matrix_elem 0 0).neg).sqrt p.ne').inv s.ne', inv_pos.mpr s, ?_⟩
    change eta 4 = (√(-m y 0 0))⁻¹ ^ 2 • m y
    rw [inv_pow, Real.sq_sqrt p.le, er, e, inv_smul_smul₀ hr.ne']
  obtain ⟨q, eq⟩ := polynomial k.self_of_nhds.1 (by
    filter_upwards [h, k.eventually_nhds] with y hy ky
    have z := ky.self_of_nhds
    exact ⟨_, (flat_step (hy.1.of_le (by decide)) hy.2.1
      (z.1.of_le (by decide)) z.2.1.ne' (ky.mono fun _ h' => h'.2.2)).2⟩)
  have sh : Shape m q x := (k.and eq).mono fun y hy => by
    rw [← hy.2]; exact hy.1.2
  obtain ⟨flat, hh⟩ := flat_step (h.self_of_nhds.1.of_le (by decide)) h.self_of_nhds.2.1
    (Q_contDiff q 2).contDiffAt sh.pos.ne' (sh.mono fun _ e => e.2)
  refine ⟨flat, q, sh, fun hc => ?_⟩
  have b : (fun a => pd a (Q q) x) = q.2.1 := funext fun a => by simp [Q_pd, hc]
  have t := hh 0 0
  rw [b, Q_pd_pd, eta_zero] at t
  simpa [hc, div_eq_zero_iff, sh.pos.ne'] using t.symm

/-- The connection on a null vector. -/
lemma Shape.christ_null (h : Shape m q x) (hm : IsMetricAt 1 m x)
    {v : X} (hv : bil (eta 4) v v = 0) :
    Q q x • christApply m x v v =
      (-(2 * fderiv ℝ (Q q) x v)) • v := by
  have e := (mink_metric 1 x).conformal_christApply hm (Q_contDiff q 1).contDiffAt
    h.pos.ne' (h.mono fun _ he => he.2) v v
  rw [hv, christApply_const] at e
  simpa [two_mul, add_smul] using congrArg Neg.neg e

private lemma parallel_step {f : X → ℝ} (h : Shape m q x) (hm : IsMetricAt 1 m x)
    (df : ContDiffAt ℝ 2 f x) (hf : hessian m f x = 0) (i j : Fin 4) :
    pd i (pd j (fun y => Q q y * f y)) x =
      (2 * q.2.2 * f x + ∑ a, gradUp (fun _ => eta 4) (Q q) x a * pd a f x) *
        eta 4 i j := by
  have ee := (mink_metric 1 x).conformal_christ hm (Q_contDiff q 1).contDiffAt
    h.pos.ne' (h.mono fun _ he => he.2)
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ =>
    congrArg (· * pd a f x) (ee a i j)
  simp only [christ_const, Pi.zero_apply, zero_sub, mul_assoc, neg_mul,
    add_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at e
  simp only [← Finset.mul_sum, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  have hf₂ : pd i (pd j f) x = ∑ a, christ m x a i j * pd a f x :=
    sub_eq_zero.mp (congrArg (fun g => g i j) hf)
  rw [← hf₂] at e
  have dq := Q_contDiff q 2
  have du := dq.differentiable (by decide)
  have prod : pd j (fun y => Q q y * f y) =ᶠ[𝓝 x]
      fun y => pd j (Q q) y * f y + Q q y * pd j f y :=
    (df.eventually (by decide)).mono fun y hy => pd_fun_mul (du y) (hy.differentiableAt (by decide))
  have d₁ := ((dq.contDiffAt (x := x)).pd j (m := 1) (by decide)).differentiableAt one_ne_zero
  have d₂ := (df.pd j (m := 1) (by decide)).differentiableAt one_ne_zero
  have d := df.differentiableAt (by decide)
  rw [prod.pd_eq, pd_fun_add, pd_fun_mul d₁ d, pd_fun_mul (du x) d₂,
    Q_pd_pd]
  · rarith [e]
  · exact d₁.mul d
  · exact (du x).mul d₂

lemma Shape.parallel {f : X → ℝ} (h : Shape m q x) (df : ContDiffAt ℝ 3 f x)
    (hf : ∀ᶠ y in 𝓝 x, IsMetricAt 1 m y ∧ hessian m f y = 0) :
    ∃ p, (fun y => Q q y * f y) =ᶠ[𝓝 x] Q p ∧ (Constant q → p.2.2 = 0) := by
  obtain ⟨p, hp⟩ := polynomial (f := fun y => Q q y * f y)
    ((Q_contDiff q 3).contDiffAt.mul df) (by
      filter_upwards [h.eventually_nhds, df.eventually (by decide), hf] with y hy dy he
      exact ⟨_, parallel_step hy he.1 (dy.of_le (by decide)) he.2⟩)
  refine ⟨p, hp, fun hc => ?_⟩
  have g : gradUp (fun _ => eta 4) (Q q) x = 0 := by
    rw [gradUp, funext (fun y => hc.value y)]
    have : (fun i => pd i (fun _ => q.1) x) = 0 := funext fun _ => pd_const _
    rw [this, mulVec_zero]
  have e := parallel_step h hf.self_of_nhds.1 (df.of_le (by decide)) hf.self_of_nhds.2 0 0
  rw [(hp.pd 0).pd_eq, Q_pd_pd] at e
  unfold Constant at hc
  simpa [hc, g, eta_zero] using e

end

/-! The resulting rational functions, for affine-gluing across patches.
Constant-profile special case: affine. -/

def Fraction (q : Coeff) (f : X → ℝ) :=
  ∃ p, (∀ x, Q q x ≠ 0 → Q q x * f x = Q p x) ∧ (Constant q → p.2.2 = 0)

def RationalMap (q : Coeff) (F : X → X) :=
  ∀ i, Fraction q (fun x => F x i)

variable {f g : X → ℝ} {F G : X → X}

lemma Fraction.const (q : Coeff) (a : ℝ) : Fraction q (fun _ => a) := by
  refine ⟨a • q, fun x _ => by rw [Q_smul, mul_comm], fun h => ?_⟩
  simp [show q.2 = 0 from h]

lemma Fraction.mul (h : Fraction q f) (a : ℝ) : Fraction q (fun x => a * f x) := by
  obtain ⟨p, hp, hc⟩ := h
  exact ⟨a • p, fun x hx => by rw [Q_smul, ← hp x hx, mul_left_comm],
    fun h => by simp [hc h]⟩

lemma Fraction.add (h : Fraction q f) (hg : Fraction q g) : Fraction q (fun x => f x + g x) := by
  obtain ⟨p, hp, hc⟩ := h
  obtain ⟨t, ht, hd⟩ := hg
  exact ⟨p + t, fun x hx => by rw [Q_add, ← hp x hx, ← ht x hx, mul_add],
    fun h => by simp [hc h, hd h]⟩

lemma RationalMap.affine (h : RationalMap q F) (A : Matrix4) (b : X) :
    RationalMap q (fun x => b + A *ᵥ F x) := by
  intro i
  suffices m : ∀ s : Finset (Fin 4), Fraction q (fun x => ∑ j ∈ s, A i j * F x j) from
    (Fraction.const _ _).add (m Finset.univ)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Fraction.const q 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((h a).mul _).add ih

lemma RationalMap.eq (h : RationalMap q F) (g : RationalMap q G)
    (hx : Q q x ≠ 0) (e : F =ᶠ[𝓝 x] G) {y : X} (hy : Q q y ≠ 0) : F y = G y := by
  funext i
  obtain ⟨p, hp, -⟩ := h i
  obtain ⟨t, ht, -⟩ := g i
  have pt : p = t := coeff_eq (x := x) (by
    filter_upwards [e, (Q_continuous q).continuousAt.eventually_ne hx] with z hz hq
    rw [← hp z hq, ← ht z hq]
    simp only [hz])
  apply mul_left_cancel₀ hy
  rw [hp y hy, ht y hy, pt]

lemma RationalMap.scale (h : RationalMap q F) {r : ℝ} (hr : r ≠ 0) :
    RationalMap (r • q) F := by
  intro i
  obtain ⟨p, hp, hc⟩ := h i
  refine ⟨r • p, fun x hx => ?_, fun c => ?_⟩
  · rw [Q_smul] at hx
    rw [Q_smul, Q_smul, mul_assoc, hp x (right_ne_zero_of_mul hx)]
  · simp [hc ((smul_eq_zero.mp c).resolve_left hr)]

lemma RationalMap.centered (h : RationalMap q F) (hc : Constant q) (hp : Q q 0 ≠ 0)
    (z : F 0 = 0) (df : DifferentiableAt ℝ F 0) (y : X) :
    F y = jacmat F 0 *ᵥ y := by
  rw [hc.value] at hp
  funext i
  obtain ⟨p, ep, el⟩ := h i
  simp only [hc.value, hp, ne_eq, not_false_eq_true, forall_const] at ep
  have hz : p.1 = 0 := by
    simpa [Q, z, el hc] using (ep 0).symm
  have pd : q.1 • jacmat F 0 i = p.2.1 := funext fun j => by
    change q.1 * SmoothBranching.pd j F 0 i = _
    rw [← pd_apply df, ← pd_const_mul, funext ep, Q_pd, el hc]; simp
  apply mul_left_cancel₀ hp
  change _ = q.1 * (jacmat F 0 i ⬝ᵥ y)
  rw [ep, Q, hz, el hc, ← pd, smul_dotProduct]; simp

lemma Shape.rational [CurvatureAPI] [ConformalAPI]
    (h : Shape (pullback F (fun _ => eta 4)) q x)
    (d : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 F y ∧ (jacmat F y).det ≠ 0) :
    ∃ G, RationalMap q G ∧ F =ᶠ[𝓝 x] G := by
  have k := fun i => h.parallel (contDiffAt_pi.mp d.self_of_nhds.1 i) (by
    filter_upwards [d] with y dy
    have m := mink_metric 1 (F y)
    refine ⟨m.pullback (dy.1.of_le (by decide)) dy.2, ?_⟩
    have w : hessian (fun _ => eta 4) (fun v => v i) (F y) = 0 := bil_ext fun a b => by
      rw [bil_hessian_proj, christApply_const, zero_bil]; exact neg_zero
    exact (m.hessian_pullback (dy.1.of_le (by decide)) dy.2
      (contDiff_apply ℝ ℝ i).contDiffAt).trans (by rw [w, zero_pull]))
  choose p ep cp using k
  refine ⟨fun y i => Q (p i) y / Q q y, fun i =>
    ⟨p i, fun y hy => mul_div_cancel₀ _ hy, cp i⟩, ?_⟩
  filter_upwards [eventually_all.mpr ep, h] with y e hy
  exact funext fun i => (eq_div_iff hy.1.ne').mpr ((mul_comm ..).trans (e i))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
