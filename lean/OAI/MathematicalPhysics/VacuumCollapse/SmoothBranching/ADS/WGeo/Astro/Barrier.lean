module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.PolyBudget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Avoiding polynomial images of positive codimension

We give a quantitative simultaneous avoidance lemma by an elementary
polynomial method. Used for astroid steering on the sphere (reflecting
construction, ADS Chapter I).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith Ultra.Grow

section
open Set Polynomial

/-- Polynomial function of one variable. -/
def Degree (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ d ∧ f = fun t => p.eval t

namespace Degree

variable {d e : ℕ} {f g : ℝ → ℝ}

lemma mono (h : Degree d f) (hle : d ≤ e) : Degree e f :=
  let ⟨p,hp,r⟩ := h; ⟨p,hp.trans hle,r⟩

lemma const (a : ℝ) : Degree d (fun _ => a) :=
  ⟨C a, by simp, by simp⟩

lemma id : Degree 1 fun t => t :=
  ⟨X, by simp, by simp⟩

lemma add (hf : Degree d f) (hg : Degree d g) : Degree d (fun t => f t + g t) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p+q, natDegree_add_le_of_degree_le hp hq, by simp⟩

lemma neg (hf : Degree d f) : Degree d (fun t => -f t) := by
  obtain ⟨p,hp,rfl⟩ := hf
  exact ⟨-p, by simpa, by simp⟩

lemma sub (hf : Degree d f) (hg : Degree d g) : Degree d (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using add hf hg.neg

lemma mul (hf : Degree d f) (hg : Degree e g) : Degree (d+e) (fun t => f t * g t) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p*q, natDegree_mul_le_of_le hp hq, by simp⟩

lemma const_mul (hf : Degree d f) (a : ℝ) : Degree d (fun t => a * f t) :=
  ((const (d:=0) a).mul hf).mono (zero_add _).le

lemma mul_const (hf : Degree d f) (a : ℝ) : Degree d (fun t => f t * a) :=
  hf.mul (const (d:=0) a)

lemma line (a b : ℝ) : Degree 1 (fun t => a + t * b) :=
  add (const _) (id.mul_const _)

lemma comp (hf : Degree d f) (hg : Degree e g) : Degree (d*e) (fun t => f (g t)) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p.comp q, by rw [natDegree_comp]; gcongr, by simp⟩

variable {ι : Type*}

lemma sum (s : Finset ι) {u : ι → ℝ → ℝ} (h : ∀ i, Degree d (u i)) :
    Degree d (fun t => ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using add (h i) ih

lemma prod (s : Finset ι) {u : ι → ℝ → ℝ} (h : ∀ i, Degree d (u i)) :
    Degree (d * s.card) (fun t => ∏ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, mul_add, mul_one, add_comm]
    simpa only [Finset.prod_insert hi] using mul (h i) ih

lemma eq_zero (hf : Degree d f) {x : Fin (d+1) → ℝ} (hx : Function.Injective x)
    (hz : ∀ i, f (x i) = 0) (t : ℝ) : f t = 0 := by
  obtain ⟨p,hp,rfl⟩ := hf
  have e := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hx hz (by simpa using hp)
  simp [e]

lemma differentiable (hf : Degree d f) : Differentiable ℝ f :=
  by obtain ⟨p,-,rfl⟩ := hf; exact p.differentiable

lemma deriv_one_le (hf : Degree d f) (hb : ∀ t, |t| ≤ 1 → |f t| ≤ 1) :
    deriv f 1 ≤ (d:ℝ)^2 := by
  obtain ⟨p,hp,rfl⟩ := hf
  have h := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k:=1) le_rfl
    (degree_le_of_natDegree_le hp) (fun t ht => hb t (abs_le.mpr ht))
  rw [show deriv (fun t => p.eval t) 1 = (derivative p).eval 1 from (p.hasDerivAt 1).deriv]
  simpa [Chebyshev.derivative_T_eval_one] using h

lemma abs_deriv_one_le (hf : Degree d f) (hb : ∀ t, |t| ≤ 1 → |f t| ≤ 1) :
    |deriv f 1| ≤ (d:ℝ)^2 := by
  have h := deriv_one_le hf.neg fun t ht => (abs_neg _).trans_le (hb t ht)
  rw [deriv.fun_neg] at h
  exact abs_le.mpr ⟨neg_le.mp h, deriv_one_le hf hb⟩

lemma markov {a b C x : ℝ} (hf : Degree d f) (hlen : 1 ≤ b-a)
    (hC : 0 < C) (hb : ∀ t ∈ Icc a b, |f t| ≤ C) (hx : x ∈ Icc a b) :
    |deriv f x| ≤ 4 * (d:ℝ)^2 * C := by
  obtain ⟨lo,hi⟩ := hx
  obtain ⟨q,hq,h⟩ : ∃ q : ℝ, |q| = 1/4 ∧ ∀ t : ℝ, |t| ≤ 1 → x + (t-1)*q ∈ Icc a b := by
    rcases le_total ((a+b)/2) x with e | e
    · exact ⟨1/4, by norm_num, fun t ht => by
        obtain ⟨l,h⟩ := abs_le.mp ht
        constructor <;> rarith [l,h,e,hlen,hi]⟩
    · exact ⟨-1/4, by norm_num, fun t ht => by
        obtain ⟨l,h⟩ := abs_le.mp ht
        constructor <;> rarith [l,h,e,hlen,lo]⟩
  let g (t : ℝ) := x + (t-1)*q
  have g1 : g 1 = x := by dsimp [g]; ring
  have dg : HasDerivAt g q 1 := by
    simpa only [one_mul] using (((hasDerivAt_id' (1:ℝ)).sub_const 1).mul_const q).const_add x
  have gg : Degree 1 g := add (const _) ((id.sub (const _)).mul_const _)
  have e := (((hf.comp gg).mono (mul_one _).le).const_mul C⁻¹).abs_deriv_one_le fun t ht => by
    simp only [abs_mul, abs_inv, abs_of_pos hC]
    rw [inv_mul_le_iff₀ hC, mul_one]
    exact hb _ (h t ht)
  change |deriv (fun t => C⁻¹ * (f ∘ g) t) 1| ≤ _ at e
  rw [(((hf.differentiable _).hasDerivAt.comp _ dg).const_mul _).deriv,
    g1, abs_mul, abs_inv, abs_of_pos hC, abs_mul, hq, inv_mul_le_iff₀ hC] at e
  rarith [e]

end Degree

/-- A grid detects polynomials. -/
private lemma grid {ι : Type*} [Fintype ι] {d : ℕ} {f : (ι → ℝ) → ℝ}
    (h : ∀ x y, Degree d (fun t => f (x + t • y)))
    {a : Fin (d+1) → ℝ} (ha : Function.Injective a)
    (hz : ∀ j, f (a ∘ j) = 0) (x : ι → ℝ) :
    f x = 0 := by
  classical
  suffices ∀ (S : Finset ι) (y : ι → ℝ), (∀ i ∉ S, y i ∈ range a) → f y = 0 from
    this Finset.univ x (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y hy
    choose j e using (fun i => hy i (Finset.notMem_empty i))
    rw [← show a ∘ j = y from funext e]
    exact hz j
  | insert i S _ ih =>
    intro y hy
    let v : ι → ℝ := Pi.single i 1
    have e (j : Fin (d+1)) : f (y - y i • v + a j • v) = 0 := by
      apply ih
      intro k hk
      by_cases he : k = i
      · exact ⟨j, by rw [he]; simp [v]⟩
      · simpa [v,Pi.single_eq_of_ne he] using hy k (by simpa [he] using hk)
    simpa only [sub_add_cancel] using (h _ _).eq_zero ha e (y i)

/-- Tensor-product cardinal interpolation. -/
private def barrier {n d : ℕ} (a : Fin (d+1) → ℝ)
    (p : (Fin n → Fin (d+1)) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j, p j * ∏ i, (Lagrange.basis Finset.univ a (j i)).eval (x i)

variable {n d : ℕ} {a : Fin (d+1) → ℝ}

private lemma barrier_vals (ha : Function.Injective a) (p : (Fin n → Fin (d+1)) → ℝ)
    (j : Fin n → Fin (d+1)) :
    barrier a p (a ∘ j) = p j := by
  classical
  unfold barrier
  rw [Finset.sum_eq_single j]
  · simp only [Function.comp_apply]
    rw [Finset.prod_eq_one fun _ _ => Lagrange.eval_basis_self ha.injOn (Finset.mem_univ _),
      mul_one]
  · intro k _ hkj
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hkj
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Lagrange.eval_basis_of_ne hi (Finset.mem_univ _)),
      mul_zero]
  · simp

private lemma barrier_deg {k : ℕ} (ha : Function.Injective a)
    (p : (Fin n → Fin (d+1)) → ℝ) (x : ℝ → Fin n → ℝ)
    (hx : ∀ i, Degree k (fun t => x t i)) :
    Degree (d * k * n) (fun t => barrier a p (x t)) := by
  unfold barrier
  apply Degree.sum _ (fun j => Degree.const_mul _ _)
  intro j
  refine (Degree.prod (d:=d*k) _ (fun i => ?_)).mono (by simp)
  have h : Degree d fun t => (Lagrange.basis Finset.univ a (j i)).eval t :=
    ⟨_, by rw [Lagrange.natDegree_basis ha.injOn (Finset.mem_univ _)]; simp, rfl⟩
  exact h.comp (hx i)

variable {I : Type*} [Fintype I] {m k : ℕ}

/-- Find one polynomial which vanishes on all the images. The
dimension count uses samples of the restrictions to the images,
not coefficients. -/
private lemma exists_wall (f : I → (Fin m → ℝ) → Fin n → ℝ)
    (hf : ∀ i x y j, Degree k (fun t => f i (x + t • y) j))
    (d : ℕ) (hcard : Fintype.card I * (d*k*n+1)^m < (d+1)^n) :
    ∃ P : (Fin n → ℝ) → ℝ, Continuous P ∧
      (∀ x y, Degree (d*n) (fun t => P (x + t • y))) ∧
      (∃ x, ‖x‖ ≤ 1 ∧ P x ≠ 0) ∧ (∀ i y, P (f i y) = 0) := by
  classical
  let e : ℕ ↪ Icc (-1:ℝ) 1 := Set.Infinite.natEmbedding _ (Icc_infinite (by norm_num))
  let a : Fin (d+1) → ℝ := fun i => e i
  have ha : Function.Injective a := Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
  let b : Fin (d*k*n+1) → ℝ := fun i => e i
  have hb : Function.Injective b := Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
  let L : ((Fin n → Fin (d+1)) → ℝ) →ₗ[ℝ] ((I × (Fin m → Fin (d*k*n+1))) → ℝ) :=
    { toFun := fun p r => barrier a p (f r.1 (b ∘ r.2))
      map_add' := fun p q => by ext; simp [barrier, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c p => by ext; simp [barrier, mul_assoc, Finset.mul_sum] }

  have ni : ¬ Function.Injective L := fun hi => by
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi] at h
    exact Nat.not_lt_of_ge (by simpa using h) hcard
  obtain ⟨p,hp,hne⟩ : ∃ p, L p = 0 ∧ p ≠ 0 := by
    obtain ⟨p,q,hpq,h⟩ := Function.not_injective_iff.mp ni
    exact ⟨p-q, by rw [map_sub,hpq,sub_self], sub_ne_zero.mpr h⟩
  refine ⟨barrier a p, ?_, fun x y => ?_, ?_, fun i => ?_⟩
  · unfold barrier
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (Lagrange.basis _ a (j i)).differentiable.continuous.comp (continuous_apply i))
  · simpa using barrier_deg ha p (fun t => x + t • y) fun i => Degree.line _ _
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    exact ⟨a ∘ j, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs]; exact abs_le.mpr (e (j i)).2, by rw [barrier_vals ha]; exact hj⟩
  · exact grid (fun x y => barrier_deg ha p _ (hf i x y)) hb fun j => congrFun hp (i,j)

/-- A simultaneous avoidance radius proportional to the inverse
square of the number of maps (with fixed degree and dimensions). -/
def radius (n m k l : ℕ) : ℝ :=
  1 / (8 * ((l : ℝ) * ((k:ℝ)*n+1)^m * n + 1)^2)

/-- A bounded-degree polynomial immersion, or even an arbitrary
polynomial map, in positive codimension has to miss a whole ball.
Here we avoid several such images at once.
-/
lemma avoidance (hm : m < n) (f : I → (Fin m → ℝ) → Fin n → ℝ)
    (hf : ∀ i x y j, Degree k (fun t => f i (x + t • y) j)) :
    ∃ b : Fin n → ℝ, ‖b‖ ≤ 1 ∧ ∀ i y, radius n m k (Fintype.card I) < ‖b - f i y‖ := by
  let d := Fintype.card I * (k*n+1)^m
  have hc : Fintype.card I * (d*k*n+1)^m < (d+1)^n := calc
    _ ≤ Fintype.card I * ((k*n+1)*(d+1))^m := by gcongr; nlinarith
    _ = d * (d+1)^m := by rw [mul_pow, ← mul_assoc]
    _ < (d+1) * (d+1)^m := by gcongr; exact Nat.lt_succ_self _
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (Nat.succ_pos _) hm
  obtain ⟨P,cp,deg,⟨w,hw,nw⟩,van⟩ := exists_wall f hf d hc

  have wmem : w ∈ Metric.closedBall 0 1 := by simpa using hw
  obtain ⟨x,hx,big⟩ := (isCompact_closedBall ..).exists_isMaxOn ⟨w,wmem⟩ cp.abs.continuousOn
  have pos : 0 < |P x| := (abs_pos.mpr nw).trans_le (big wmem)
  let D : ℝ := (d*n : ℕ)
  let t := radius n m k (Fintype.card I)
  have te : t = 1 / (8 * (D+1)^2) := by dsimp [t,radius,D,d]; push_cast; rfl
  have dn : 0 ≤ D := Nat.cast_nonneg _
  have tp : 0 < t := by rw [te]; positivity
  have tl : t ≤ 1 := by
    rw [te, div_le_one (by positivity)]
    rarith [dn, dn*dn]
  let b := (1-t) • x
  refine ⟨b, ?_, fun i y => ?_⟩
  · simpa only [b,norm_smul,Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr tl)] using
      (mul_le_of_le_one_left (norm_nonneg x) (sub_le_self 1 tp.le)).trans
        (show ‖x‖ ≤ 1 by simpa using hx)
  by_contra! bad
  let z := t⁻¹ • (f i y - b)
  have hz : z ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    dsimp only [z]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos tp,inv_mul_le_iff₀ tp, mul_one,norm_sub_rev]
    exact bad
  let p (s : ℝ) := P (x + s • (z-x))
  have dp : Degree (d*n) p := deg _ _
  have hb (s : ℝ) (hs : s ∈ Icc 0 1) : |p s| ≤ |P x| := by
    have h := (convex_closedBall ..).segment_subset hx hz
    rw [segment_eq_image'] at h
    exact big (h ⟨s,hs,rfl⟩)
  have e := (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => dp.differentiable _) (fun _ h => dp.markov (by simp) pos hb h)
    (left_mem_Icc.mpr zero_le_one) (show t ∈ Icc 0 1 from ⟨tp.le,tl⟩)
  have eq : x + t • (z-x) = f i y := by
    dsimp only [z,b]
    rw [smul_sub, smul_inv_smul₀ tp.ne', sub_smul, one_smul]
    abel
  have den : 0 < 8 * (D+1)^2 := by positivity
  change ‖p t - p 0‖ ≤ 4 * D^2 * |P x| * ‖t - 0‖ at e
  unfold p at e
  rw [eq, van, zero_smul, add_zero, zero_sub, norm_neg, sub_zero,
      Real.norm_eq_abs t, abs_of_pos tp, Real.norm_eq_abs, te,
      ← mul_div_assoc, le_div_iff₀ den, mul_one, mul_comm (4 * _),
      mul_le_mul_iff_right₀ pos] at e
  rarith [e,dn,dn*dn]

end

section
open Ultra Taylor Filter Set
open scoped FastInstances FastInstances.Normed

lemma Degree.power_id (d : ℕ) : Degree d (fun t => t ^ d) :=
  ⟨Polynomial.X ^ d, by simp, by simp⟩

lemma Degree.sum' {d : ℕ} {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Degree d (f i)) : Degree d (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..)) (ih fun j m => h j (Finset.mem_insert_of_mem m))

lemma Degree.of_line {d k : ℕ} {f : V k → ℝ} (h : IsPoly d f)
    (x y : V k) : Degree d (fun t => f (x + t • y)) := by
  simp only [h.add_eq_sum x, mon_smul, smul_eq_mul]
  exact sum' _ (fun s m => (((power_id _).mono (mem_through.mp m)).mul_const _).mul_const _)

/-! ## Avoiding affine bad events with parameters

An event at p is a near-zero of

    g(p) + A(p)b

in the cube variable b (seven-dimensional). The functions are smooth,
but g and its derivatives can be very large compared with A. We'll
use this with g obtained by dividing by the signal amplitude;
a naive mesh count can have severe losses. Instead cover the bad set
in the cube to high accuracy by polynomial images in positive
codimension.
-/

namespace Screen
open scoped Ultra.Auction

variable {k : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma compress (A : V 7 →L[ℝ] Y) (L : Y →L[ℝ] V (k+1)) (R : V (k+1) →L[ℝ] V 7)
    (h : ∀ v, L (A (R v)) = v) :
    ∃ (P : V 6 →L[ℝ] V k) (Q : V 6 →L[ℝ] V 7),
      ∀ u b, ∃ y, P y = u ∧ Q y = b - R (L (A b)) := by
  let F := (L.comp A).toLinearMap
  have range : F.range = ⊤ := LinearMap.range_eq_top.mpr fun v => ⟨R v, h v⟩
  have rank := F.finrank_range_add_finrank_ker
  rw [range, finrank_top] at rank
  have size : Module.finrank ℝ (V 6) = Module.finrank ℝ (V k × F.ker) := by
    rw [Module.finrank_prod]
    simp only [V, Module.finrank_pi, Fintype.card_fin] at rank ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ size
  refine ⟨((LinearMap.fst ..).comp e.toLinearMap).toContinuousLinearMap,
    (F.ker.subtype.comp ((LinearMap.snd ..).comp e.toLinearMap)).toContinuousLinearMap, fun u b => ?_⟩
  have m : b - R (F b) ∈ F.ker := LinearMap.mem_ker.mpr (by
    rw [map_sub, show F (R (F b)) = _ from h _, sub_self])
  obtain ⟨y, ey⟩ := e.surjective (u, ⟨_, m⟩)
  exact ⟨y, congrArg Prod.fst ey, congrArg (fun p => p.2.val) ey⟩

def develop (Q : V 6 →L[ℝ] V 7) (B : Y →L[ℝ] V 7) (g : V 6 → Y)
    (a : V 6 → V 7 →L[ℝ] Y) : ℕ → V 6 → V 7
  | 0 => fun _ => 0
  | j+1 => fun y => Q y - B (g y + a y (develop Q B g a j y))

lemma develop_poly (Q : V 6 →L[ℝ] V 7) (B : Y →L[ℝ] V 7) {g : V 6 → Y}
    {a : V 6 → V 7 →L[ℝ] Y} {D : ℕ} (G : IsPoly D g) (A : IsPoly D a) (j : ℕ) :
    IsPoly (j * D + 1) (develop Q B g a j) := by
  induction j with
  | zero => exact .zero
  | succ j ih =>
    have le : D + (j * D + 1) ≤ j.succ * D + 1 := by rw [Nat.succ_mul]; omega
    rw [develop]
    exact ((IsPoly.id.clm Q).mono (by omega)).sub
      (((G.mono (by omega)).add
        ((A.bilinear (ContinuousLinearMap.id ..) ih).mono le)).clm B)

variable {d : Budget} {x : Hy ℝ}

lemma recovers {Q : Hy (V 6 →L[ℝ] V 7)} {B : Hy (Y →L[ℝ] V 7)} {g : Hy (V 6 → Y)}
    {a : Hy (V 6 → V 7 →L[ℝ] Y)} {y : Hy (V 6)} {b : Hy (V 7)} {n : ℕ}
    (small : x ≲[d] 1)
    (fit : ‖b - (Q y - B (g y + a y b))‖ ≲[d] x^n)
    (bound : ‖b‖ ≲[d] 1) (map : ‖B‖ ≲[d] 1) (rate : ‖a y‖ ≲[d] x) :
    ‖b - develop Q B g a n y‖ ≲[d] x ^ n := by
  induction n with
  | zero => simpa only [develop, sub_zero, pow_zero]
  | succ n ih =>
    have prev := ih (fit.trans (by simp only [pow_succ']; ugrow [small]))
    apply fit.norm_gap_trans
    simp only [develop, sub_sub_sub_cancel_left, ← map_sub, add_sub_add_left_eq_sub]
    simpa only [pow_succ'] using PB.map_one map (PB.map rate prev.norm_gap_symm)

/-- Shear-test parameter domain: nonnegative cube. -/
def box (k : ℕ) : Set (V k) := Set.univ.pi (fun _ => Icc 0 1)

lemma convex : Convex ℝ (box k) := convex_pi (fun _ _ => convex_Icc ..)

def centered (m : ℕ) (g : V k → Y) (c : V k) : V k → Y :=
  fun p => cut m (fun v => g (c+v)) (p-c)

lemma polynomial (m : ℕ) (g : V k → Y) (c : V k) : IsPoly m (centered m g c) :=
  isPoly_cut.comp_one (IsPoly.id.sub (.const _))

lemma remainder {g : Hy (V k → Y)} {c p : Hy (V k)} {C : Hy ℝ} {m : ℕ}
    (h : ∀ z : Hy (V k), Ev (z ∈ box k) → AllJetAt d C g z)
    (cm : Ev (c ∈ box k)) (pm : Ev (p ∈ box k)) (near : ‖p-c‖ ≲[d] x) :
    ‖g p - centered m g c p‖ ≲[d] C * x ^ (m+1) := by
  have j (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 1)) :=
    (h _ (show Ev (c + t • (p-c) ∈ box k) from by
      filter_upwards [cm, pm, ht] with _ cm pm ht
      apply convex.segment_subset cm pm
      rw [segment_eq_image']; exact ⟨_, ht, rfl⟩) (m+1)).comp_add_left c
  simpa only [centered, add_sub_cancel] using
    (PB.sub_cut (x := p-c) (d := m) j).trans (.mul .rfl (near.pow _))

structure Regular (d : Budget) (x : Hy ℝ) (m : ℕ) (g : Hy (V k → Y))
    (a : Hy (V k → V 7 →L[ℝ] Y)) : Prop where
  a_jet : ∀ p : Hy (V k), Ev (p ∈ box k) → AllJetAt d 1 a p
  g_jet : ∀ p : Hy (V k), Ev (p ∈ box k) → AllJetAt d (x^m)⁻¹ g p
  rank (p : Hy (V k)) : Ev (p ∈ box k) →
    ∃ (L : Hy (Y →L[ℝ] V (k+1))) (R : Hy (V (k+1) →L[ℝ] V 7)),
      ‖R.comp L‖ ≲[d] 1 ∧ Ev (∀ v, L (a p (R v)) = v)

def Bad (x : ℝ) (g : V k → Y) (a : V k → V 7 →L[ℝ] Y) (p : V k) (b : V 7) :=
  ‖b‖ ≤ 1 ∧ ‖g p + a p b‖ ≤ x^12

def Poster (x : ℝ) (m : ℕ) (g : V k → Y) (a : V k → V 7 →L[ℝ] Y)
    (c : V k) (w : V 6 → V 7) :=
  IsPoly (12 * (m+12) + 1) w ∧ ∀ p ∈ box k, ‖p-c‖ ≤ x →
    ∀ b, Bad x g a p b → ∃ y, ‖b - w y‖ ≤ x^10

variable {m : ℕ} {g : Hy (V k → Y)} {a : Hy (V k → V 7 →L[ℝ] Y)}
    (pos : Ev (0 < x)) (tiny : x ≺[d] 1) (h : Regular d x m g a)
include pos tiny h

lemma patch_data {c p : Hy (V k)} {b : Hy (V 7)}
    (cm : Ev (c ∈ box k)) (pm : Ev (p ∈ box k))
    (near : ‖p-c‖ ≲[d] x) (bad : Ev (Bad x g a p b)) :
    ‖centered (m+12) g c p + centered (m+12) a c p b‖ ≲[d] x^12 ∧
    ‖centered (m+12) a c p - a c‖ ≲[d] x := by
  have bound : ‖b‖ ≲[d] 1 := PB.le .rfl (bad.mono fun h => h.1)
  have rg := (remainder (m := m+12) h.g_jet cm pm near).norm_gap_symm
  have ra := (remainder (m := m+12) h.a_jet cm pm near).norm_gap_symm
  simp only [pow_add, pow_one, one_mul] at ra rg
  have cheap : x^m ≲[d] 1 := by simpa only [one_pow] using tiny.bound.pow m
  have p : Ev (0 < x^m) := pos.mono (fun h => pow_pos h _)
  constructor
  · have t := PB.map ra bound
    simp only [mul_one, sub_apply] at t
    apply PB.congr
      (PB.add
        (PB.add (rg.trans (by ugrow [tiny, p])) (t.trans (by ugrow [tiny, cheap])))
        (PB.le .rfl (bad.mono fun h => h.2)))
    exact .of_forall (by intro; abel)
  · apply (ra.trans (by ugrow [tiny, cheap])).norm_gap_trans
    refine (PB.lip (A := 1) (fun z hz => h.a_jet z ?_ 1)).trans ?_
    · filter_upwards [cm, pm, hz] with _ c p z using convex.segment_subset p c z
    · simpa only [one_mul]

lemma poster :
    Ev (∀ c ∈ box k, ∃ w, Poster x m g a c w) := by
  refine ev_forall.mpr fun c => ev_imp.mpr fun cm => ?_
  obtain ⟨L, R, map, full⟩ := h.rank _ cm
  obtain ⟨P, hz⟩ := ev_exists.mp (full.mono fun e => compress _ _ _ e)
  obtain ⟨Q, hz⟩ := ev_exists.mp hz
  let B : Hy (Y →L[ℝ] V 7) := R.comp L
  let G : Hy (V 6 → Y) := fun y => centered (m+12) g c (P y)
  let A : Hy (V 6 → V 7 →L[ℝ] Y) := fun y => centered (m+12) a c (P y) - a c
  refine ev_exists.mpr ⟨develop Q B G A 12, Ev.and (.of_forall (by
    intro; exact develop_poly _ _ ((polynomial _ g c).comp_one (IsPoly.id.clm P))
      (((polynomial _ a c).comp_one (IsPoly.id.clm P)).sub (.const _)) _)) ?_⟩
  refine ev_forall.mpr fun p => ev_imp.mpr fun pm => ev_imp.mpr fun small =>
    ev_forall.mpr fun b => ev_imp.mpr fun bad => ?_
  obtain ⟨y, ey⟩ := ev_exists.mp (hz.mono fun hz => hz p b)
  obtain ⟨t, u⟩ := patch_data pos tiny h cm pm (PB.le .rfl small) bad
  have cover : ‖b - develop Q B G A 12 y‖ ≲[d] x^12 := by
    refine recovers tiny.bound ?_ (PB.le .rfl (bad.mono fun e => e.1)) map ?_
    · apply PB.congr (PB.map_one map t)
      filter_upwards [ey] with i e
      change B _ = b - (Q y - B (G y + A y b))
      unfold G A
      rw [e.1, show Q y = b - B (a c b) from e.2, sub_apply, ← add_sub_assoc, map_sub]
      abel
    · apply PB.congr u
      filter_upwards [ey] with i e
      unfold A; rw [e.1]
  exact ev_exists.mpr ⟨y, by ugrow [cover, tiny, pos]⟩

omit pos tiny h

lemma grid_net {x : ℝ} (xp : 0 < x) :
    ∃ c : (Fin k → Fin (⌊x⁻¹⌋₊ + 1)) → V k, (∀ i, c i ∈ box k) ∧
      ∀ p ∈ box k, ∃ i, ‖p - c i‖ ≤ x := by
  have le {t : ℝ} (tn : 0 ≤ t) : ⌊t/x⌋₊ * x ≤ t :=
    (le_div_iff₀ xp).mp (Nat.floor_le (div_nonneg tn xp.le))
  refine ⟨fun i j => (i j).val * x, fun i j _ => ⟨by positivity, ?_⟩, fun p pm => ?_⟩
  · exact (le_div_iff₀ xp).mp ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (i j).isLt)).trans
      (by rw [one_div]; exact Nat.floor_le (by positivity)))
  · have size (j : Fin k) : ⌊p j / x⌋₊ < ⌊x⁻¹⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.floor_mono (by
        rw [← one_div]
        exact div_le_div_of_nonneg_right (pm j trivial).2 xp.le))
    refine ⟨fun j => ⟨_, size j⟩, (pi_norm_le_iff_of_nonneg xp.le).mpr fun j => ?_⟩
    change ‖p j - ⌊p j / x⌋₊ * x‖ ≤ x
    have lb := le (pm j trivial).1
    have ub := (div_lt_iff₀ xp).mp (Nat.lt_floor_add_one (p j / x))
    rw [Real.norm_of_nonneg (sub_nonneg.mpr lb)]
    rarith [ub]

abbrev Grid (k : ℕ) (x : ℝ) := Fin k → Fin (⌊x⁻¹⌋₊ + 1)

def Safe (x : ℝ) (g : V k → Y) (a : V k → V 7 →L[ℝ] Y) (b : V 7) :=
  ∀ p ∈ box k, x^12 < ‖g p + a p b‖

lemma net_family {x : ℝ} (xp : 0 < x) {g : V k → Y} {a : V k → V 7 →L[ℝ] Y}
    (poster : ∀ c ∈ box k, ∃ w, Poster x m g a c w) :
    ∃ f : Grid k x → V 6 → V 7, (∀ i, IsPoly (12*(m+12)+1) (f i)) ∧
      ∀ b, ‖b‖ ≤ 1 → (∀ i y, x^10 < ‖b - f i y‖) → Safe x g a b := by
  obtain ⟨c, hc, net⟩ := grid_net (k := k) xp
  choose f post using (fun i => poster (c i) (hc i))
  refine ⟨f, fun i => (post i).1, fun b hb far p pm => lt_of_not_ge fun e => ?_⟩
  obtain ⟨i, near⟩ := net p pm
  obtain ⟨y, bad⟩ := (post i).2 _ pm near b ⟨hb, e⟩
  exact (far i y).not_ge bad

include pos tiny in
lemma clears_radius (D : ℕ) :
    Ev (x^10 ≤ radius 7 6 D (Fintype.card (Grid 2 x ⊕ Grid 1 x))) := by
  simp only [Grid, radius, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have c := Budget.Bound.const (b := d) (D : ℝ)
  aprice [c, pos, tiny, pos.mono fun p => Nat.floor_le (inv_nonneg.mpr p.le)]

include pos tiny in
theorem two_events {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : Hy (V 2 → Y)} {a : Hy (V 2 → V 7 →L[ℝ] Y)}
    {g' : Hy (V 1 → Z)} {a' : Hy (V 1 → V 7 →L[ℝ] Z)}
    (h : Regular d x m g a) (h' : Regular d x m g' a') :
    Ev (∃ b : V 7, ‖b‖ ≤ 1 ∧ Safe x g a b ∧ Safe x g' a' b) := by
  filter_upwards [pos, poster pos tiny h, poster pos tiny h',
    clears_radius pos tiny (12*(m+12)+1)] with i pos p p' r
  obtain ⟨f, poly, hf⟩ := net_family pos p
  obtain ⟨f', poly', hf'⟩ := net_family pos p'
  have both : ∀ i, IsPoly (12*(m+12)+1) (Sum.elim f f' i)
    | .inl i => poly i
    | .inr i => poly' i
  obtain ⟨b, hb, far⟩ := avoidance (by decide) _ (fun i x y j =>
    Degree.of_line ((both i).apply j) x y)
  exact ⟨b, hb, hf b hb (fun i y => r.trans_lt (far (.inl i) y)),
    hf' b hb (fun i y => r.trans_lt (far (.inr i) y))⟩

end Screen

end

namespace Screen

/-! ## A rank test by approximate triangularization -/

open Ultra Filter
open scoped FastInstances FastInstances.Normed

variable {k : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {d : Budget} {A : Hy (X →L[ℝ] V k)}

def Prefix (d : Budget) (n : ℕ) (y : Hy (V k)) : Prop :=
  ∀ i : Fin k, i.val < n → y i ≺[d] 1

structure Solver (d : Budget) (A : Hy (X →L[ℝ] V k)) (n : ℕ)
    (R : Hy (V k →L[ℝ] X)) : Prop where
  bound : ‖R‖ ≲[d] 1
  correct : Ev (∀ i : Fin k, i.val < n → ∀ y, A (R y) i = y i)
  small : ∀ y : Hy (V k), Prefix d n y → ‖R y‖ ≺[d] 1

lemma pivot (ba : ‖A‖ ≲[d] 1) {i : Fin k} {R : Hy (V k →L[ℝ] X)}
    (h : Solver d A i.val R) {x : Hy X} (bx : ‖x‖ ≲[d] 1)
    (px : Prefix d i.val (A x)) (diag : A x i ≐[d] 1) :
    ∃ e : Hy X, ‖e‖ ≲[d] 1 ∧ Ev (A e i = 1 ∧ ∀ j < i, A e j = 0) := by
  let z : Hy X := x - R (A x)
  have small : A (R (A x)) i ≺[d] 1 := by vgrow [h.small _ px, ba]
  have bz : ‖z‖ ≲[d] 1 := bx.norm_sub (h.small _ px).bound
  have u : A z i ≐[d] 1 := by
    simp only [z, map_sub, Pi.sub_apply]
    ugrow [small, diag]
  have ne : Ev (A z i ≠ 0) := by ugrow [u]
  refine ⟨(A z i)⁻¹ • z, by vgrow [bz, u], ?_⟩
  filter_upwards [ne, h.correct] with _ ne p
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨inv_mul_cancel₀ ne, fun j hj => ?_⟩
  simp only [z, map_sub, Pi.sub_apply, p j hj, sub_self, mul_zero]

lemma step (ba : ‖A‖ ≲[d] 1) {i : Fin k} {R : Hy (V k →L[ℝ] X)}
    (h : Solver d A i.val R) {e : Hy X} (be : ‖e‖ ≲[d] 1)
    (clean : Ev (A e i = 1 ∧ ∀ j < i, A e j = 0)) :
    ∃ Q, Solver d A (i.val + 1) Q := by
  let P : V k →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L : Hy (V k →L[ℝ] ℝ) := P - P.comp (A.comp R)
  have bl : ‖L‖ ≲[d] 1 := by
    have bp : ‖P‖ ≲[d] 1 := .const _
    unfold L
    vgrow [bp, ba, h.bound]
  refine ⟨R + L.smulRight e, h.bound.norm_add ?_, ?_, fun y p => ?_⟩
  · simp only [ContinuousLinearMap.norm_smulRight_apply]
    ugrow [bl, be]
  · filter_upwards [clean, h.correct] with _ c a j m y
    change A (R y + (y i - A (R y) i) • e) j = y j
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_eq_of_le (show j ≤ i from Nat.lt_succ_iff.mp m) with l|rfl
    · rw [c.2 j l, mul_zero, add_zero, a j l]
    · rw [c.1, mul_one, add_sub_cancel]
  · have t := h.small y (fun j m => p j (Nat.lt_trans m (Nat.lt_succ_self _)))
    refine t.norm_add ?_
    change ‖(y i - A (R y) i) • e‖ ≺[d] 1
    vgrow [p i (Nat.lt_succ_self _), ba, t, be]

lemma right_inverse (ba : ‖A‖ ≲[d] 1)
    (columns : ∀ i : Fin k, ∃ x : Hy X, ‖x‖ ≲[d] 1 ∧ Prefix d i.val (A x) ∧ A x i ≐[d] 1) :
    ∃ R : Hy (V k →L[ℝ] X), ‖R‖ ≲[d] 1 ∧ Ev (∀ y, A (R y) = y) := by
  have sol (n : ℕ) (m : n ≤ k) : ∃ R, Solver d A n R := by
    induction n with
    | zero =>
      refine ⟨0, ?_, .of_forall (by simp), fun _ _ => ?_⟩ <;>
        simp only [norm_zero, zero_apply] <;> ugrow []
    | succ n ih =>
      let i : Fin k := ⟨n, m⟩
      obtain ⟨R, h⟩ := ih (Nat.le_of_succ_le m)
      obtain ⟨_, bx, px, diag⟩ := columns i
      obtain ⟨_, be, clean⟩ := pivot ba h bx px diag
      exact step ba h be clean
  obtain ⟨R, h⟩ := sol k le_rfl
  exact ⟨R, h.bound, h.correct.mono fun e y => funext fun i => e i i.isLt y⟩

end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro
