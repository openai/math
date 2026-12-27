module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Clean
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Heat kernel on conjugation-invariant lattices (complexified)

We use `z,w` coordinates, specializing afterwards to `w = conj z`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
open Complex Filter Set MeasureTheory
open scoped ComplexConjugate Real Topology

/-! Single strand (period `a`), via Jacobi theta. -/

section Strand

private def glint (a : ℝ) (x t : ℂ) (n : ℤ) : ℂ :=
  exp (-π * (x+a*n)^2 * t)

private lemma glint_jacobi (a : ℝ) (x t : ℂ) (n : ℤ) :
    glint a x t n = exp (-π*x^2*t) *
      jacobiTheta₂_term n (x*a*t*I) (a^2*t*I) := by
  rw [glint,jacobiTheta₂_term,← exp_add]
  congr 1
  grind [I_sq]

private lemma local_bound {X : Type} [TopologicalSpace X] {x : X} (f : X → ℝ)
    (h : ContinuousAt f x) : ∃ C, ∀ᶠ y in 𝓝 x, f y ≤ C :=
  ⟨f x + 1,(h.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩

private lemma glint_bound {a : ℝ} (ha : 0 < a) {p : V} (hp : 0 < p.1.re)
    (x : ℂ × ℂ → ℂ) (cx : Continuous x) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ᶠ q in 𝓝 p, ∀ n, ‖glint a (x q.2) q.1 n‖ ≤ g n := by
  obtain ⟨A,hA⟩ := local_bound (x := p) (fun q => |(x q.2*a*q.1*I).im|) (by fun_prop)
  obtain ⟨B,hB⟩ := local_bound (x := p) (fun q => ‖exp (-π*(x q.2)^2*q.1)‖) (by fun_prop)
  let ht : 0 < a^2 * (p.1.re / 2) := by positivity
  have s := summable_pow_mul_jacobiTheta₂_term_bound A ht 0
  simp only [pow_zero,one_mul] at s
  refine ⟨_, s.mul_left B, ?_⟩
  have hpos := (continuous_re.comp continuous_fst).continuousAt (x := p)
  filter_upwards [hA,hB,hpos.eventually (lt_mem_nhds (half_lt_self hp))] with q A' B' hq n
  rw [glint_jacobi,norm_mul]
  refine mul_le_mul B' (norm_jacobiTheta₂_term_le ht A' ?_ n)
    (norm_nonneg _) ((norm_nonneg _).trans B')
  rw [mul_I_im,← ofReal_pow,re_ofReal_mul]
  gcongr; exact hq.le

private def dual (a : ℝ) (x : ℂ) (t : ℝ) :=
  jacobiTheta₂ (x/a) ((t/a^2)*I)

private lemma poisson {a : ℝ} (ha : 0 < a) (x : ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (glint a x t) (dual a x t⁻¹ / (a * Real.sqrt t)) := by
  have h : 0 < ((a:ℂ)^2*t*I).im := by
    rw [mul_I_im,← ofReal_pow,re_ofReal_mul,ofReal_re]; positivity
  simp_rw [show glint a x t = _ from funext (glint_jacobi a x t)]
  convert! (hasSum_jacobiTheta₂_term _ h).mul_left _ using 1
  rw [jacobiTheta₂_functional_equation]
  have i : -I * ((a:ℂ)^2*t*I) = a^2*t := by linear_combination -(a:ℂ)^2*t * I_sq
  rw [i]
  have A : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have T : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have sq : ((a:ℂ)^2*t) ^ (1/2:ℂ) = a * Real.sqrt t := by
    have k := ofReal_cpow (show 0 ≤ a^2*t by positivity) (1/2)
    rw [← Real.sqrt_eq_rpow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le] at k
    push_cast at k
    exact k.symm
  rw [sq,
    show x*a*t*I / (a^2*t*I) = x/a by field_simp,
    show -1 / ((a:ℂ)^2*t*I) = ↑(t⁻¹) / a^2 * I by
      push_cast; field_simp; linear_combination -I_sq]
  rw [show -(π:ℂ)*I*(x*a*t*I)^2 / (a^2*t*I) = -(-π*x^2*t) by
        field_simp; linear_combination -x^2 * I_sq,
    exp_neg]
  unfold dual
  field_simp

private lemma dual_decay {a d : ℝ} (ha : 0 < a) (hd : d ≤ π * ((1/a^2)/2))
    (x : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ t : ℝ, 1 ≤ t →
      ‖dual a y t - 1‖ ≤ Real.exp (-d*t) * C := by
  obtain ⟨A,hA⟩ := local_bound (x := x) (fun y => |(y/a).im|) (by fun_prop)
  set b := (1/a^2)/2
  have bp : 0 < b := by unfold b; positivity
  have s := summable_pow_mul_jacobiTheta₂_term_bound A bp 0
  simp only [pow_zero,one_mul] at s
  refine ⟨∑' n : ℤ, Real.exp (-π * (b * (n:ℝ)^2 - 2*A*↑|n|)), by positivity, ?_⟩
  filter_upwards [hA] with y hy t ht
  have tp : 0 < t := by linarith
  have im : ((t:ℂ)/a^2*I).im = 2*b*t := by
    rw [mul_I_im,← ofReal_pow,← ofReal_div,ofReal_re]
    unfold b
    ring
  have hp : 0 < ((t:ℂ)/a^2*I).im := by rw [im]; positivity
  refine ((hasSum_jacobiTheta₂_term _ hp).sub (hasSum_ite_eq 0 1)).norm_le_of_bounded
    (s.hasSum.mul_left _) fun n => ?_
  by_cases hn : n = 0
  · subst n
    simp [jacobiTheta₂_term]
    positivity
  rw [_root_.ite_eq_right hn,sub_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (norm_jacobiTheta₂_term_le bp hy (τ := b * I) (by simp) n) (Real.exp_pos _).le)
  rw [norm_jacobiTheta₂_term,norm_jacobiTheta₂_term,im,mul_I_im,
    ofReal_re,← Real.exp_add,Real.exp_le_exp]
  have n1 : 1 ≤ (n:ℝ)^2 := by exact_mod_cast show 1 ≤ n^2 from Int.add_one_le_iff.mpr (sq_pos_of_ne_zero hn)
  linear_combination t * hd + π * b * t * n1 + π * b * (n:ℝ)^2 * ht

end Strand


/-! Split the lattice into two cosets of a rectangular lattice. -/
class Weft where
  period : ℂ
  trace : ℤ
  re_eq : 2 * period.re = (trace : ℝ)
  up : 0 < period.im

variable [Weft]

def density := Weft.period.im⁻¹

private def height := 2 * Weft.period.im

private lemma tall : 0 < height := mul_pos (by norm_num) Weft.up

abbrev Index := ℤ × ℤ
def pt (l : Index) : ℂ := l.1 + l.2 * Weft.period

def freq (p : ℂ × ℂ) (l : Index) : ℂ := (p.1 + pt l) * (p.2 + conj (pt l))

def spark (p : V) (l : Index) : ℂ :=
  exp (-π * freq p.2 l * p.1)
def sparkZ (p : V) (l : Index) : ℂ :=
  (-π * (p.2.2 + conj (pt l)) * p.1) * spark p l

def heat (p : V) : ℂ := ∫ l, spark p l ∂.count
def heatZ (p : V) : ℂ := ∫ l, sparkZ p l ∂.count


private def s₁ (i : Fin 2) (v : ℂ × ℂ) : ℂ :=
  (v.1 + v.2)/2 + i.val * Weft.period.re

private def s₂ (i : Fin 2) (v : ℂ × ℂ) : ℂ :=
  -I * (v.1 - v.2)/2 + i.val * Weft.period.im

private def comb : Fin 2 × Index ≃ Index where
  toFun v := (v.2.1 - Weft.trace * v.2.2, v.1.val + 2 * v.2.2)
  invFun v := (⟨(v.2 % 2).toNat, by omega⟩,
    v.1 + Weft.trace * (v.2 / 2), v.2 / 2)
  right_inv v := by ext <;> dsimp <;> omega
  left_inv v := by
    have h : ((v.1.val:ℤ) + 2*v.2.2)/2 = v.2.2 := by omega
    ext <;> simp only [h] <;> omega

private lemma glint_comb (t : ℂ) (v : ℂ × ℂ) (i : Fin 2) (l : Index) :
    spark (t,v) (comb (i,l)) =
      glint 1 (s₁ i v) t l.1 * glint height (s₂ i v) t l.2 := by
  have pt_comb : pt (comb (i,l)) =
      (i.val * (Weft.period.re:ℂ) + l.1) + I * (i.val * (Weft.period.im:ℂ) + height*l.2) := by
    apply Complex.ext
    · simp [pt, comb]
      linear_combination (l.2:ℝ) * Weft.re_eq
    · simp [pt,comb,height]
      ring
  let x := s₁ i v + (1:ℝ)*l.1
  let y := s₂ i v + height*l.2
  have e : freq v (comb (i,l)) = x^2 + y^2 := by
    unfold freq x y s₁ s₂
    rw [pt_comb]
    simp
    grind [I_sq]
  rw [spark,glint,glint,← exp_add,e]
  congr 1
  unfold x y
  ring

private lemma majorant {p : V} (hp : 0 < p.1.re) :
    ∃ g : Index → ℝ, Summable g ∧ ∀ᶠ q in 𝓝 p, ∀ l, ‖spark q l‖ ≤ g l := by
  choose a sa ha using fun i => glint_bound zero_lt_one hp (s₁ i) (by unfold s₁; fun_prop)
  choose b sb hb using fun i => glint_bound tall hp (s₂ i) (by unfold s₂; fun_prop)
  have na i n := (norm_nonneg _).trans ((ha i).self_of_nhds n)
  have nb i n := (norm_nonneg _).trans ((hb i).self_of_nhds n)
  let G (v : Fin 2 × Index) := a v.1 v.2.1 * b v.1 v.2.2
  refine ⟨G ∘ comb.symm, comb.symm.summable_iff.mpr
    ((summable_prod_of_nonneg (fun v => mul_nonneg (na _ _) (nb _ _))).mpr
      ⟨fun i => (sa i).mul_of_nonneg (sb i) (na i) (nb i),
        (hasSum_fintype _).summable⟩), ?_⟩
  filter_upwards [eventually_all.mpr ha,eventually_all.mpr hb] with ⟨t,v⟩ h k l
  obtain ⟨⟨i,l⟩,rfl⟩ := comb.surjective l
  rw [glint_comb,norm_mul,Function.comp_apply,Equiv.symm_apply_apply]
  exact mul_le_mul (h i _) (k i _) (norm_nonneg _) (na i _)

variable {p : V}

attribute [local fun_prop] analyticAt_fst analyticAt_snd

lemma spark_analytic (l : Index) (q : V) : AnalyticAt ℂ (spark · l) q := by
  unfold spark freq
  fun_prop

private lemma clean (hp : 0 < p.1.re) : Clean .count spark p := by
  obtain ⟨g,s,h⟩ := majorant hp
  refine ⟨_,h, fun _ _ => (measurable_of_countable _).aestronglyMeasurable,
    g, integrable_count_iff.mpr s.norm, .of_forall fun l q h => ⟨spark_analytic l q,h l⟩⟩

private def vT : V := (1,0,0)

private def sparkT (q : V) (l : Index) := -π * freq q.2 l * spark q l

private lemma spark_dT (l : Index) (q : V) :
    HasLineDerivAt ℂ (spark · l) (sparkT q l) q vT := by
  rcases q with ⟨t,z,w⟩
  unfold HasLineDerivAt
  simp [vT,sparkT,spark,-neg_mul]
  convert! (((hasDerivAt_id' (0:ℂ)).const_add t).const_mul _).cexp using 1
  simp only [add_zero]
  ring

lemma spark_dZ (l : Index) (q : V) : HasLineDerivAt ℂ (spark · l) (sparkZ q l) q vZ := by
  rcases q with ⟨t,z,w⟩
  unfold HasLineDerivAt
  simp [vZ,sparkZ,spark,freq,-neg_mul]
  convert! ((((((hasDerivAt_id' (0:ℂ)).const_add z).add_const (pt l)).mul_const _).const_mul
    _).mul_const t).cexp using 1
  simp only [add_zero]
  ring

private lemma spark_dW (l : Index) (q : V) : HasLineDerivAt ℂ (sparkZ · l)
    (-π * q.1 * (spark q l + q.1 * sparkT q l)) q vW := by
  rcases q with ⟨t,z,w⟩
  unfold HasLineDerivAt
  simp [vW,sparkZ,sparkT,spark,freq,-neg_mul]
  have d := ((hasDerivAt_id' (0:ℂ)).const_add w).add_const (conj (pt l))
  convert! ((d.const_mul _).mul_const t).mul
    ((((d.const_mul (z+pt l)).const_mul _).mul_const t).cexp) using 1
  simp only [add_zero]
  ring

lemma heat_analytic (hp : 0 < p.1.re) : AnalyticAt ℂ heat p := (clean hp).analyticAt

lemma heat_sum (hp : 0 < p.1.re) : HasSum (spark p) (heat p) := (clean hp).sum

private lemma cleanZ (hp : 0 < p.1.re) : Clean .count sparkZ p :=
  (clean hp).step (.of_forall spark_dZ)

lemma heatZ_sum (hp : 0 < p.1.re) : HasSum (sparkZ p) (heatZ p) := (cleanZ hp).sum

lemma heat_dZ (hp : 0 < p.1.re) : HasLineDerivAt ℂ heat (heatZ p) p vZ :=
  (clean hp).derivative (.of_forall spark_dZ)

-- Derivative with respect to t.
def heatT (q : V) : ℂ := lineDeriv ℂ heat q (1,0,0)
private lemma heatT_eq (hp : 0 < p.1.re) : heatT p = ∫ l, sparkT p l ∂.count :=
  ((clean hp).derivative (.of_forall spark_dT)).lineDeriv

lemma heat_dT {t : ℝ} (ht : 0 < t) (u : ℂ × ℂ) :
    HasDerivAt (fun s : ℝ => heat (s,u)) (heatT (t,u)) t := by
  have h := (show HasLineDerivAt ℂ heat (heatT (t,u)) (t,u) vT by
    rw [heatT_eq (by simpa)]
    exact (clean (by simpa)).derivative (.of_forall spark_dT))
  unfold HasLineDerivAt at h
  rcases u with ⟨z,w⟩
  have d : HasDerivAt (fun s : ℂ => heat (s,z,w)) (heatT (t,z,w)) t := by
    have k := (hasDerivAt_id' (t:ℂ)).sub_const (t:ℂ)
    rw [← sub_self (t:ℂ)] at h
    simpa [Function.comp_def,vT] using h.comp (h := fun s : ℂ => s - t) _ k
  exact d.comp_ofReal

lemma heat_dW (hp : 0 < p.1.re) :
    HasLineDerivAt ℂ heatZ (-π * p.1 * (heat p + p.1 * heatT p)) p vW := by
  rw [heatT_eq hp]
  change HasLineDerivAt ℂ heatZ
    (-π * p.1 * ((∫ l, spark p l ∂.count) + p.1 * ∫ l, sparkT p l ∂.count)) p vW
  rw [← integral_const_mul, ← integral_add, ← integral_const_mul]
  · exact (cleanZ hp).derivative (.of_forall spark_dW)
  · exact (clean hp).integrable
  · exact ((clean hp).step (.of_forall spark_dT)).integrable.const_mul _

private def twin (i : Fin 2) (v : ℂ × ℂ) (t : ℝ) :=
  dual 1 (s₁ i v) t * dual height (s₂ i v) t

private lemma split_heat (v : ℂ × ℂ) {t : ℝ} (ht : 0 < t) :
    heat (t,v) - density * (t:ℂ)⁻¹ =
      (t:ℂ)⁻¹ * (height:ℂ)⁻¹ * ∑ i, (twin i v t⁻¹ - 1) := by
  have s := comb.hasSum_iff.mpr (heat_sum (p := (t,v)) (by simpa))
  have s' : HasSum (fun i => (t:ℂ)⁻¹ * (height:ℂ)⁻¹ * twin i v t⁻¹) (heat (t,v)) := by
    refine s.prod_fiberwise fun i => ?_
    simp_rw [Function.comp_apply,glint_comb]
    have a := poisson zero_lt_one (s₁ i v) ht
    have b := poisson tall (s₂ i v) ht
    convert! a.mul b (a.summable.norm.mul_norm b.summable.norm).of_norm using 1
    rw [div_mul_div_comm,mul_mul_mul_comm (↑(1:ℝ):ℂ),← sq,← ofReal_pow,Real.sq_sqrt ht.le]
    simp [twin,div_eq_mul_inv]
    ring
  rw [s'.unique (hasSum_fintype _),Finset.sum_sub_distrib,← Finset.mul_sum,mul_sub]
  congr 1
  have : (Weft.period.im:ℂ) ≠ 0 := ofReal_ne_zero.mpr Weft.up.ne'
  simp [density,height]
  ring

lemma low_decay (u : ℂ × ℂ) :
    ∃ d : ℝ, 0 < d ∧ ∃ C : ℝ, ∀ᶠ v in 𝓝 u, ∀ t ∈ Ioc (0:ℝ) 1,
      ‖heat (t,v) - density * (t:ℂ)⁻¹‖ ≤ t⁻¹ * (Real.exp (-d * t⁻¹) * C) := by
  let b (a : ℝ) := π * ((1/a^2)/2)
  let d := min (b 1) (b height)
  have dp : 0 < d := by have := tall; unfold d b; positivity
  have dec (i : Fin 2) : ∃ C : ℝ, ∀ᶠ v in 𝓝 u, ∀ t : ℝ, 1 ≤ t →
      ‖twin i v t - 1‖ ≤ Real.exp (-d*t) * C := by
    obtain ⟨A,hA,h⟩ := dual_decay zero_lt_one (d := d) (min_le_left ..) (s₁ i u)
    obtain ⟨B,hB,k⟩ := dual_decay tall (d := d) (min_le_right ..) (s₂ i u)
    refine ⟨(A+1)*B+A, ?_⟩
    have c : Continuous (s₁ i) := by unfold s₁; fun_prop
    have c' : Continuous (s₂ i) := by unfold s₂; fun_prop
    filter_upwards [c.continuousAt.eventually h,c'.continuousAt.eventually k] with v hv kv t ht
    set x := dual 1 (s₁ i v) t
    set y := dual height (s₂ i v) t
    change ‖x * y - 1‖ ≤ _
    have nx : ‖x‖ ≤ A+1 := by
      have : Real.exp (-d*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [← sub_add_cancel x 1]
      exact (norm_add_le ..).trans (add_le_add
        ((hv t ht).trans (mul_le_of_le_one_left hA this)) (by simp))
    rw [show x*y-1 = x*(y-1)+(x-1) by ring,mul_add,mul_left_comm _ (A+1)]
    exact (norm_add_le ..).trans (add_le_add
      ((norm_mul_le ..).trans (mul_le_mul nx (kv t ht) (norm_nonneg _) (by positivity)))
      (hv t ht))
  choose C h using dec
  refine ⟨d, dp, height⁻¹ * ∑ i, C i, ?_⟩
  filter_upwards [eventually_all.mpr h] with v hv t ht
  rw [split_heat _ ht.1,norm_mul,norm_mul,norm_inv,norm_inv,
    Complex.norm_of_nonneg ht.1.le, Complex.norm_of_nonneg tall.le,
    mul_left_comm _ height⁻¹ (∑ i, C i), ← mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => hv i _ ((one_le_inv₀ ht.1).mpr ht.2))))
    (by have := ht.1; have := tall; positivity)

/-- For analysis near 0 we can excise the zero index in the high-time range. -/
def high (omit0 : Bool) (p : V) : ℂ :=
  heat p - (if omit0 then spark p 0 else 0)

/-- Admissible if all frequencies present have positive real part. -/
def Good (omit0 : Bool) (u : ℂ × ℂ) : Prop :=
  ∀ l : Index, ¬(omit0 ∧ l = 0) → 0 < (freq u l).re

private lemma lower {omit0 : Bool} {u : ℂ × ℂ} (good : Good omit0 u) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ v in 𝓝 u, ∀ l : Index,
      ¬(omit0 ∧ l = 0) → ε ≤ (freq v l).re := by
  obtain ⟨g,s,h⟩ := majorant (p := (1,u)) (by simp)
  have fin : {l | ¬g l < Real.exp (-π)}.Finite :=
    s.tendsto_cofinite_zero (gt_mem_nhds (Real.exp_pos _))
  have hfin : ∀ᶠ q : ℝ × (ℂ × ℂ) in 𝓝 (0,u), ∀ l ∈ {l | ¬g l < Real.exp (-π)},
      ¬(omit0 ∧ l = 0) → q.1 < (freq q.2 l).re := by
    rw [eventually_all_finite fin]
    intro l _
    by_cases e : ¬(omit0 ∧ l = 0)
    · have c : Continuous (fun q : ℝ × (ℂ × ℂ) => (freq q.2 l).re) := by unfold freq; fun_prop
      exact (continuous_fst.continuousAt.eventually_lt c.continuousAt (good l e)).mono
        fun _ h _ => h
    · exact .of_forall fun _ he => (e he).elim
  obtain ⟨A,a,B,b,hab⟩ := mem_nhds_prod_iff.mp hfin
  obtain ⟨ε,hε,he,h1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ∈ A ∧ ε ≤ 1 :=
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε ∈ A ∧ ε ≤ 1 from
      (eventually_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (inter_mem a
        (ge_mem_nhds zero_lt_one)))).exists
  refine ⟨ε,hε,h1,?_⟩
  have c : Tendsto (fun v => (1,v)) (𝓝 u) (𝓝 ((1:ℂ),u)) := by
    exact tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [b, c.eventually h] with v hv hg l hl
  by_cases hlt : g l < Real.exp (-π)
  · have r := (hg l).trans hlt.le
    simp [spark,norm_exp] at r
    exact h1.trans (by nlinarith [Real.pi_pos])
  · exact (hab (a := (ε,v)) ⟨he,hv⟩ l hlt hl).le

lemma Good.eventually {omit0 : Bool} {u : ℂ × ℂ} (good : Good omit0 u) :
    ∀ᶠ v in 𝓝 u, Good omit0 v := by
  obtain ⟨_,p,-,h⟩ := lower good
  exact h.mono fun _ e _ hl => p.trans_le (e _ hl)

private lemma norm_spark (t : ℝ) (v : ℂ × ℂ) (l : Index) :
    ‖spark (t,v) l‖ = Real.exp (-π * (freq v l).re * t) := by
  simp [spark,norm_exp,mul_re]

lemma high_decay {omit0 : Bool} {u : ℂ × ℂ} (good : Good omit0 u) :
    ∃ d : ℝ, 0 < d ∧ ∃ C : ℝ, ∀ᶠ v in 𝓝 u, ∀ t : ℝ, 1 < t →
      ‖high omit0 (t,v)‖ ≤ Real.exp (-d * t) * C := by
  obtain ⟨ε,p,-,h⟩ := lower good
  obtain ⟨g,s,q⟩ := majorant (p := (↑(1:ℝ),u)) (by simp)
  have c := tendsto_const_nhds (x := ((1:ℝ):ℂ)) |>.prodMk_nhds
    (tendsto_id (x := 𝓝 u))
  set d := π * ε
  refine ⟨d,mul_pos Real.pi_pos p,Real.exp d * ∑' l, g l,?_⟩
  filter_upwards [h,c.eventually q] with v lower base t ht
  rw [high,← mul_assoc,← Real.exp_add]
  have H := heat_sum (p := (t,v)) (by simpa using (show 0 < t by linarith))
  refine (H.sub (hasSum_ite_eq 0 _)).norm_le_of_bounded (s.hasSum.mul_left _) fun l => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (base l) (Real.exp_pos _).le)
  by_cases e : omit0 ∧ l = 0
  · simp [e.1,e.2]; positivity
  · have sm : (if l = 0 then (if omit0 then spark (t,v) 0 else 0) else 0) = 0 := by
      split_ifs <;> aesop
    rw [sm,sub_zero,norm_spark,norm_spark,← Real.exp_add,Real.exp_le_exp]
    have k : 0 ≤ π * ((freq v l).re - ε) * (t - 1) :=
      mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (lower l e)))
        (sub_nonneg.mpr ht.le)
    unfold d
    rw [id_eq]
    linear_combination k

lemma freq_diag (z : ℂ) (l : Index) :
    freq (z,conj z) l = ↑(‖z + pt l‖ ^ 2) := by
  simp only [freq,← map_add,mul_conj,normSq_eq_norm_sq]

lemma good_diag {z : ℂ} : Good false (z,conj z) ↔ ∀ l, z + pt l ≠ 0 := by
  simp only [Good,freq_diag,ofReal_re]
  simp [sq_pos_iff]

lemma pt_injective : Function.Injective pt := by
  intro l k e
  have r := congrArg re e
  have i := congrArg im e
  simp [pt] at r i
  have h : l.2 = k.2 := i.resolve_right Weft.up.ne'
  rw [h] at r
  exact Prod.ext (by exact_mod_cast add_right_cancel r) h

lemma good_zero : Good true (0,conj 0) := by
  intro l hl
  have h : pt l ≠ 0 := fun e => hl ⟨rfl,pt_injective (by simpa [pt] using e)⟩
  rw [freq_diag,zero_add,ofReal_re]
  positivity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
