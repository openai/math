module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact.Sound
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Encoding small algebraic polynomials

Bounded-degree polynomial families tending to zero pointwise have
coefficients tending to zero. We use this twice: first encoding
scalars, then encoding the branch equations and denominators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact

open Filter Topology

namespace Encoding

open MvPolynomial

variable {α : Type*} (K : Type) [Field K] [Algebra K ℝ]
def point (t y : ℝ) : Bool → ℝ | true => t | false => y
def cast (i : α) : (α → K) →+* ℝ := (algebraMap K ℝ).comp (Pi.evalRingHom _ i)

/-- Family represented by polynomials in two variables with coefficients
in K and degree bound independent of index. -/
def Rep (f : α → ℝ → ℝ → ℝ) : Prop :=
  ∃ p : MvPolynomial Bool (α → K), ∀ i t y,
    eval₂Hom (cast K i) (point t y) p = f i t y

variable {K} {f g : α → ℝ → ℝ → ℝ}

lemma Rep.t : Rep K (fun _ : α => fun t _ => t) :=
  ⟨X true, by simp [point]⟩

lemma Rep.y : Rep K (fun _ : α => fun _ y => y) :=
  ⟨X false, by simp [point]⟩

lemma Rep.const (c : α → K) : Rep K (fun i _ _ => algebraMap K ℝ (c i)) :=
  ⟨C c, by simp [cast]⟩

lemma Rep.add (h : Rep K f) (k : Rep K g) : Rep K (fun i t y => f i t y + g i t y) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨p + q, fun i t y => by rw [map_add, h, k]⟩

lemma Rep.mul (h : Rep K f) (k : Rep K g) : Rep K (fun i t y => f i t y * g i t y) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨p * q, fun i t y => by rw [map_mul, h, k]⟩

lemma Rep.sub (h : Rep K f) (k : Rep K g) : Rep K (fun i t y => f i t y - g i t y) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨p - q, fun i t y => by rw [map_sub, h, k]⟩

lemma Rep.poly {R : Type*} [CommSemiring R] (p : Polynomial R)
    (c : α → ℝ → ℝ → (R →+* ℝ))
    (hc : ∀ r, Rep K (fun i t y => c i t y r))
    (hf : Rep K f) :
    Rep K (fun i t y => p.eval₂ (c i t y) (f i t y)) := by
  induction p using Polynomial.induction_on with
  | C r => simpa using hc r
  | add _ _ ih jh => simp_rw [Polynomial.eval₂_add]; exact ih.add jh
  | monomial n r ih =>
    simp_rw [pow_succ, ← mul_assoc, Polynomial.eval₂_mul, Polynomial.eval₂_X]
    simpa only [Polynomial.eval₂_mul] using ih.mul hf

abbrev Index := Bool →₀ ℕ

def mono (d : Index) (t y : ℝ) : ℝ := t ^ d true * y ^ d false

lemma mono_eq (d : Index) (x : Bool → ℝ) :
    d.prod (fun j n => x j ^ n) = mono d (x true) (x false) := by
  rw [Finsupp.prod_fintype]
  · simp [mono, mul_comm]
  · simp

def matrix (s : Finset Index) : (s → ℝ) →ₗ[ℝ] (ℝ → ℝ → ℝ) where
  toFun c t y := ∑ d : s, c d * mono d t y
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_assoc, Finset.mul_sum]

lemma emb (s : Finset Index) : IsEmbedding (matrix s) := by
  apply (LinearMap.isClosedEmbedding_of_injective _).isEmbedding
  rw [LinearMap.ker_eq_bot']
  intro c h
  have e : ∑ d : s, monomial d.val (c d) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, mono_eq, map_zero]
    exact congrFun (congrFun h (x true)) (x false)
  ext d
  simpa [coeff_sum, coeff_monomial] using congrArg (AddMonoidAlgebra.coeff · d.val) e

def w (d : Index) : ℝ := 32 ^ d true * (d false + 1 : ℝ)

lemma Rep.expand (hf : Rep K f) :
    ∃ s : Finset Index, ∃ c : α → s → K,
      ∀ i, f i = matrix s (fun d => algebraMap K ℝ (c i d)) := by
  obtain ⟨p,h⟩ := hf
  refine ⟨p.support,fun i d => AddMonoidAlgebra.coeff p d.val i, fun i => ?_⟩
  ext t y
  rw [← h]
  change eval₂ _ _ _ = ∑ d : p.support, algebraMap K ℝ (AddMonoidAlgebra.coeff p d.val i) * mono d t y
  rw [eval₂_eq, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact congrArg (cast K i (AddMonoidAlgebra.coeff p d.val) * ·) (mono_eq d.val (point t y))

lemma tiny {s : Finset Index} (c : α → s → ℝ) (hc : ∀ i, f i = matrix s (c i))
    {l : Filter α} (hf : ∀ t y, Tendsto (fun i => f i t y) l (𝓝 0)) :
    ∀ᶠ i in l, ∑ d : s, w d * |c i d| ≤ 1/4 := by
  have h : Tendsto c l (𝓝 0) := by
    rw [(emb s).tendsto_nhds_iff, map_zero]
    have e : f = matrix s ∘ c := funext hc
    rw [← e]
    exact tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mpr (hf t)
  have g : Continuous (fun c : s → ℝ => ∑ d : s, w d * |c d|) := by fun_prop
  exact (g.continuousAt.tendsto.comp h).eventually_le_const (by simp)

end Encoding

open Encoding

namespace Scalar

lemma patch {s : Finset Index} (c : s → ℚ)
    (hw : ∑ d : s, w d * |(c d:ℝ)| ≤ 1/4)
    (a b : ℚ) : ∃ z : Scalar, z.1 = a ∧ z.2.1 = b ∧
      z.step = matrix s (fun d => (c d:ℝ)) 1 := by
  let z : Scalar := (a,b,(Finset.univ : Finset s).toList.map fun d => (d.val false,c d))
  have e : (z.weight:ℝ) = ∑ d : s, (d.val false + 1 : ℝ) * |(c d:ℝ)| := by
    simp [weight, z, Function.comp_def]
  have h : (z.weight:ℝ) ≤ 1/4 := by
    rw [e]
    refine le_trans (Finset.sum_le_sum fun d _ => ?_) hw
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold w
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hz : z.scale = 1 :=
    max_eq_left (by change 2 * z.weight ≤ 1; exact_mod_cast (by linarith : 2 * (z.weight:ℝ) ≤ 1))
  refine ⟨z,rfl,rfl,?_⟩
  ext y
  rw [step, hz]
  simp [z, Function.comp_def, matrix, mono]

end Scalar

namespace Encoding

abbrev L := 𝓝[>] (0 : ℚ)

lemma lim_curry {α β : Type*} {l : Filter α} {k : Filter β} {x : ℝ} {g : α → ℝ}
    {f : α × β → ℝ} (hg : Tendsto g l (𝓝 x))
    (hf : ∀ a, Tendsto (fun b => f (a,b)) k (𝓝 (g a))) :
    Tendsto f (l.curry k) (𝓝 x) := by
  intro s hs
  exact eventually_curry_iff.mpr <| (hg.eventually (eventually_eventually_nhds.mpr hs)).mono
    (fun a ha => (hf a).eventually ha)

lemma shrink : Tendsto (fun b : ℚ => (b:ℝ)) L (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (Rat.continuous_coe_real.continuousWithinAt (x := 0)
      (s := Set.Ioi 0)).tendsto
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact show 0 < (b:ℝ) from Rat.cast_pos.mpr hb

lemma slope {f : ℝ → ℝ} {x d} (h : HasDerivAt f d x) (h0 : f x = 0) (hd : d ≠ 0) (y : ℝ) :
    Tendsto (fun b : ℚ => y - ((d⁻¹ : ℝ) * (b:ℝ)⁻¹) * f (x+b*y)) L (𝓝 0) := by
  have h1 : HasDerivAt (fun t : ℝ => x + t*y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
  have h2 := (h.comp_of_eq 0 h1 (by simp)).tendsto_slope_zero_right.comp shrink
  simpa [Function.comp_def, smul_eq_mul, h0, mul_assoc, hd] using
    (tendsto_const_nhds (x := y)).sub (h2.const_mul d⁻¹)

end Encoding

namespace Scalar

open Polynomial

lemma approx (x : ℝ) : ∃ a : ℕ → ℚ, Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨_,h,h'⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  choose a ha using h
  exact ⟨a, by simpa [ha]⟩

lemma encode (x : ℝ) (hx : IsAlgebraic ℚ x) :
    ∃ z : Scalar, z.value = x ∧ (z.bound:ℝ) ≤ 2 * |x| := by
  by_cases hx0 : x = 0
  · subst x; exact ⟨(0,0,[]), by simp [value, bound]⟩
  let p := minpoly ℚ x
  let f := fun y : ℝ => aeval y p
  have zero : f x = 0 := minpoly.aeval _ _
  let d := aeval x (derivative p)
  have hd : d ≠ 0 :=
    (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero zero
  obtain ⟨a,ha⟩ := approx x
  obtain ⟨u,hu⟩ := approx d⁻¹
  let G (i : ℚ × ℕ) (_ y : ℝ) :=
    y - ((u i.2 : ℝ) * (i.1 : ℝ)⁻¹) * f (a i.2 + i.1*y)
  have hg : Rep ℚ G := by
    apply Rep.sub Rep.y
    apply Rep.mul
    · simpa using Rep.const (fun i : ℚ × ℕ => u i.2 * i.1⁻¹)
    · exact Rep.poly p (fun _ _ _ => algebraMap ℚ ℝ) (fun _ => Rep.const _)
        ((Rep.const (fun i : ℚ × ℕ => a i.2)).add ((Rep.const Prod.fst).mul Rep.y))
  have hl t y : Tendsto (fun i => G i t y) (L.curry atTop) (𝓝 0) :=
    lim_curry (slope (f := f) (p.hasDerivAt_aeval x) zero hd y) fun b =>
      tendsto_const_nhds.sub ((hu.mul_const _).mul
        ((p.hasDerivAt_aeval _).continuousAt.tendsto.comp (ha.add_const _)))
  obtain ⟨s,c,hc⟩ := hg.expand
  have he := eventually_curry_iff.mp (tiny _ hc hl)
  have hx' : 0 < |x| / 2 := by positivity
  obtain ⟨b,heb,hb,hb'⟩ := (he.and ((shrink.eventually self_mem_nhdsWithin).and
    ((shrink.mono_right nhdsWithin_le_nhds).eventually_lt_const hx'))).exists
  change 0 < (b:ℝ) at hb
  change (b:ℝ) < |x| / 2 at hb'
  obtain ⟨n,hen,hn⟩ := (heb.and
    (((tendsto_const_nhds (x := x)).sub ha).abs.eventually_le_const (u := (b:ℝ)) (by simpa using hb)))
    |>.exists
  obtain ⟨z,hza,hzb,hz⟩ := patch (c (b,n)) hen (a n) b
  let y := (x - (a n:ℝ)) / b
  have e : a n + b*y = x := by unfold y; field_simp; ring
  have hxy : z.x = y := by
    refine z.unique.unique z.fixed ⟨?_, ?_⟩
    · simpa [y, abs_div, abs_of_pos hb, div_le_one hb] using hn
    · have eq : z.step y = G (b,n) 1 y := by rw [hz,hc]; rfl
      simpa [G, e, zero] using eq
  refine ⟨z,?_,?_⟩
  · change z.1 + z.2.1 * z.x = x
    rw [hxy,hza,hzb,e]
  · rw [bound,hza,hzb]
    push_cast
    rw [abs_of_pos hb]
    have h : |(a n:ℝ)| ≤ |x| + b := by simpa using
        (abs_sub (x) (x - (a n:ℝ))).trans (add_le_add le_rfl hn)
    linarith

end Scalar

namespace Encoding

abbrev A := algebraicClosure ℚ ℝ

lemma pack {s : Finset Index} (c : s → A) :
    ∃ P : Poly,
      (∀ t y : ℝ, P.eval t y = matrix s (fun d => c d) t y) ∧
      (P.weight:ℝ) ≤ 2 * ∑ d : s, w d * |(c d : ℝ)| := by
  choose z hz hb using fun d => Scalar.encode (c d) (mem_algebraicClosure_iff.mp (c d).property)
  let P : Poly := (Finset.univ : Finset s).toList.map fun d => (d.val true,d.val false,z d)
  refine ⟨P,fun t y => ?_,?_⟩
  · simp [P, Poly.eval, hz, matrix, mono, Function.comp_def, mul_comm]
  · have h : (P.weight:ℝ) = ∑ d : s, w d * (z d).bound := by
      simp [P, Poly.weight, w, Function.comp_def]
    rw [h, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (hb d) (by unfold w; positivity)

variable {α : Type*} {f : α → ℝ → ℝ → ℝ}

lemma Rep.eval (hf : Rep A f) (i : α) :
    ∃ P : Poly, ∀ t y : ℝ, P.eval t y = f i t y := by
  obtain ⟨s,c,hc⟩ := hf.expand
  rw [hc]
  obtain ⟨P,h,_⟩ := pack (c i)
  exact ⟨P,h⟩

lemma Rep.small (hf : Rep A f) {l : Filter α}
    (h : ∀ t y, Tendsto (fun i => f i t y) l (𝓝 0)) :
    ∀ᶠ i in l, ∃ P : Poly, ∀ t y : ℝ, P.small t y = f i t y := by
  obtain ⟨s,c,hc⟩ := hf.expand
  filter_upwards [tiny _ hc h] with i hi
  obtain ⟨P,hp,hb⟩ := pack (c i)
  have h' : 2 * (P.weight:ℝ) ≤ 1 := by
    linarith [hb.trans (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))]
  refine ⟨P,fun t y => ?_⟩
  rw [Poly.small, max_eq_left (by exact_mod_cast h'), Rat.cast_one, div_one, hc]
  exact hp t y

end Encoding

/-
Apply to an étale local section along a line segment in base coordinates.
-/

namespace Encoding

lemma Rep.scalar {α : Type*} (g : α → ℝ) (hg : ∀ i, g i ∈ A) :
    Rep A (fun i _ _ => g i) :=
  Rep.const (fun i => (⟨g i,hg i⟩ : A))

lemma Rep.sum {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ → ℝ → ℝ)
    (hf : ∀ j, Rep A (f j)) : Rep A (fun i t y => ∑ j ∈ s, f j i t y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Rep.scalar _ (fun _ => zero_mem _)
  | insert j _ hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j).add ih

variable {ι : Type*}

abbrev Pol (ι : Type*) := Polynomial (MvPolynomial ι ℚ)

def ev (p : Pol ι) (x : ι → ℝ) (u : ℝ) : ℝ :=
  p.eval₂ (MvPolynomial.aeval x).toRingHom u

lemma build (P : ((ι → ℝ) → ℝ → ℝ) → Prop)
    (c : ∀ q : ℚ, P (fun _ _ => q)) (x : ∀ i, P (fun x _ => x i)) (u : P (fun _ u => u))
    (add : ∀ f g, P f → P g → P (fun x u => f x u + g x u))
    (mul : ∀ f g, P f → P g → P (fun x u => f x u * g x u)) (p : Pol ι) :
    P (fun x u => ev p x u) := by
  unfold ev
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    induction a using MvPolynomial.induction_on with
    | C q => simpa using c q
    | add _ _ ih jh => simp_rw [map_add]; exact add _ _ ih jh
    | mul_X _ i ih => simp_rw [map_mul, MvPolynomial.aeval_X]; exact mul _ _ ih (x i)
  | add _ _ ih jh => simp_rw [Polynomial.eval₂_add]; exact add _ _ ih jh
  | monomial n a ih =>
    simp_rw [pow_succ, ← mul_assoc, Polynomial.eval₂_mul, Polynomial.eval₂_X]
    simpa only [Polynomial.eval₂_mul] using mul _ _ ih u

lemma alg_ev (p : Pol ι) {x : ι → ℝ} (hx : ∀ i, x i ∈ A) {u} (hu : u ∈ A) :
    ev p x u ∈ A :=
  build (fun f => f x u ∈ A) (fun _ => A.algebraMap_mem _) hx hu
    (fun _ _ => add_mem) (fun _ _ => mul_mem) p

lemma tendsto_ev (p : Pol ι) {α : Type*} {l : Filter α} {x : α → ι → ℝ} {x₀}
    (hx : Tendsto x l (𝓝 x₀)) {u : α → ℝ} {u₀} (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i => ev p (x i) (u i)) l (𝓝 (ev p x₀ u₀)) :=
  build (fun f => Tendsto (fun i => f (x i) (u i)) l (𝓝 (f x₀ u₀))) (fun _ => tendsto_const_nhds)
    (tendsto_pi_nhds.mp hx) hu (fun _ _ => Tendsto.add) (fun _ _ => Tendsto.mul) p

lemma rep_ev (p : Pol ι) {α : Type*} {x : α → ℝ → ℝ → ι → ℝ} {u : α → ℝ → ℝ → ℝ}
    (hx : ∀ j, Rep A (fun i t y => x i t y j)) (hu : Rep A u) :
    Rep A (fun i t y => ev p (x i t y) (u i t y)) :=
  build (fun f => Rep A (fun i t y => f (x i t y) (u i t y)))
    (fun _ => Rep.scalar _ fun _ => A.algebraMap_mem _) hx hu
    (fun _ _ => Rep.add) (fun _ _ => Rep.mul) p

lemma segment {P : (ι → ℝ) → Prop} [Fintype ι] {x : ℕ → ι → ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hP : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, P (t • x n) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hP
  filter_upwards [hx.norm.eventually_lt_const (by simpa using hr)] with n hn t ht
  apply h
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hn

lemma realize [Fintype ι]
    (a : ι → ℝ) (ha : ∀ j, a j ∈ A)
    (U V : Pol ι) (H : ι → Pol ι)
    (s : (ι → ℝ) → ℝ) (hs : ContinuousAt s 0) (hs0 : s 0 ∈ A)
    (hU : ∀ᶠ z in 𝓝 0, ev U (a+z) (s z) = 0)
    (hd : ev (Polynomial.derivative U) a (s 0) ≠ 0)
    (hv : ev V a (s 0) ≠ 0)
    (x c : ℕ → ι → ℝ) (hx : Tendsto x atTop (𝓝 0)) (halg : ∀ n j, x n j ∈ A)
    (hc : ∀ n j, c n j ∈ A) :
    ∀ᶠ n in atTop, ∃ b : Branch, ∀ t ∈ Set.Icc (0:ℝ) 1,
      let z := t • x n
      (b.fn t).re = ∑ j, c n j * (ev (H j) (a+z) (s z) / ev V (a+z) (s z)) := by
  let d := ev (Polynomial.derivative U) a (s 0)
  let v := ev V a (s 0)
  let X (n : ℕ) (t : ℝ) := a + t • x n
  let Y (b : ℚ) (y : ℝ) := s 0 + b*y
  let E (p : Pol ι) (i : ℚ × ℕ) t y := ev p (X i.2 t) (Y i.1 y)
  have he p : Rep A (E p) :=
    rep_ev p
      (fun j => (Rep.scalar _ (fun _ => ha j)).add
        (Rep.t.mul (Rep.scalar _ fun i => halg i.2 j)))
      ((Rep.scalar _ fun _ => hs0).add
        ((Rep.scalar _ fun _ => A.algebraMap_mem _).mul Rep.y))
  have hv' : v⁻¹ ∈ A := inv_mem (alg_ev _ ha hs0)
  have hd' : d⁻¹ ∈ A := inv_mem (alg_ev _ ha hs0)
  let S (i : ℚ × ℕ) t y := y - d⁻¹ * (i.1:ℝ)⁻¹ * E U i t y
  let D i t y := v⁻¹ * E V i t y - 1
  let N i t y := v⁻¹ * ∑ j, c i.2 j * E (H j) i t y
  have hS : Rep A S :=
    Rep.y.sub ((Rep.scalar _ fun _ => mul_mem hd' (inv_mem (A.algebraMap_mem _))).mul (he U))
  have hD : Rep A D :=
    ((Rep.scalar _ fun _ => hv').mul (he V)).sub (Rep.scalar _ fun _ => one_mem _)
  have hN : Rep A N :=
    (Rep.scalar _ fun _ => hv').mul <|
      Rep.sum _ _ fun j => (Rep.scalar _ fun i => hc i.2 j).mul (he _)
  have hX (t) : Tendsto (fun n => X n t) atTop (𝓝 a) := by
    simpa using (hx.const_smul t).const_add a
  have lS t y : Tendsto (fun i => S i t y) (L.curry atTop) (𝓝 0) := by
    have der : HasDerivAt (ev U a) d (s 0) := by
      simpa only [Polynomial.derivative_map, Polynomial.eval_map, ev, d] using!
        (U.map (MvPolynomial.aeval a).toRingHom).hasDerivAt (s 0)
    exact lim_curry (slope der (by simpa using hU.self_of_nhds) hd y) fun _ =>
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_ev _ (hX t) tendsto_const_nhds))
  have lD t y : Tendsto (fun i => D i t y) (L.curry atTop) (𝓝 0) := by
    have lY : Tendsto (fun b => Y b y) L (𝓝 (s 0)) := by
      simpa using ((shrink.mono_right nhdsWithin_le_nhds).mul_const y).const_add (s 0)
    rw [← sub_eq_zero.mpr (inv_mul_cancel₀ hv)]
    exact lim_curry (((tendsto_ev V (tendsto_const_nhds (x := a)) lY).const_mul v⁻¹).sub_const 1)
      fun _ => ((tendsto_ev _ (hX t) tendsto_const_nhds).const_mul _).sub_const 1
  obtain ⟨b,hb,h⟩ := ((shrink.eventually self_mem_nhdsWithin).and
    (eventually_curry_iff.mp ((hS.small lS).and (hD.small lD)))).exists
  change 0 < (b:ℝ) at hb
  have hnear : ∀ᶠ z in 𝓝 0, |s z - s 0| ≤ b :=
    (hs.tendsto.sub_const _).abs.eventually_le_const (by simpa using hb)
  filter_upwards [h, segment hx (hU.and hnear)] with n hn hseg
  obtain ⟨⟨P,hP⟩,⟨Q,hQ⟩⟩ := hn
  obtain ⟨R,hR⟩ := hN.eval (b,n)
  let B : Branch := (P,Q,R)
  refine ⟨B,fun t ht => ?_⟩
  let z := t • x n
  let y := (s z - s 0) / b
  have hy : Y b y = s z := by unfold Y y; field_simp; ring
  have e : B.y t = y := by
    apply B.y_unique
    · rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2.trans (by norm_num)
    constructor
    · rw [Complex.norm_real, Real.norm_eq_abs]
      simpa [y, z, abs_div, abs_of_pos hb, div_le_one hb] using (hseg t ht).2
    · change P.small t y = _
      rw [hP]
      simp [S, E, hy, X, z, (hseg t ht).1]
  dsimp only
  change (R.eval _ (B.y t) / (1 + Q.small _ (B.y t))).re = _
  rw [e, hR, hQ, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_div, Complex.ofReal_re]
  simp only [N, D, E, hy, add_sub_cancel]
  rw [mul_div_mul_left _ _ (inv_ne_zero (show v ≠ 0 from hv)), Finset.sum_div]
  simp only [X, z, mul_div_assoc]

end Encoding

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact
