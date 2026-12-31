module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Profile
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Product, symbol and scaling of words

The localized Weyl algebra used in Cf3.1, Hc4. Matrix composition convention
(`W * U` acts by `U` then `W`). Integer structure constants are obtained by
commuting right-hand powers across the left-hand derivatives, using
`Mono.act_X1` inductively. For uniqueness (hence easy proofs of algebra
laws) we recover the symbol by acting on derivatives of test profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Topology
open scoped SchwartzMap FastInstances Fast
variable {k l m n : Type} {N M : ℕ} {ι : Type*}

/-! ## Normal symbols -/

def Mono.dEval (r : Mono) (ξ : V 3) : ℝ := ∏ i, ξ i ^ r.d i

def Mono.symbol (r : Mono) (x ξ : V 3) : ℝ := Multi.eval r.p x * r.dEval ξ

theorem Mono.dEval_shift {r : Mono} {ξ : V 3} (h : r.need ≤ N) (hz : ξ 0 ≠ 0) :
    (r.shift N).eval ξ = ξ 0 ^ N * r.dEval ξ := by
  unfold Multi.eval dEval
  have he : ξ 0 ^ N = ∏ i : Fin 3, if i = 0 then ξ i ^ N else (1 : ℝ) := by simp
  rw [he, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast, Mono.shift_cast h]
  split
  · subst i; rw [zpow_add₀ hz, zpow_natCast, mul_comm]
  · simp

namespace WOp

def symbolₗ (x ξ : V 3) : WOp m n →ₗ[ℝ] Matrix m n ℝ :=
  lsum fun r => r.symbol x ξ • LinearMap.id

def symbol (W : WOp m n) (x ξ : V 3) : Matrix m n ℝ := symbolₗ x ξ W

variable (W U : WOp m n) (x ξ : V 3)

@[simp] theorem symbolₗ_apply : symbolₗ x ξ W = W.symbol x ξ := rfl

@[simp] theorem symbol_single (r) (A : Matrix m n ℝ) :
    (single r A).symbol x ξ = r.symbol x ξ • A := by
  simp [symbol, symbolₗ]

@[simp] theorem symbol_zero : (0 : WOp m n).symbol x ξ = 0 := map_zero (symbolₗ x ξ)

@[simp] theorem symbol_add : (W + U).symbol x ξ = W.symbol x ξ + U.symbol x ξ :=
  map_add (symbolₗ x ξ) ..

@[simp] theorem symbol_sub : (W - U).symbol x ξ = W.symbol x ξ - U.symbol x ξ :=
  map_sub (symbolₗ x ξ) ..

@[simp] theorem symbol_neg : (-W).symbol x ξ = -W.symbol x ξ := map_neg (symbolₗ x ξ) _

@[simp] theorem symbol_smul (c : ℝ) : (c • W).symbol x ξ = c • W.symbol x ξ :=
  map_smul (symbolₗ x ξ) ..

@[simp] theorem symbol_sum (t : Finset ι) (f : ι → WOp m n) :
    (∑ i ∈ t, f i).symbol x ξ = ∑ i ∈ t, (f i).symbol x ξ :=
  map_sum (symbolₗ x ξ) f t

theorem symbol_eq :
    W.symbol x ξ = ∑ r ∈ W.support, r.symbol x ξ • W.coeff r := by
  conv_lhs => rw [← W.sum_support]
  simp

theorem symbol_eq_box (h : W.depth ≤ N) :
    W.symbol x ξ = ∑ r ∈ Mono.box N, r.symbol x ξ • W.coeff r := by
  conv_lhs => rw [← sum_box h]
  simp

/-! ### Independence -/

private abbrev Vars := Fin 3 ⊕ Fin 3

private def exps (N : ℕ) (r : Mono) : Vars →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim r.p (r.shift N))

private theorem inj_exps {r s : Mono} (hr : r.need ≤ N) (hs : s.need ≤ N)
    (he : exps N r = exps N s) : r = s := by
  have h := Finsupp.equivFunOnFinite.symm.injective he
  refine Mono.ext (funext fun i => congrFun h (.inl i)) (funext fun i => ?_)
  have hz : r.shift N i = s.shift N i := congrFun h (.inr i)
  have := Int.ofNat_inj.mpr hz
  rwa [Mono.shift_cast hr, Mono.shift_cast hs, add_left_inj] at this

private def pol (N : ℕ) (i : m) (j : n) : MvPolynomial Vars ℝ :=
  ∑ r ∈ Mono.box N, MvPolynomial.monomial (exps N r) (W.coeff r i j)

private theorem eval_pol (u : Vars → ℝ) (h : W.depth ≤ N)
    (hz : u (.inr 0) ≠ 0) (i j) :
    MvPolynomial.eval u (pol W N i j) =
      u (.inr 0) ^ N * W.symbol (u ∘ Sum.inl) (u ∘ Sum.inr) i j := by
  rw [pol, map_sum, symbol_eq_box W _ _ h, Matrix.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  simp only [exps, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  change W.coeff r i j * (Multi.eval r.p (u ∘ Sum.inl) * (r.shift N).eval (u ∘ Sum.inr)) = _
  rw [Mono.dEval_shift (r.need_depth.trans (Mono.mem_box.mp hr)) hz,
    Matrix.smul_apply, smul_eq_mul, Mono.symbol]
  simp only [Function.comp_apply]; ring

private theorem coeff_pol {r : Mono} (hr : r.depth ≤ N) (i j) :
    (pol W N i j).coeff (exps N r) = W.coeff r i j := by
  rw [pol, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem r (Mono.mem_box.mpr hr)]
  · simp
  · intro s hs hne
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    exact mt (inj_exps (s.need_depth.trans (Mono.mem_box.mp hs)) (r.need_depth.trans hr)) hne

variable {W U x ξ}

theorem ext_symbol (hz : ξ 0 ≠ 0)
    (he : ∀ᶠ p : V 3 × V 3 in 𝓝 (x, ξ), W.symbol p.1 p.2 = U.symbol p.1 p.2) :
    W = U := by
  let N := max W.depth U.depth
  have hw : W.depth ≤ N := le_max_left ..
  have hu : U.depth ≤ N := le_max_right ..
  have pol_eq (i j) : pol W N i j = pol U N i j := by
    let u : Vars → ℝ := Sum.elim x ξ
    have ht : Tendsto (fun v => (v ∘ Sum.inl, v ∘ Sum.inr)) (𝓝 u) (𝓝 (x, ξ)) :=
      ((continuous_pi fun i => continuous_apply _).prodMk
        (continuous_pi fun i => continuous_apply _)).continuousAt
    have hz' : ∀ᶠ v in 𝓝 u, v (.inr 0) ≠ 0 :=
      (continuous_apply _).continuousAt.eventually_ne hz
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (hz'.and (ht.eventually he))
    apply MvPolynomial.funext_set (fun i => Metric.ball (u i) ε)
      (fun i => infinite_of_mem_nhds (u i) (Metric.ball_mem_nhds _ hε))
    intro v hv
    rw [← ball_pi u hε] at hv
    obtain ⟨hvz, hve⟩ := h hv
    dsimp only at hve
    rw [eval_pol W v hw hvz, eval_pol U v hu hvz, hve]
  ext r : 1
  by_cases hr : r.depth ≤ N
  · ext i j
    rw [← coeff_pol W hr, ← coeff_pol U hr, pol_eq]
  · rw [(depth_le.mp hw).eq_zero hr, (depth_le.mp hu).eq_zero hr]

end WOp

/-! ### Testing the action -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential test jets for the symbol. -/
theorem exists_symbol_test (x ξ : V 3) (v : E) :
    ∃ p : 𝓢(V 3, E), HasCompactSupport (⇑p) ∧ ∀ u : Multi,
      Dp u p x = u.eval ξ • v := by
  let b : ContDiffBump x := ⟨1, 2, by norm_num, by norm_num⟩
  let L : V 3 →L[ℝ] ℝ := ∑ i, ξ i • ContinuousLinearMap.proj i
  let F (w : E) (y : V 3) := Real.exp (L (y - x)) • w
  have hF (w : E) (i : Fin 3) (y : V 3) :
      fderiv ℝ (F w) y (Pi.single i 1) = F (ξ i • w) y := by
    have hL : HasFDerivAt (fun y => L (y - x)) L y := by
      simp only [map_sub]
      exact L.hasFDerivAt.sub_const _
    have hd := hL.exp.smul_const w
    unfold F
    rw [hd.fderiv]
    simp [L, Pi.single_apply, mul_smul]
  let g := (⇑b) • F v
  have hg : HasCompactSupport g := b.hasCompactSupport.smul_right
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) g :=
    b.contDiff.smul ((L.contDiff.comp (contDiff_id.sub contDiff_const)).exp.smul contDiff_const)
  let p := hg.toSchwartzMap hs
  have hd (u : Multi) : ⇑(Dp u p) =ᶠ[𝓝 x] F (u.eval ξ • v) := by
    induction u using Multi.induction with
    | zero =>
      simp only [Dp_zero, Multi.eval_zero, one_smul]
      filter_upwards [b.eventuallyEq_one] with y hy
      change b y • F v y = _
      rw [hy, Pi.one_apply, one_smul]
    | step u i ih =>
      rw [add_comm, Dp_add, Dp_unit, Multi.eval_add, Multi.eval_single, pow_one, mul_smul]
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
      rw [D1_apply, hy, hF]
  exact ⟨p, hg, fun u => by simpa [F] using (hd u).self_of_nhds⟩

end

namespace WOp

section
variable [Fintype m] [Fintype n] {W U : WOp m n}

theorem act_symbol_test (hw : W.depth ≤ N)
    (x ξ : V 3) (hz : ξ 0 ≠ 0) (v : n → ℝ) (p : Profile n)
    (hp : ∀ u : Multi, Dp u p x = u.eval ξ • v) :
    W.act (Dv N p) x = (ξ 0 ^ N) • (W.symbol x ξ).mulVec v := by
  rw [act_eq_sum, sum_apply, symbol_eq, Matrix.sum_mulVec, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have h := r.need_depth.trans ((le_depth (mem_support.mp hr)).trans hw)
  rw [Mono.act_Dv h, mat_apply, Xp_apply, hp, Mono.dEval_shift h hz, Mono.symbol,
    Matrix.smul_mulVec, ← mul_smul, ← mul_smul, Matrix.mulVec_smul, mul_left_comm]

theorem ext_act_test (hw : W.depth ≤ N) (hu : U.depth ≤ N)
    (he : ∀ p : Profile n, HasCompactSupport (⇑p) →
        W.act (Dv N p) = U.act (Dv N p)) : W = U := by
  apply ext_symbol (x := 0) (ξ := 1) one_ne_zero
  have hz : ∀ᶠ p : V 3 × V 3 in 𝓝 (0, 1), p.2 0 ≠ 0 :=
    ((continuous_apply _).comp continuous_snd).continuousAt.eventually_ne one_ne_zero
  filter_upwards [hz] with ⟨x, ξ⟩ hz
  classical
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨p, hp, hj⟩ := exists_symbol_test x ξ (Pi.single i 1 : n → ℝ)
  apply smul_right_injective _ (pow_ne_zero N hz)
  dsimp only
  rw [← act_symbol_test hw x ξ hz _ p hj, ← act_symbol_test hu x ξ hz _ p hj, he p hp]

theorem ext_act (N : ℕ) (he : ∀ p : Profile n, Mom N p → W.act p = U.act p) :
    W = U := by
  let K := N + max W.depth U.depth
  apply ext_act_test (N := K) (by unfold K; omega) (by unfold K; omega)
  exact fun p _ => he _ ((mom_Dv K p).mono (Nat.le_add_right ..))

end

end WOp

/-! ## Multiplication

Instead of writing closed-form coefficients we construct them recursively,
using the action of generators. This avoids a generalized binomial formula
for negative powers. Uniqueness at word level by `ext_act`.
-/

namespace Mono

/-- Put scalar coefficients on a matrix (`act` scalar proof core). -/
def pack (c : Mono →₀ ℝ) (A : Matrix m n ℝ) : WOp m n :=
  Finsupp.mapRange (· • A) (zero_smul ..) c

@[simp] theorem coeff_pack (c : Mono →₀ ℝ) (A : Matrix m n ℝ) (t) :
    (pack c A).coeff t = c t • A := rfl

@[simp] theorem pack_single (t) (A : Matrix m n ℝ) :
    pack (Finsupp.single t 1) A = WOp.single t A := by
  ext : 1
  rw [coeff_pack, WOp.coeff_single, Finsupp.single_apply]
  split <;> simp

def packₗ (c : Mono →₀ ℝ) : Matrix m n ℝ →ₗ[ℝ] WOp m n where
  toFun := pack c
  map_add' _ _ := WOp.ext fun _ => smul_add ..
  map_smul' _ _ := WOp.ext fun _ => smul_comm ..

@[simp] theorem packₗ_apply (c : Mono →₀ ℝ) (A : Matrix m n ℝ) : packₗ c A = pack c A := rfl

theorem pack_add_smul (c e : Mono →₀ ℝ) (a : ℝ) (A : Matrix m n ℝ) :
    pack (c + a • e) A = pack c A + a • pack e A := by
  ext : 1
  simp [add_smul, mul_smul]

private structure Product (r s : Mono) (c : Mono →₀ ℝ) : Prop where
  int (t : Mono) : ∃ n : ℤ, c t = n
  support (t : Mono) : c t ≠ 0 → r.Compose s t
  act {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
      {f : Profile n} (h : Mom (r.depth + s.depth) f) :
    (pack c A).act f = mat A (r.act (s.act f))

variable {r s : Mono}

private theorem product_deriv (r : Mono) (hs : s.p = 0) :
    Product r s (Finsupp.single (r + s) 1) where
  int t := by
    rw [Finsupp.single_apply]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  support t ht := by
    rw [Finsupp.single_apply] at ht
    split at ht
    · subst t; exact compose_add _ _
    · contradiction
  act A _ h := by
    rw [pack_single, WOp.act_single, act_add_right hs (h.mono
      (Nat.add_le_add r.need_depth s.need_depth))]

private theorem product_X (i) {c e : Mono →₀ ℝ}
    (hc : Product (r + X i) s c) (he : Product (r.lower i) s e) :
    Product r (s + X i) (c + (r.d i : ℝ) • e) where
  int t := by
    obtain ⟨m, hm⟩ := hc.int t
    obtain ⟨n, hn⟩ := he.int t
    exact ⟨m + r.d i * n, by simp [hm, hn]⟩
  support t ht := by
    by_cases hz : c t = 0
    · simp [hz] at ht
      exact (compose_lower (.inr ht.1)).trans (he.support t ht.2)
    · exact (compose_add _ _).trans (hc.support t hz)
  act A f h := by
    rw [depth_add_X] at h
    rw [act_add_X, act_X1 i (mom_act s (h.mono (by have := r.need_depth; omega))),
      pack_add_smul, WOp.act_add, WOp.act_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hc.act _ (h.mono (by rw [depth_add_X]; omega)), map_add, map_smul]
    by_cases hz : r.d i = 0
    · simp [hz]
    · have hd := (compose_lower (.inr hz)).depth_le
      rw [depth_X] at hd
      rw [he.act _ (h.mono (by omega))]

private theorem product_exists (r s : Mono) : ∃ c, Product r s c := by
  let t : Mono := {s with p := 0}
  suffices h : ∀ (u : Multi) (r : Mono), ∃ c, Product r (t + poly u) c by
    have he : t + poly s.p = s := by
      apply Mono.ext <;> simp [t]
    simpa only [he] using h s.p r
  intro u
  induction u using Multi.induction with
  | zero => exact fun r => ⟨_, product_deriv r (by simp [t])⟩
  | step u i ih =>
    intro r
    obtain ⟨c, hc⟩ := ih (r + X i)
    obtain ⟨e, he⟩ := ih (r.lower i)
    have heq : t + poly (u + Pi.single i 1) = (t + poly u) + X i := by
      apply Mono.ext <;> simp [add_assoc]
    rw [heq]
    exact ⟨_, product_X i hc he⟩

/-- Structure coefficients of normal composition. -/
@[no_expose, irreducible] def prod (r s : Mono) : Mono →₀ ℝ :=
  (product_exists r s).choose

private theorem prod_spec (r s : Mono) : Product r s (r.prod s) := by
  rw [prod]
  exact (product_exists r s).choose_spec

theorem prod_integer (r s t : Mono) : ∃ n : ℤ, r.prod s t = n :=
  (prod_spec r s).int t

theorem compose_of_prod {t : Mono} (h : r.prod s t ≠ 0) : r.Compose s t :=
  (prod_spec r s).support t h

end Mono

namespace WOp

section mul

variable [Fintype m]

/-- Bilinear matrix-word multiplication. -/
@[no_expose] def mulₗ : WOp l m →ₗ[ℝ] WOp m n →ₗ[ℝ] WOp l n :=
  lsum fun r => (lsum fun s =>
    ((mulLinearMap ℝ).compr₂ (Mono.packₗ (r.prod s))).flip).flip

instance : HMul (WOp l m) (WOp m n) (WOp l n) := ⟨fun W U => mulₗ W U⟩

variable (W W' : WOp l m) (U U' : WOp m n)

@[simp] theorem mulₗ_apply : mulₗ W U = W * U := rfl

theorem single_mul_single (r s) (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    single r A * single s B = Mono.pack (r.prod s) (A * B) := by
  rw [← mulₗ_apply, mulₗ, lsum_single, LinearMap.flip_apply, lsum_single]
  rfl

theorem coeff_single_mul_single (r s) (A : Matrix l m ℝ) (B : Matrix m n ℝ) (t) :
    (single r A * single s B).coeff t = r.prod s t • (A * B) := by
  rw [single_mul_single, Mono.coeff_pack]

@[simp] theorem mul_zero : W * (0 : WOp m n) = 0 := map_zero (mulₗ W)

@[simp] theorem zero_mul : (0 : WOp l m) * U = 0 := map_zero (mulₗ.flip U)

theorem mul_add : W * (U + U') = W * U + W * U' := map_add (mulₗ W) ..

theorem add_mul : (W + W') * U = W * U + W' * U := map_add (mulₗ.flip U) ..

theorem mul_sub : W * (U - U') = W * U - W * U' := map_sub (mulₗ W) ..

theorem sub_mul : (W - W') * U = W * U - W' * U := map_sub (mulₗ.flip U) ..

@[simp] theorem mul_neg : W * -U = -(W * U) := map_neg (mulₗ W) _

@[simp] theorem neg_mul : -W * U = -(W * U) := map_neg (mulₗ.flip U) _

@[simp] theorem mul_smul (a : ℝ) : W * (a • U) = a • (W * U) := map_smul (mulₗ W) ..

@[simp] theorem smul_mul (a : ℝ) : (a • W) * U = a • (W * U) := map_smul (mulₗ.flip U) ..

theorem mul_sum (s : Finset ι) (f : ι → WOp m n) :
    W * (∑ i ∈ s, f i) = ∑ i ∈ s, W * f i := map_sum (mulₗ W) f s

theorem sum_mul (s : Finset ι) (f : ι → WOp l m) :
    (∑ i ∈ s, f i) * U = ∑ i ∈ s, f i * U := map_sum (mulₗ.flip U) f s

variable {W U}

theorem coeff_mul_sum (s t : Finset Mono) (hs : W.support ⊆ s) (ht : U.support ⊆ t) (u) :
    (W * U).coeff u = ∑ r ∈ s, ∑ q ∈ t, r.prod q u • (W.coeff r * U.coeff q) := by
  conv_lhs => rw [← W.sum_single s hs, ← U.sum_single t ht, sum_mul]
  simp only [mul_sum, coeff_sum, coeff_single_mul_single]

omit [Fintype m] in
theorem support_subset_box (h : W.depth ≤ N) : W.support ⊆ Mono.box N :=
  fun _ hr => Mono.mem_box.mpr ((le_depth (mem_support.mp hr)).trans h)

theorem coeff_mul_box (hw : W.depth ≤ M) (hu : U.depth ≤ N) (u) :
    (W * U).coeff u = ∑ r ∈ Mono.box M, ∑ s ∈ Mono.box N, r.prod s u • (W.coeff r * U.coeff s) :=
  coeff_mul_sum _ _ (support_subset_box hw) (support_subset_box hu) _

/-- Composition respects support restrictions. -/
theorem On.mul {P Q R : Mono → Prop} (hw : W.On P) (hu : U.On Q)
    (h : ∀ r s t, P r → Q s → r.Compose s t → R t) : (W * U).On R := by
  refine on_iff.mpr fun t ht => ?_
  rw [coeff_mul_sum _ _ Finset.Subset.rfl Finset.Subset.rfl]
  refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
  have hz : r.prod s t = 0 := by
    by_contra he
    exact ht (h r s t (hw r (mem_support.mp hr)) (hu s (mem_support.mp hs))
      (Mono.compose_of_prod he))
  rw [hz, zero_smul]

theorem depth_mul_le (W : WOp l m) (U : WOp m n) :
    (W * U).depth ≤ W.depth + U.depth :=
  depth_le.mpr <| (depth_le.mp le_rfl).mul (depth_le.mp le_rfl) fun _ _ _ hr hs hc =>
    hc.depth_le.trans (Nat.add_le_add hr hs)

variable [Fintype l] [Fintype n]

theorem act_single_mul_single (r s : Mono) (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    {f : Profile n} (h : Mom (r.depth + s.depth) f) :
    (single r A * single s B).act f = (single r A).act ((single s B).act f) := by
  rw [single_mul_single, (Mono.prod_spec r s).act _ h, act_single, act_single,
    r.act_mat (s.mom_act (h.mono (by have := r.need_depth; omega))), mat_mul]

theorem act_mul {f : Profile n} (h : Mom (W.depth + U.depth) f) :
    (W * U).act f = W.act (U.act f) := by
  conv => rhs; rw [← W.sum_support, ← U.sum_support, act_sum, LinearMap.sum_apply]
  conv => lhs; rw [← W.sum_support, ← U.sum_support, sum_mul, act_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro r hr
  rw [mul_sum, act_sum, LinearMap.sum_apply, act_sum, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply act_single_mul_single
  exact h.mono (Nat.add_le_add (le_depth (mem_support.mp hr)) (le_depth (mem_support.mp hs)))

theorem mul_assoc [Fintype k] (W : WOp l m) (U : WOp m n) (V : WOp n k) :
    W * U * V = W * (U * V) := by
  refine ext_act (W.depth + U.depth + V.depth) fun f h => ?_
  rw [act_mul (h.mono (by have := W.depth_mul_le U; omega)),
    act_mul (V.mom_act (h.mono (by omega))),
    act_mul (h.mono (by have := U.depth_mul_le V; omega)),
    act_mul (h.mono (by omega))]

end mul

/-- Constant matrix. -/
def C : Matrix m n ℝ →ₗ[ℝ] WOp m n := singleₗ 0

theorem C_eq (A : Matrix m n ℝ) : C A = single 0 A := rfl

@[simp] theorem coeff_C (A : Matrix m n ℝ) (r) :
    (C A).coeff r = if r = 0 then A else 0 := by simp [C_eq, coeff_single, eq_comm]

@[simp] theorem depth_C (A : Matrix m n ℝ) : (C A).depth = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [C_eq] using depth_single 0 A)

section

variable [Fintype l] [Fintype m] [Fintype n]

@[simp] theorem act_C (A : Matrix m n ℝ) (f : Profile n) :
    (C A).act f = mat A f := by rw [C_eq, act_single, Mono.act_zero]

theorem single_mul_poly_left (u) (s) (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    single (Mono.poly u) A * single s B = single (Mono.poly u + s) (A * B) := by
  refine ext_act ((Mono.poly u).depth + s.depth) fun f h => ?_
  rw [single_mul_single, (Mono.prod_spec ..).act _ h, act_single, add_comm (Mono.poly u),
    Mono.act_add_poly, Mono.act_poly]

theorem single_mul_deriv_right (r) {s : Mono} (hs : s.p = 0)
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    single r A * single s B = single (r + s) (A * B) := by
  refine ext_act (r.depth + s.depth) fun f h => ?_
  rw [single_mul_single, (Mono.prod_spec ..).act _ h, act_single,
    Mono.act_add_right hs (h.mono (Nat.add_le_add r.need_depth s.need_depth))]

@[simp] theorem C_mul_single (s) (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    C A * single s B = single s (A * B) := by
  have := single_mul_poly_left 0 s A B
  rw [show Mono.poly 0 = 0 from rfl, zero_add] at this
  exact this

@[simp] theorem single_mul_C (r) (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    single r A * C B = single r (A * B) := by
  rw [C_eq, single_mul_deriv_right _ Mono.p_zero, add_zero]

theorem C_mul (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    C (A * B) = C A * C B := (C_mul_single 0 A B).symm

@[simp] theorem coeff_C_mul (A : Matrix l m ℝ) (W : WOp m n) (r) :
    (C A * W).coeff r = A * W.coeff r := by
  induction W using WOp.induction with
  | zero => simp
  | add _ _ ih jh => simp [mul_add, Matrix.mul_add, ih, jh]
  | single s B =>
    rw [C_mul_single, coeff_single, coeff_single]
    split <;> simp

@[simp] theorem coeff_mul_C (W : WOp l m) (A : Matrix m n ℝ) (r) :
    (W * C A).coeff r = W.coeff r * A := by
  induction W using WOp.induction with
  | zero => simp
  | add _ _ ih jh => simp [add_mul, Matrix.add_mul, ih, jh]
  | single s B =>
    rw [single_mul_C, coeff_single, coeff_single]
    split <;> simp

theorem On.C_mul {P : Mono → Prop} (A : Matrix l m ℝ) {W : WOp m n} (h : W.On P) :
    (C A * W).On P :=
  on_iff.mpr fun _ hr => by rw [coeff_C_mul, h.eq_zero hr, Matrix.mul_zero]

theorem On.mul_C {P : Mono → Prop} {W : WOp l m} (h : W.On P) (A : Matrix m n ℝ) :
    (W * C A).On P :=
  on_iff.mpr fun _ hr => by rw [coeff_mul_C, h.eq_zero hr, Matrix.zero_mul]

end

instance [DecidableEq n] : One (WOp n n) := ⟨C 1⟩

@[simp] theorem C_one [DecidableEq n] : C 1 = (1 : WOp n n) := rfl

@[simp] theorem depth_one [DecidableEq n] : (1 : WOp n n).depth = 0 := depth_C _

section
variable [Fintype m] [Fintype n]

@[simp] theorem act_one [DecidableEq n] (f : Profile n) : (1 : WOp n n).act f = f := by
  rw [← C_one, act_C, mat_one]

@[simp] theorem one_mul [DecidableEq m] (W : WOp m n) : (1 : WOp m m) * W = W := by
  refine WOp.ext fun r => ?_
  rw [← C_one, coeff_C_mul, Matrix.one_mul]

@[simp] theorem mul_one [DecidableEq n] (W : WOp m n) : W * (1 : WOp n n) = W := by
  refine WOp.ext fun r => ?_
  rw [← C_one, coeff_mul_C, Matrix.mul_one]

instance : Mul (WOp n n) := ⟨fun W U => mulₗ W U⟩

variable [DecidableEq n]

instance : Ring (WOp n n) where
  __ := (inferInstance : AddCommGroup (WOp n n))
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  zero_mul := zero_mul
  mul_zero := mul_zero
  left_distrib := mul_add
  right_distrib := add_mul

instance : Algebra ℝ (WOp n n) :=
  .ofModule (fun _ _ _ => smul_mul ..) (fun _ _ _ => mul_smul ..)

end

/-! ### Generators -/

variable (n) in
def letter [DecidableEq n] (r : Mono) : WOp n n := single r 1

section
variable [DecidableEq n]

@[simp] theorem letter_zero : letter n 0 = 1 := rfl

theorem depth_letter (r) : (letter n r).depth ≤ r.depth := depth_single ..

theorem on_letter {P : Mono → Prop} {r} (hr : P r) : (letter n r).On P := on_single hr

variable [Fintype m] [Fintype n]

@[simp] theorem act_letter (r) (f : Profile n) :
    (letter n r).act f = r.act f := by rw [letter, act_single, mat_one]

@[simp] theorem C_mul_letter (A : Matrix m n ℝ) (r) :
    C A * letter n r = single r A := by rw [letter, C_mul_single, Matrix.mul_one]

@[simp] theorem letter_mul_C (A : Matrix n m ℝ) (r) :
    letter n r * C A = single r A := by rw [letter, single_mul_C, Matrix.one_mul]

theorem poly_mul_letter (u) (r) :
    letter n (Mono.poly u) * letter n r = letter n (Mono.poly u + r) := by
  unfold letter
  rw [single_mul_poly_left, Matrix.one_mul]

theorem letter_mul_deriv (r) {s : Mono} (hs : s.p = 0) :
    letter n r * letter n s = letter n (r + s) := by
  unfold letter
  rw [single_mul_deriv_right _ hs, Matrix.one_mul]

theorem letter_mul_X (r) (i) :
    letter n r * letter n (Mono.X i) =
      letter n (r + Mono.X i) + (r.d i : ℝ) • letter n (r.lower i) := by
  refine ext_act (r.depth + 1) fun f h => ?_
  have h₁ := depth_letter (n := n) r
  have h₂ := depth_letter (n := n) (Mono.X i)
  rw [Mono.depth_X] at h₂
  rw [act_mul (h.mono (Nat.add_le_add h₁ h₂))]
  simp only [act_letter, Mono.act_X, act_add, act_smul, LinearMap.add_apply, LinearMap.smul_apply]
  exact Mono.act_X1 i (h.mono (Nat.add_le_add_right r.need_depth 1))

theorem D_mul_X (i j) :
    letter n (Mono.D i) * letter n (Mono.X j) =
      letter n (Mono.X j) * letter n (Mono.D i) + if i = j then 1 else 0 := by
  rw [letter_mul_X, letter_mul_deriv _ (Mono.p_D i), add_comm (Mono.D i)]
  obtain rfl | hij := eq_or_ne i j
  · have h : (Mono.D i).lower i = 0 := by
      apply Mono.ext
      · rfl
      · rw [Mono.d_lower (.inr (by simp)), Mono.d_D, sub_self]; rfl
    simp [h]
  · simp [hij, hij.symm]

theorem long_mul_long (a b) :
    letter n (Mono.long a) * letter n (Mono.long b) = letter n (Mono.long (a + b)) := by
  rw [letter_mul_deriv _ (Mono.p_long b), Mono.long_add]

theorem coeff_mul_deriv (W : WOp m n) {s : Mono} (hs : s.p = 0) (r) :
    (W * letter n s).coeff (r + s) = W.coeff r := by
  induction W using WOp.induction with
  | zero => simp
  | add _ _ ih jh => rw [add_mul, coeff_add, coeff_add, ih, jh]
  | single u A =>
    rw [letter, single_mul_deriv_right _ hs, coeff_single, coeff_single]
    simp

theorem coeff_mul_long (W : WOp m n) (a) (r) :
    (W * letter n (Mono.long a)).coeff r = W.coeff (r + Mono.long (-a)) := by
  have := coeff_mul_deriv W (Mono.p_long a) (r + Mono.long (-a))
  rwa [add_assoc, ← Mono.long_add, neg_add_cancel, Mono.long_zero, add_zero] at this

end

/-! ### Bounded bilinear representatives -/

section
variable [Fintype l] [Fintype m] [Fintype n]

def boxMul (M N : ℕ) : WOp l m →L[ℝ] WOp m n →L[ℝ] WOp l n :=
  boxL M ((boxL N).comp mulₗ)

theorem boxMul_eq {W : WOp l m} {U : WOp m n}
    (hw : W.depth ≤ M) (hu : U.depth ≤ N) :
    boxMul M N W U = W * U := by
  rw [boxMul, boxL_eq _ hw, LinearMap.comp_apply, boxL_eq _ hu, mulₗ_apply]

end

end WOp

/-! ## Weight scaling

Parameter `a` is a vector of **logarithmic** dilations. Then
`W.act (dilate a p) = dilate a ((W.scale a).act p)` (`act_dilate`).
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dilation (a : V 3) : V 3 ≃L[ℝ] V 3 where
  toFun x i := Real.exp (a i) * x i
  invFun x i := Real.exp (-(a i)) * x i
  left_inv x := by ext; simp [← mul_assoc, ← Real.exp_add]
  right_inv x := by ext; simp [← mul_assoc, ← Real.exp_add]
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_left_comm _ c]

@[simp] theorem dilation_apply (a x : V 3) (i) :
    dilation a x i = Real.exp (a i) * x i := rfl

@[simp] theorem dilation_zero (x : V 3) : dilation 0 x = x := by ext; simp

theorem dilation_add (a b x : V 3) :
    dilation (a + b) x = dilation a (dilation b x) := by
  ext; simp [Real.exp_add, mul_assoc]

@[simp] theorem dilation_symm (a : V 3) : (dilation a).symm = dilation (-a) := by ext; rfl

def dilate (a : V 3) : 𝓢(V 3, E) →L[ℝ] 𝓢(V 3, E) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilation a)

@[simp] theorem dilate_apply (a : V 3) (p : 𝓢(V 3, E)) (x) :
    dilate a p x = p (dilation a x) := rfl

@[simp] theorem dilate_zero (p : 𝓢(V 3, E)) : dilate 0 p = p := by ext; simp

theorem dilate_add (a b : V 3) (p : 𝓢(V 3, E)) :
    dilate (a + b) p = dilate a (dilate b p) := by
  rw [add_comm]
  ext; simp [dilation_add]

theorem mat_dilate [Fintype m] [Fintype n] (A : Matrix m n ℝ) (a) (p : Profile n) :
    mat A (dilate a p) = dilate a (mat A p) := by ext; rfl

theorem D1_dilate (i) (a) (p : 𝓢(V 3, E)) :
    D1 i (dilate a p) = Real.exp (a i) • dilate a (D1 i p) := by
  ext x
  rw [D1_apply, smul_apply, dilate_apply, D1_apply]
  have hf := (p.hasFDerivAt _).comp x (dilation a).hasFDerivAt
  change fderiv ℝ (⇑p ∘ ⇑(dilation a)) x _ = _
  rw [hf.fderiv, ContinuousLinearMap.comp_apply, ← map_smul]
  congr 1
  ext j
  simp [Pi.single_apply]
  split <;> simp_all only

theorem Dp_dilate (u : Multi) (a) (p : 𝓢(V 3, E)) :
    Dp u (dilate a p) =
      Real.exp ((Mono.poly u).gain a) • dilate a (Dp u p) := by
  induction u using Multi.induction with
  | zero =>
    rw [show Mono.poly 0 = 0 from rfl]; simp
  | step u i ih =>
    have he : Mono.poly (Pi.single i 1 + u) = Mono.poly u + Mono.X i := by
      ext <;> simp [add_comm]
    rw [add_comm, Dp_add, Dp_add, Dp_unit, ih, map_smul, D1_dilate, he, Mono.gain_add,
      Mono.gain_X, Real.exp_add, mul_smul]

theorem Dv_dilate (N : ℕ) (a) (p : 𝓢(V 3, E)) :
    Dv N (dilate a p) = Real.exp (N * a 0) • dilate a (Dv N p) := by
  have he : (Mono.poly (Pi.single 0 N)).gain a = N * a 0 := by
    simp [Mono.gain, Pi.single_apply]
  unfold Dv
  rw [Dp_dilate, he]

theorem dilate_Dv (a) (N : ℕ) (p : 𝓢(V 3, E)) :
    dilate a (Dv N p) = Real.exp (-(N * a 0)) • Dv N (dilate a p) := by
  rw [Dv_dilate, ← mul_smul, ← Real.exp_add]; simp

theorem Mom.dilate {p : 𝓢(V 3, E)} (h : Mom N p) (a) : Mom N (dilate a p) := by
  obtain ⟨q, rfl⟩ := h
  rw [dilate_Dv]
  exact (mom_Dv ..).smul _

theorem Multi.eval_dilation (u : Multi) (a x) :
    u.eval (dilation a x) = Real.exp ((Mono.poly u).gain a) * u.eval x := by
  simp [Mono.gain, Multi.eval, mul_pow, Real.exp_sum, Real.exp_nat_mul, Finset.prod_mul_distrib]

theorem dilate_Xp (u : Multi) (a) (p : 𝓢(V 3, E)) :
    dilate a (Xp u p) = Real.exp ((Mono.poly u).gain a) • Xp u (dilate a p) := by
  ext; simp [Multi.eval_dilation, mul_smul]

theorem Mono.act_dilate (r : Mono) (a) {p : 𝓢(V 3, E)} (h : Mom r.need p) :
    r.act (dilate a p) = Real.exp (-r.gain a) • dilate a (r.act p) := by
  obtain ⟨q, rfl⟩ := h
  have he : -(r.need * a 0) + (Mono.poly (r.shift r.need)).gain a =
      -r.gain a + (Mono.poly r.p).gain a := by
    have he₁ : r + Mono.long (r.need : ℤ) =
        Mono.poly r.p + Mono.deriv (r.shift r.need) := by
      apply Mono.ext
      · simp
      funext i
      simp [Mono.shift_cast le_rfl, Pi.single_apply]
    have he₂ (u : Multi) : (Mono.deriv u).gain a = -(Mono.poly u).gain a := by
      simp [Mono.gain, Finset.sum_neg_distrib]
    have := congrArg (Mono.gain a) he₁
    simp [he₂] at this
    linarith
  rw [dilate_Dv, map_smul, Mono.act_Dv le_rfl, Mono.act_Dv le_rfl, dilate_Xp, Dp_dilate, map_smul,
    ← mul_smul, ← Real.exp_add, he, Real.exp_add, mul_smul]

namespace WOp

def scaleₗ (a : V 3) : WOp m n →ₗ[ℝ] WOp m n :=
  map fun r => Real.exp (-r.gain a) • LinearMap.id

def scale (W : WOp m n) (a : V 3) : WOp m n := scaleₗ a W

variable (W U : WOp m n) (a : V 3)

@[simp] theorem scaleₗ_apply : scaleₗ a W = W.scale a := rfl

@[simp] theorem coeff_scale (r) :
    (W.scale a).coeff r = Real.exp (-r.gain a) • W.coeff r := by
  simp [scale, scaleₗ]

theorem scale_single (r) (A : Matrix m n ℝ) :
    (single r A).scale a = Real.exp (-r.gain a) • single r A := by
  ext s : 1
  simp only [coeff_scale, coeff_smul, coeff_single]
  split
  · subst s; rfl
  · simp

@[simp] theorem scale_C (A : Matrix m n ℝ) : (C A).scale a = C A := by
  simp [C_eq, scale_single]

@[simp] theorem scale_one [DecidableEq n] : (1 : WOp n n).scale a = 1 := scale_C ..

@[simp] theorem scale_zero : (0 : WOp m n).scale a = 0 := map_zero (scaleₗ a)
@[simp] theorem scale_add : (W + U).scale a = W.scale a + U.scale a := map_add (scaleₗ a) ..
@[simp] theorem scale_sub : (W-U).scale a = W.scale a - U.scale a := map_sub (scaleₗ a) ..
@[simp] theorem scale_neg : (-W).scale a = -(W.scale a) := map_neg (scaleₗ a) _
@[simp] theorem scale_smul (c : ℝ) : (c • W).scale a = c • W.scale a := map_smul (scaleₗ a) ..

@[simp] theorem scale_sum (s : Finset ι) (f : ι → WOp m n) :
    (∑ i ∈ s, f i).scale a = ∑ i ∈ s, (f i).scale a := map_sum (scaleₗ a) f s

@[simp] theorem zero_scale : W.scale 0 = W := WOp.ext fun _ => by simp

theorem add_scale (b : V 3) : W.scale (a + b) = (W.scale b).scale a := by
  ext : 1
  rw [coeff_scale, coeff_scale, coeff_scale, Mono.add_gain, neg_add, Real.exp_add, SemigroupAction.mul_smul]

@[simp] theorem neg_scale_scale : (W.scale a).scale (-a) = W := by rw [← add_scale]; simp

@[simp] theorem scale_neg_scale : (W.scale (-a)).scale a = W := by rw [← add_scale]; simp

@[simp] theorem support_scale : (W.scale a).support = W.support := by
  ext; simp [smul_eq_zero]

@[simp] theorem on_scale {P : Mono → Prop} : (W.scale a).On P ↔ W.On P := by
  simp [On, smul_eq_zero]

theorem On.scale {P : Mono → Prop} {W : WOp m n} (h : W.On P) : (W.scale a).On P :=
  (on_scale ..).mpr h

@[simp] theorem depth_scale : (W.scale a).depth = W.depth := by simp [depth]

theorem scale_mul [Fintype m] (W : WOp l m) (U : WOp m n) :
    (W * U).scale a = W.scale a * U.scale a := by
  ext t : 1
  rw [coeff_scale, coeff_mul_box le_rfl le_rfl, coeff_mul_box (depth_scale ..).le (depth_scale ..).le]
  simp only [Finset.smul_sum, coeff_scale]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h : r.prod s t = 0
  · simp [h]
  rw [(Mono.compose_of_prod h).gain_eq, neg_add, Real.exp_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_comm, SemigroupAction.mul_smul]

theorem act_dilate [Fintype m] [Fintype n] {p : Profile n} (h : Mom W.depth p) :
    W.act (dilate a p) = dilate a ((W.scale a).act p) := by
  rw [act_eq_sum, act_eq_sum, support_scale, map_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [coeff_scale, mat_smul, map_smul, Mono.act_dilate _ _ (h.mono
    (r.need_depth.trans (le_depth (mem_support.mp hr)))), map_smul, mat_dilate]

/-! ## The gain derivation -/

/-- Multiply each term by its gain (the negative of infinitesimal scaling). -/
def grading (a : V 3) : WOp m n →ₗ[ℝ] WOp m n :=
  map fun r => r.gain a • LinearMap.id

@[simp] theorem coeff_grading (r) :
    (grading a W).coeff r = r.gain a • W.coeff r := by simp [grading]

theorem grading_single (r) (A : Matrix m n ℝ) :
    grading a (single r A) = r.gain a • single r A := by
  ext s : 1
  obtain rfl | h := eq_or_ne r s
  · simp
  · simp [h]

@[simp] theorem grading_C (A : Matrix m n ℝ) : grading a (C A) = 0 := by
  simp [C_eq, grading_single]

theorem On.grading {P : Mono → Prop} {W : WOp m n} (h : W.On P) :
    (grading a W).On P := h.map _

theorem depth_grading : (grading a W).depth ≤ W.depth := depth_map _ W

@[simp] theorem zero_grading : grading 0 W = 0 := WOp.ext fun _ => by simp

theorem add_grading (b : V 3) : grading (a + b) W = grading a W + grading b W :=
  WOp.ext fun _ => by simp [add_smul]

@[simp] theorem neg_grading : grading (-a) W = -grading a W :=
  WOp.ext fun _ => by simp

theorem grading_mul_single [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (r s) :
    grading a (single r A * single s B) =
    (r.gain a + s.gain a) • (single r A * single s B) := by
  ext t : 1
  rw [coeff_grading, coeff_smul, coeff_single_mul_single]
  by_cases h : r.prod s t = 0
  · simp [h]
  rw [(Mono.compose_of_prod h).gain_eq]

theorem grading_mul [Fintype m] (W : WOp l m) (U : WOp m n) :
    grading a (W * U) = grading a W * U + W * grading a U := by
  induction W using WOp.induction with
  | zero => simp
  | add _ _ ih jh =>
    simp only [add_mul, map_add, ih, jh]
    exact add_add_add_comm ..
  | single r A =>
    induction U using WOp.induction with
    | zero => simp
    | add _ _ ih jh =>
      simp only [mul_add, map_add, ih, jh]
      exact add_add_add_comm ..
    | single s B =>
      rw [grading_mul_single, grading_single, grading_single, smul_mul, mul_smul, add_smul]

/-! ## Finite-dimensional calculus -/

section curves

open scoped Matrix.Norms.Elementwise

def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Mono.gainL (r : Mono) : V 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => r.gain a
      map_add' := r.add_gain
      map_smul' := r.smul_gain }

@[simp] theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Mono.gainL_apply (r : Mono) (a) : r.gainL a = r.gain a := rfl

variable [Fintype m] [Fintype n]
variable {t : ℝ} {f : ℝ → WOp m n} {f' : WOp m n}

theorem hasDerivAt_coeff (hf : HasDerivAt f f' t) (r) :
    HasDerivAt (fun u => (f u).coeff r) (f'.coeff r) t :=
  (coeffL (m := m) (n := n) r).hasFDerivAt.comp_hasDerivAt t hf

private theorem on_of_hasDerivAt_coeff {P} (h : ∀ᶠ u in 𝓝 t, (f u).On P)
    (hf : ∀ r, HasDerivAt (fun u => (f u).coeff r) (f'.coeff r) t) : f'.On P := by
  refine on_iff.mpr fun r hr => (hf r).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq ?_)
  exact h.mono fun u hu => hu.eq_zero hr

theorem on_of_hasDerivAt {P} (h : ∀ᶠ u in 𝓝 t, (f u).On P)
    (hf : HasDerivAt f f' t) : f'.On P :=
  on_of_hasDerivAt_coeff h (hasDerivAt_coeff hf)

theorem on_deriv {P} (h : ∀ᶠ u in 𝓝 t, (f u).On P) : (deriv f t).On P := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact on_of_hasDerivAt h hf.hasDerivAt
  · rw [deriv_zero_of_not_differentiableAt hf]
    exact on_zero

theorem depth_deriv (h : ∀ᶠ u in 𝓝 t, (f u).depth ≤ N) : (deriv f t).depth ≤ N :=
  depth_le.mpr (on_deriv (h.mono fun _ => depth_le.mp))

theorem depth_of_hasDerivAt (h : ∀ᶠ u in 𝓝 t, (f u).depth ≤ N)
    (hf : HasDerivAt f f' t) : f'.depth ≤ N := by rw [← hf.deriv]; exact depth_deriv h

theorem hasDerivAt_of_coeff (h : ∀ᶠ u in 𝓝 t, (f u).depth ≤ N)
    (hf : ∀ r, HasDerivAt (fun u => (f u).coeff r) (f'.coeff r) t) :
    HasDerivAt f f' t := by
  have h' : f'.depth ≤ N := depth_le.mpr (on_of_hasDerivAt_coeff (h.mono fun _ => depth_le.mp) hf)
  rw [← sum_box h']
  have hd (r) : HasDerivAt (fun u => single r ((f u).coeff r)) (single r (f'.coeff r)) t :=
    (singleL (m := m) (n := n) r).hasFDerivAt.comp_hasDerivAt t (hf r)
  apply (HasDerivAt.sum (u := Mono.box N) (fun r _ => hd r)).congr_of_eventuallyEq
  filter_upwards [h] with u hu
  rw [Finset.sum_apply, sum_box hu]

theorem hasDerivAt_mul [Fintype l]
    {g : ℝ → WOp l m} {g' : WOp l m} (hg : HasDerivAt g g' t) (hf : HasDerivAt f f' t)
    (gm : ∀ᶠ u in 𝓝 t, (g u).depth ≤ M) (fn : ∀ᶠ u in 𝓝 t, (f u).depth ≤ N) :
    HasDerivAt (fun u => g u * f u) (g' * f t + g t * f') t := by
  rw [← boxMul_eq (depth_of_hasDerivAt gm hg) fn.self_of_nhds,
    ← boxMul_eq gm.self_of_nhds (depth_of_hasDerivAt fn hf)]
  apply (((boxMul M N).hasFDerivAt.comp_hasDerivAt t hg).clm_apply hf).congr_of_eventuallyEq
  exact (gm.and fn).mono fun _ h => (boxMul_eq h.1 h.2).symm

theorem hasDerivAt_scale {a : ℝ → V 3} {a'} (ha : HasDerivAt a a' t) (hf : HasDerivAt f f' t)
    (fn : ∀ᶠ u in 𝓝 t, (f u).depth ≤ N) :
    HasDerivAt (fun u => (f u).scale (a u)) ((f' - grading a' (f t)).scale (a t)) t := by
  apply hasDerivAt_of_coeff (fn.mono fun _ h => (depth_scale ..).le.trans h)
  intro r
  simp only [coeff_scale, coeff_sub, coeff_grading]
  have hg : HasDerivAt (fun u => r.gain (a u)) (r.gain a') t :=
    r.gainL.hasFDerivAt.comp_hasDerivAt t ha
  simpa [smul_sub, SemigroupAction.mul_smul, sub_eq_add_neg] using!
    hg.neg.exp.smul (hasDerivAt_coeff hf r)

end curves

section smooth

open scoped Matrix.Norms.Elementwise

variable [Fintype m] [Fintype n]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {j : WithTop ℕ∞} {x : X} {f : X → WOp m n}

theorem contDiffAt_coeff (hf : ContDiffAt ℝ j f x) (r) :
    ContDiffAt ℝ j (fun u => (f u).coeff r) x :=
  (coeffL (m := m) (n := n) r).contDiff.contDiffAt.comp x hf

theorem contDiffAt_of_coeff (fn : ∀ᶠ u in 𝓝 x, (f u).depth ≤ N)
    (hf : ∀ r, ContDiffAt ℝ j (fun u => (f u).coeff r) x) :
    ContDiffAt ℝ j f x := by
  have hs (r) : ContDiffAt ℝ j (fun u => single r ((f u).coeff r)) x :=
    (singleL (m := m) (n := n) r).contDiff.contDiffAt.comp x (hf r)
  have hg : ContDiffAt ℝ j (fun u => ∑ r ∈ Mono.box N, single r ((f u).coeff r)) x :=
    ContDiffAt.sum (fun r _ => hs r)
  exact hg.congr_of_eventuallyEq (fn.mono fun _ h => (sum_box h).symm)

theorem contDiffAt_mul [Fintype l] {g : X → WOp l m}
    (hg : ContDiffAt ℝ j g x) (hf : ContDiffAt ℝ j f x)
    (gm : ∀ᶠ u in 𝓝 x, (g u).depth ≤ M)
    (fn : ∀ᶠ u in 𝓝 x, (f u).depth ≤ N) :
    ContDiffAt ℝ j (fun u => g u * f u) x :=
  (((boxMul (n := n) M N).contDiff.contDiffAt.comp x hg).clm_apply hf).congr_of_eventuallyEq
    ((gm.and fn).mono fun _ h => (boxMul_eq h.1 h.2).symm)

theorem contDiffAt_scale {a : X → V 3}
    (ha : ContDiffAt ℝ j a x) (hf : ContDiffAt ℝ j f x)
    (fn : ∀ᶠ u in 𝓝 x, (f u).depth ≤ N) :
    ContDiffAt ℝ j (fun u => (f u).scale (a u)) x := by
  apply contDiffAt_of_coeff (fn.mono fun _ h => (depth_scale ..).le.trans h)
  intro r
  simp only [coeff_scale]
  exact (r.gainL.contDiff.contDiffAt.comp x ha).neg.exp.smul (contDiffAt_coeff hf r)

theorem contDiffAt_grading {a : X → V 3}
    (ha : ContDiffAt ℝ j a x) (hf : ContDiffAt ℝ j f x)
    (fn : ∀ᶠ u in 𝓝 x, (f u).depth ≤ N) :
    ContDiffAt ℝ j (fun u => grading (a u) (f u)) x := by
  apply contDiffAt_of_coeff (fn.mono fun _ h => (depth_grading ..).trans h)
  intro r
  simp only [coeff_grading]
  exact (r.gainL.contDiff.contDiffAt.comp x ha).smul (contDiffAt_coeff hf r)

end smooth

end WOp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl
