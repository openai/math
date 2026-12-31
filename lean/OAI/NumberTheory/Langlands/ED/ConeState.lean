module

public import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.ED.WidthReal
import OAI.NumberTheory.Langlands.ED.Width.WidthPSD

/-!
# Nonnegative states and their growth

`ConeState` means a rectangular polynomial nonnegative on positive
semidefinite widths. Core positivity rules. For growth in an extra
parameter z it's enough to have a lower bound on the cone (not
necessary also to have the upper bound) together with growth control
on the diagonal: any excess leading coefficient would be a cone state
and cannot vanish on that ray.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Filter Topology Polynomial
open scoped ComplexOrder ComplexConjugate

variable {d : Type} {P : Matrix d d ℂ → ℂ}

/-- A rectangular polynomial nonnegative on the PSD cone. -/
structure ConeState (P : Matrix d d ℂ → ℂ) : Prop extends Rect P where
  nonneg : ∀ ⦃W : Width d⦄, W.Nonneg → 0 ≤ P W.mat

namespace ConeState

theorem base (hp : ConeState P) : 0 ≤ P 0 := by
  simpa using hp.nonneg Width.nonneg_zero

variable [Fintype d]

theorem deriv (hp : ConeState P) (x : d → ℂ) : ConeState (dxy x x P) where
  toRect := hp.toRect.deriv x x
  nonneg := by
    intro W h
    revert x
    have nn (y : d → GaussRat) : 0 ≤ dxy (GaussRat.toComplex ∘ y)
        (GaussRat.toComplex ∘ y) P W.mat := by
      apply Rect.nonneg_ray (a := P W.mat)
      intro n
      rw [← Rat.cast_natCast (α := ℂ) n, ← hp.toRect.line, ← Width.mat_sq,
        ← Width.mat_smul, ← Width.mat_add]
      exact hp.nonneg (h.add ((Width.nonneg_sq y).smul (by positivity)))
    exact fun x => GaussRat.denseRange_row.induction_on x
      (isClosed_le continuous_const
        ((hp.poly.continuous.comp (continuous_const.add
          (continuous_dir continuous_id continuous_id))).sub continuous_const)) nn

theorem mono_add (hp : ConeState P) {V : Width d} (hv : V.Nonneg) :
    ∀ ⦃W : Width d⦄, W.Nonneg → P W.mat ≤ P (W + V).mat := by
  let S : AddSubmonoid (Width d) := {
    carrier := {V | V.Nonneg ∧ ∀ ⦃W : Width d⦄, W.Nonneg → P W.mat ≤ P (W + V).mat}
    zero_mem' := ⟨Width.nonneg_zero, fun _ _ => by rw [add_zero]⟩
    add_mem' := fun hx hy => ⟨hx.1.add hy.1, fun W h => by
      rw [← add_assoc]
      exact (hx.2 h).trans (hy.2 (h.add hx.1))⟩
  }
  exact (hv.mem_of_sq_mem S fun x => ⟨Width.nonneg_sq x, fun W h => by
    rw [Width.mat_add, Width.mat_sq]
    exact sub_nonneg.mp ((hp.deriv _).nonneg h)⟩).2

end ConeState

theorem Upper.positive [Finite d] : Upper {W : Width d | W.Positive} where
  nonempty := by
    classical
    cases nonempty_fintype d
    exact ⟨1,Width.positive_one⟩
  up := fun W V h k => by
    have := Width.Positive.add_nonneg h k
    rwa [add_sub_cancel] at this
  down := fun W h => by
    have t := Width.Positive.smul h (q := 1/2) (by norm_num)
    exact ⟨_, t, by convert t using 1; module⟩

namespace ConeState

variable [Fintype d]

theorem real (hp : ConeState P) : RealPoly P :=
  hp.poly.real_upper Upper.positive (fun _ h => Complex.conj_eq_iff_im.mpr
    (hp.nonneg (Width.Positive.nonneg h)).2.symm)

theorem zero_of_ray (hp : ConeState P) {I : Width d} (hi : I.Positive)
    (h : ∀ᶠ q : ℚ in atTop, P (q • I).mat = 0) : P = 0 := by
  apply hp.poly.ext_upper .zero Upper.positive
  intro W hw
  have n := Width.Positive.nonneg hw
  obtain ⟨q,hq,eq⟩ := ((hi.eventually_smul_sub W).and h).exists
  have := hp.mono_add hq.nonneg n
  rw [add_sub_cancel, eq] at this
  exact le_antisymm this (hp.nonneg n)

end ConeState

/-- Reading the top allowed coefficient as a limit. -/
theorem tendsto_coeff_top {p : ℂ[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    Tendsto (fun n : ℕ => p.eval (n:ℂ) / (n:ℂ)^k) atTop (𝓝 (p.coeff k)) := by
  let f (x : ℂ) := ∑ i ∈ Finset.range (k+1), p.coeff i * x^(k-i)
  have : Continuous f := by unfold f; fun_prop
  have eq : f 0 = p.coeff k := by
    unfold f
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp
    intro i hi
    rw [zero_pow (by have := Finset.mem_range.mp hi; omega), mul_zero]
  rw [← eq]
  refine ((this.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_div]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [inv_pow, pow_sub₀ _ this (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
    mul_inv_rev, inv_inv, ← mul_assoc, div_eq_mul_inv]

section Poly

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem Poly.slice {f : ℂ × E → ℂ} (hf : Poly f) (x : E) :
    Poly (fun z => f (z,x)) := by
  simpa [Prod.mk_add_mk] using hf.comp
    ((PolyMap.linear (LinearMap.inl ℂ ℂ E)).add (.const (0,x)))



theorem Poly.env {f : ℂ × E → ℂ} (hf : Poly f) :
    (∀ k, Poly (fun x => (pathPoly (fun z => f (z,x))).coeff k)) ∧
    ∃ k, ∀ x, (pathPoly (fun z => f (z,x))).natDegree ≤ k := by
  induction hf with
  | const c =>
    exact ⟨fun _ => .const _, _, fun _ => le_rfl⟩
  | linear l =>
    let m := l.comp (LinearMap.inr ℂ ℂ E)
    have e (x : E) : pathPoly (fun z => l (z,x)) = X * C (l (1,0)) + C (m x) :=
      pathPoly_eq fun z => by
        rw [eval_add, eval_mul, eval_X, eval_C, eval_C, ← smul_eq_mul, ← map_smul]
        change l _ + l (0,x) = _
        rw [← map_add]
        congr 1
        ext <;> simp
    simp only [e]
    refine ⟨fun k => ?_, 1, fun _ => by compute_degree!⟩
    simp only [coeff_add]
    refine .add (.const _) ?_
    cases k with
    | zero => simpa using Poly.linear m
    | succ k => simpa using Poly.const (E := E) 0
  | add hf hg ih ik =>
    obtain ⟨p,k,a⟩ := ih
    obtain ⟨q,l,b⟩ := ik
    simp only [(hf.slice _).path_add (hg.slice _), coeff_add]
    exact ⟨fun n => (p n).add (q n), max k l, fun x =>
      (natDegree_add_le ..).trans (max_le_max (a x) (b x))⟩
  | mul hf hg ih ik =>
    obtain ⟨p,k,a⟩ := ih
    obtain ⟨q,l,b⟩ := ik
    simp only [(hf.slice _).path_mul (hg.slice _), coeff_mul]
    exact ⟨fun _ => .sum (fun _ _ => (p _).mul (q _)), k+l, fun x =>
      (natDegree_mul_le).trans (Nat.add_le_add (a x) (b x))⟩

end Poly

variable {p : ℂ → Matrix d d ℂ → ℂ}

/-- The one-sided growth hypotheses. -/
structure LowerGrowth (p : ℂ → Matrix d d ℂ → ℂ) : Prop where
  poly : Poly (fun (z,W) => p z W)
  rect : ∀ z, Rect (p z)
  lower : ∀ W : Width d, W.Nonneg → ∃ c, ∀ᶠ n : ℕ in atTop, c ≤ p n W.mat

namespace LowerGrowth

theorem slice (hp : LowerGrowth p) (W : Matrix d d ℂ) :
    Poly (fun z => p z W) := hp.poly.slice W

variable {k : ℕ}

theorem coeff (hp : LowerGrowth p) (k : ℕ) :
    Rect (fun W => (pathPoly (fun z => p z W)).coeff k) where
  poly := hp.poly.env.1 k
  aff W x y t := by
    let q W := pathPoly (fun z => p z W)
    have e : q (W + t • dir x y) = q W + C t * (q (W + dir x y) - q W) := by
      refine pathPoly_eq fun z => ?_
      simp only [eval_add, q, (hp.slice _).path, eval_mul, eval_C, eval_sub]
      rw [(hp.rect z).aff W x y t]
    unfold q at e
    rw [e, coeff_add, coeff_C_mul, coeff_sub]

theorem state (hp : LowerGrowth p) (hk : 0 < k)
    (h : ∀ W, (pathPoly (fun z => p z W)).natDegree ≤ k) :
    ConeState (fun W => (pathPoly (fun z => p z W)).coeff k) where
  toRect := hp.coeff k
  nonneg := by
    intro W hw
    obtain ⟨c,hc⟩ := hp.lower W hw
    have u : Tendsto (fun n : ℕ => c / (n : ℂ)^k) atTop (𝓝 0) := by
      simpa [hk.ne', div_eq_mul_inv, inv_pow] using
        (tendsto_inv_atTop_nhds_zero_nat.pow k).const_mul c
    refine le_of_tendsto_of_tendsto u (tendsto_coeff_top (h W.mat)) ?_
    filter_upwards [hc] with n hn
    rw [(hp.slice _).path, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hn (inv_nonneg_of_nonneg (by positivity))

theorem growth [Fintype d] (hp : LowerGrowth p) {I : Width d} (hi : I.Positive)
    (h : ∀ᶠ q : ℚ in atTop, (pathPoly (fun z => p z (q • I).mat)).natDegree ≤ k) :
    ∀ W, (pathPoly (fun z => p z W)).natDegree ≤ k := by
  have e : ∃ n, ∀ W, (pathPoly (fun z => p z W)).natDegree ≤ n := hp.poly.env.2
  classical
  let n := Nat.find e
  have b : ∀ W, (pathPoly (fun z => p z W)).natDegree ≤ n := Nat.find_spec e
  suffices n ≤ k from fun W => (b W).trans this
  by_contra! hn
  have f := (hp.state (by omega : 0 < n) b).zero_of_ray hi
    (h.mono fun q hq => coeff_eq_zero_of_natDegree_lt (hq.trans_lt hn))
  apply Nat.find_min e (by omega : n - 1 < n)
  intro W
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  obtain rfl | hl := eq_or_lt_of_le (by omega : n ≤ m)
  · exact congrFun f W
  · exact coeff_eq_zero_of_natDegree_lt ((b W).trans_lt hl)

end LowerGrowth

namespace ConeState

/-- Also lower growth when scaling all entries linearly. -/
theorem radial (hp : ConeState P) : LowerGrowth (fun z W => P (z • W)) where
  poly := hp.poly.comp (.smul (.linear (LinearMap.fst ℂ ℂ (Matrix d d ℂ)))
    (.linear (LinearMap.snd ℂ ℂ (Matrix d d ℂ))))
  rect z := {
    poly := hp.poly.comp (.smul (.const _) .id)
    aff W x y t := by
      simp only [smul_add, smul_smul]
      rw [hp.aff, hp.aff _ _ _ z]
      ring
  }
  lower W h := ⟨0, Eventually.of_forall (fun n => by
    rw [← Rat.cast_natCast (α := ℂ) n, ← Width.mat_smul]
    exact hp.nonneg (h.smul (by positivity)))⟩

variable [Fintype d]

/-- A cone state has degree at most k if this holds on one positive definite ray. -/
theorem radial_growth (hp : ConeState P) {I : Width d} (hi : I.Positive) {k : ℕ}
    (h : (pathPoly (fun z => P (z • I.mat))).natDegree ≤ k) :
    ∀ W, (pathPoly (fun z => P (z • W))).natDegree ≤ k := by
  apply hp.radial.growth hi
  apply Eventually.of_forall
  intro q
  let p := pathPoly (fun z => P (z • I.mat))
  rw [pathPoly_eq (p := p.comp (X * C (q:ℂ))) (fun z => by
    unfold p
    rw [eval_comp, (hp.radial.slice _).path, eval_mul, eval_X, eval_C, Width.mat_smul,
      smul_smul])]
  calc
    _ ≤ _ := natDegree_comp_le
    _ ≤ k * 1 := Nat.mul_le_mul h (by compute_degree!)
    _ = k := mul_one _

end ConeState



section Expansion

theorem Poly.quadratic {f : ℂ → ℂ} (hf : Poly f)
    (h : (pathPoly f).natDegree ≤ 2) (t : ℂ) :
    f t = f 0 + t * (pathPoly f).coeff 1 + t^2 * (pathPoly f).coeff 2 := by
  rw [← hf.path, ← hf.path, ← coeff_zero_eq_eval_zero, eval_eq_sum_range' (Nat.lt_succ_of_le h)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

theorem Poly.affine {f : ℂ → ℂ} (hf : Poly f)
    (h : (pathPoly f).natDegree ≤ 1) (t : ℂ) :
    f t = f 0 + t * (pathPoly f).coeff 1 := by
  rw [hf.quadratic (by omega), coeff_eq_zero_of_natDegree_lt (show (pathPoly f).natDegree < 2 by omega)]
  ring

theorem Poly.constant_of_degree {f : ℂ → ℂ} (hf : Poly f)
    (h : (pathPoly f).natDegree ≤ 0) (t : ℂ) : f t = f 0 := by
  rw [hf.affine (by omega), coeff_eq_zero_of_natDegree_lt (show (pathPoly f).natDegree < 1 by omega)]
  ring

theorem pathPoly_affine {f : ℂ → ℂ} {a b : ℂ} (h : ∀ z, f z = a + z*b) :
    (pathPoly f).natDegree ≤ 1 := by
  rw [pathPoly_eq (p := C a + X * C b) (by intro; simp [h]; ring)]
  compute_degree!

theorem pathPoly_quadratic {f : ℂ → ℂ} {a b c : ℂ}
    (h : ∀ z, f z = a + z*b + z^2*c) : (pathPoly f).natDegree ≤ 2 := by
  rw [pathPoly_eq (p := C a + X * C b + X^2 * C c) (by intro; simp [h]; ring)]
  compute_degree!

theorem Poly.affine_expansion (hp : Poly P) {W : Matrix d d ℂ}
    (h : (pathPoly (fun z => P (z • W))).natDegree ≤ 1) :
    P W = P 0 + hp.diff 0 W := by
  rw [Poly.diff_apply]
  simpa [rayCoeff] using (hp.line 0 W).affine (by simpa using h) 1

theorem Poly.quadratic_expansion (hp : Poly P) {W : Matrix d d ℂ}
    (h : (pathPoly (fun z => P (z • W))).natDegree ≤ 2) :
    P W = P 0 + hp.diff 0 W + hp.hess 0 W W / 2 := by
  rw [Poly.diff_apply, Poly.hess_apply, hp.rayHess_diag, mul_div_cancel_left₀ _ (by norm_num)]
  simpa [rayCoeff] using (hp.line 0 W).quadratic (by simpa using h) 1

end Expansion
end OAI.NumberTheory.Langlands.ED
