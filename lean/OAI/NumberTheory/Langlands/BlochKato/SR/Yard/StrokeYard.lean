module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Yard

/-!
# Stroke in yard

For small Y, pulse through
`Q = [I,Y; Yᴴ,I]`, halfway to Q⁻¹, gives
touch vector `[I,0;0,0] + [-YYᴴ,-Y;-Yᴴ,YᴴY]/2`.
This follows by differentiating the midpoint equation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Yard

open Probability.Langlands

open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius Topology
open Filter _root_.Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

lemma lyapunov {Q A B : Mat} (h : ‖(1:Mat)-Q‖ < 1)
    (e : A*Q+Q*A = B*Q+Q*B) : A = B := by
  let D := A-B
  have z : (2 : ℝ) • D = D*(1-Q) + (1-Q)*D := by
    rw [two_smul]
    simp only [D, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    linear_combination (norm := abel) e
  have t := (norm_add_le (D*(1-Q)) ((1-Q)*D)).trans
    (add_le_add (norm_mul_le ..) (norm_mul_le ..))
  rw [← z, norm_smul, Real.norm_of_nonneg (by norm_num)] at t
  by_contra e
  nlinarith [show 0 < ‖D‖ from norm_pos_iff.mpr (sub_ne_zero.mpr e)]

def X (Y : Mat) : YardMat ι := fromBlocks 1 Y Yᴴ 1
def cost (Y : Mat) : YardMat ι := fromBlocks (1-Y*Yᴴ) 0 0 0
def V (Y : Mat) : YardMat ι :=
  fromBlocks (1+1-Y*Yᴴ) (-Y) (-Yᴴ) (Yᴴ*Y)

lemma calcX (Y : Mat) : V Y * X Y + X Y * V Y = (4 : ℝ) • cost Y := by
  simp only [V, X, cost, fromBlocks_multiply, fromBlocks_add, fromBlocks_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  congr 1 <;> module

lemma charge {Q : Cov.Point (ι ⊕ ι)} {Y : Mat} (h : Q.val = X Y) :
    finCol ι * ((finCol ι)ᴴ * Q.val⁻¹ * finCol ι)⁻¹ * (finCol ι)ᴴ = cost Y := by
  have e : finCol ι * (1-Y*Yᴴ) = Q.val * fromRows 1 (-Yᴴ) := by
    simp [h, X, finCol, fromRows_mul, fromBlocks_mul_fromRows, sub_eq_add_neg]
  have f : ((finCol ι)ᴴ * Q.val⁻¹ * finCol ι)⁻¹ = (1-Y*Yᴴ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc Q.val⁻¹,
      nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit), Matrix.one_mul]
    simp [finCol, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  rw [f, finCol, fromRows_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols]
  simp [cost]

lemma stroke (Y : Mat) (Q : Cov.Point (ι ⊕ ι)) (h : Q.val = X Y) (s : ‖1-X Y‖ < 1) :
    V Y ∈ touch ι := by
  let f t := Cov.cold Q (finCol ι) (2*t)
  let g t := Cov.mid Q⁻¹ (f t)
  have a : Yard 0 f := pulse _ (by fun_prop)
  have b : Yard 0 g := (const _).mid a
  have e : g 0 = 1 := by
    unfold g f
    symm
    rw [Cov.eq_mid_iff, ← Cov.Point.val_inv]
    simp
  have d : HasDerivAt (fun t => (f t).val) ((4 : ℝ) • cost Y) 0 := by
    have r : HasDerivAt (fun t => Real.exp (2 * (2 * t)) - 1) 4 0 := by
      have r := (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_mul 2).exp
      norm_num at r
      exact r.sub_const 1
    simp only [f, Cov.cold_formula _ _ rank_finCol, charge h]
    exact (r.smul_const _).const_add _
  have dg := (b.smooth.differentiableAt one_ne_zero).hasDerivAt
  have m := mid_equation (p := fun _ => Q⁻¹) e (hasDerivAt_const ..) d dg
  rw [add_zero, inv_inv, h] at m
  rw [lyapunov s ((calcX Y).trans m.symm)]
  exact single b e dg

lemma near : ∀ᶠ Y : Mat in 𝓝 0, V Y ∈ touch ι := by
  let x (Y : Mat) : Herm (ι ⊕ ι) :=
    .mk (X Y) (.fromBlocks Matrix.isHermitian_one rfl Matrix.isHermitian_one)
  have e : X (0 : Mat) = 1 := by simp [X, fromBlocks_one]
  have c : Continuous (X (ι := ι)) := by unfold X; fun_prop
  have c' : Tendsto x (𝓝 0) (𝓝 (1:Cov.Point _).herm) := by
    rw [← show x 0 = (1:Cov.Point _).herm from Herm.ext e]
    have cx : Continuous x := continuous_induced_rng.mpr c
    exact cx.tendsto 0
  have k : ‖1-X (0 : Mat)‖ < 1 := by simp [e]
  filter_upwards [c'.eventually (Cov.eventually_expH_logH _),
    ((continuous_const.sub c).norm.tendsto 0).eventually (gt_mem_nhds k)] with Y h s
  exact stroke Y (Cov.exp (Cov.logH (x Y))) (congrArg Herm.val h) s

lemma split (Y : Mat) :
    fromBlocks 1 0 0 0 ∈ touch ι ∧
    fromBlocks 0 Y Yᴴ 0 ∈ touch ι ∧
    fromBlocks (-(Y*Yᴴ)) 0 0 (Yᴴ*Y) ∈ touch ι := by
  let A : YardMat ι := fromBlocks 1 0 0 0
  let B : YardMat ι := fromBlocks 0 Y Yᴴ 0
  let C : YardMat ι := fromBlocks (-(Y*Yᴴ)) 0 0 (Yᴴ*Y)
  have e (t : ℝ) : V (t • Y) = (2 : ℝ) • A - t • B + (t*t) • C := by
    simp [V, A, B, C, fromBlocks_add, fromBlocks_neg, fromBlocks_smul,
      sub_eq_add_neg, mul_smul, two_smul]
  have l : ∀ᶠ t : ℝ in 𝓝 0, V (t • Y) ∈ touch ι :=
    (show Tendsto (fun t : ℝ => t • Y) (𝓝 0) (𝓝 0) by
      simpa using (tendsto_id (x := 𝓝 (0:ℝ))).smul_const Y).eventually near
  obtain ⟨t,ht,p,m⟩ : ∃ t : ℝ, 0 < t ∧ V (t • Y) ∈ touch ι ∧ V (-t • Y) ∈ touch ι := by
    have u : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    exact ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).and
      ((l.and (u.eventually l)).filter_mono nhdsWithin_le_nhds)).exists
  change A ∈ touch ι ∧ B ∈ touch ι ∧ C ∈ touch ι
  have z : (2 : ℝ) • A ∈ touch ι := by
    have := l.self_of_nhds
    rwa [e, mul_zero, zero_smul, zero_smul, add_zero, sub_zero] at this
  have b : (2*t) • B ∈ touch ι := by
    rw [show (2*t) • B = V (-t • Y) - V (t • Y) by rw [e,e]; module]
    exact (touch ι).sub_mem m p
  have c : (2*t^2) • C ∈ touch ι := by
    rw [show (2*t^2) • C = V (-t • Y) + V (t • Y) - ((2 : ℝ) • A + (2 : ℝ) • A) by rw [e,e]; module]
    exact (touch ι).sub_mem ((touch ι).add_mem m p) ((touch ι).add_mem z z)
  exact ⟨((touch ι).smul_mem_iff (by norm_num)).mp z,
    ((touch ι).smul_mem_iff (by positivity)).mp b,
    ((touch ι).smul_mem_iff (by positivity)).mp c⟩

def ul : Mat →ₗ[ℝ] YardMat ι where
  toFun A := fromBlocks A 0 0 0
  map_add' := by intros; simp [fromBlocks_add]
  map_smul' := by intros; simp [fromBlocks_smul]

def lr : Mat →ₗ[ℝ] YardMat ι where
  toFun A := fromBlocks 0 0 0 A
  map_add' := by intros; simp [fromBlocks_add]
  map_smul' := by intros; simp [fromBlocks_smul]

lemma route (A : Mat) :
    lr (Aᴴ * A) - ul (A * Aᴴ) ∈ touch ι := by
  simpa [lr,ul,sub_eq_add_neg, fromBlocks_add, fromBlocks_neg] using (split A).2.2

variable [Nonempty ι]

lemma row (M : Mat) (j : ι) :
    lr (Mᴴ * Matrix.single j j 1 * M) ∈ touch ι := by
  obtain ⟨c,e⟩ : ∃ c : ℝ, (M*Mᴴ) j j = c :=
    Complex.conj_eq_iff_real.mp ((Matrix.isHermitian_mul_conjTranspose_self M).apply j j)
  let P := lr (Mᴴ * Matrix.single j j 1 * M)
  have step (i : ι) : P - c • ul (Matrix.single i i 1) ∈ touch ι := by
    have h := route (Matrix.single i j 1 * M)
    rw [conjTranspose_mul, conjTranspose_single, star_one] at h
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Mᴴ, single_mul_single_same, one_mul,
      ← Matrix.mul_assoc (_ * M), Matrix.mul_assoc _ M, single_mul_mul_single, one_mul, mul_one, e] at h
    rwa [← map_smul, Matrix.smul_single, Complex.real_smul, mul_one]
  have s := (touch ι).sum_mem (t := Finset.univ) fun i _ => step i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum,
    ← map_sum, sum_single_one] at s
  apply ((touch ι).smul_mem_iff (s := (Fintype.card ι : ℝ)) (by positivity)).mp
  rw [Nat.cast_smul_eq_nsmul, ← sub_add_cancel ((Fintype.card ι) • P) (c • ul 1)]
  exact (touch ι).add_mem s ((touch ι).smul_mem _ (split 0).1)

lemma squares (M : Mat) :
    ul (Mᴴ * M) ∈ touch ι ∧ lr (Mᴴ * M) ∈ touch ι := by
  have r (N : Mat) : lr (Nᴴ * N) ∈ touch ι := by
    have s := (touch ι).sum_mem (t := Finset.univ) fun i _ => row N i
    rwa [← map_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_single_one, Matrix.mul_one] at s
  exact ⟨by simpa using (touch ι).sub_mem (r Mᴴ) (route Mᴴ), r M⟩

omit [Nonempty ι] in
lemma herm (L : Mat →ₗ[ℝ] YardMat ι) (h : ∀ M, L (Mᴴ*M) ∈ touch ι)
    {A} (ha : IsHermitian A) : L A ∈ touch ι := by
  have p := (touch ι).sub_mem ((touch ι).sub_mem (h (A+1)) (h A)) (h 1)
  have e : (A+1)ᴴ*(A+1) - Aᴴ*A - 1ᴴ*1 = (2:ℝ) • A := by
    simp only [conjTranspose_add, ha.eq, conjTranspose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, two_smul]
    abel
  rwa [← map_sub, ← map_sub, e, map_smul, (touch ι).smul_mem_iff (by norm_num)] at p

lemma span_all (H : Herm (ι ⊕ ι)) : H.val ∈ touch ι := by
  have a : IsHermitian H.val.toBlocks₁₁ := H.isHermitian.submatrix Sum.inl
  have b : IsHermitian H.val.toBlocks₂₂ := H.isHermitian.submatrix Sum.inr
  have c : (H.val.toBlocks₁₂)ᴴ = H.val.toBlocks₂₁ :=
    Matrix.ext fun i j => H.isHermitian.apply (.inr i) (.inl j)
  have l := herm ul (fun M => (squares M).1) a
  have r := herm lr (fun M => (squares M).2) b
  simpa [lr,ul,fromBlocks_add,c,fromBlocks_toBlocks] using
    (touch ι).add_mem ((touch ι).add_mem l r) (split H.val.toBlocks₁₂).2.1

public theorem available {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → Cov.Point (ι ⊕ ι)}
    (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x) : Yard x f :=
  reach span_all hf

end OAI.NumberTheory.Langlands.BlochKato.SR.Yard
