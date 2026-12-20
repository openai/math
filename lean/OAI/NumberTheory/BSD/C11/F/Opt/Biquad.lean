module

public import OAI.NumberTheory.BSD.C11.F.Double
public import OAI.NumberTheory.BSD.C11.F.ColProbe
public import OAI.NumberTheory.BSD.C11.D.Joint.Lattice
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C11.F.Frame2
import OAI.NumberTheory.BSD.C11.H.Dimension.Gram

set_option autoImplicit false
noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.C11

variable {ι : Type*}

/-! ## Gaussian interpolation -/

private def zipGauss : (ι ⊕ ι → ℤ) →+ (ι → ZI) where
  toFun x i := ⟨⟨x (.inl i), x (.inr i)⟩, ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩
  map_zero' := by ext; simp; rfl
  map_add' := by intros; ext; simp; rfl

private theorem zipGauss_surjective : Function.Surjective (zipGauss (ι := ι)) := by
  intro y
  choose a ha using fun i => (y i).property.1
  choose b hb using fun i => (y i).property.2
  refine ⟨Sum.elim a b, ?_⟩
  exact funext fun i => Subtype.ext <| Complex.ext (ha i).symm (hb i).symm

private def zipComplex : (ι ⊕ ι → ℝ) ≃ₗ[ℝ] (ι → ℂ) where
  toFun x i := ⟨x (.inl i), x (.inr i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := by funext; apply Complex.ext <;> simp
  invFun x := Sum.elim (fun i => (x i).re) (fun i => (x i).im)
  left_inv _ := by ext (_|_) <;> rfl
  right_inv _ := rfl

variable [Fintype ι]

public theorem gaussInduction {p : (ι → ℂ) → Prop} (x : ι → ℂ)
    (closed : IsClosed {x | p x})
    (int : ∀ y : ι → ZI, p (fun i => y i))
    (smul : ∀ c : ℝ, 0 < c → ∀ x, p x → p (c • x)) :
    p x := by
  obtain ⟨x, rfl⟩ := zipComplex.surjective x
  induction x using rvecInduction with
  | closed => exact closed.preimage zipComplex.toLinearMap.continuous_of_finiteDimensional
  | int y => exact int (zipGauss y)
  | smul c hc x ih => rw [map_smul]; exact smul c hc _ ih

public theorem ParLaw.exists_complexQuad {f : (ι → ZI) → ℝ} (hf : ParLaw f) :
    ∃ Q : QuadraticMap ℝ (ι → ℂ) ℝ, ∀ y : ι → ZI, Q (fun i => y i) = f y := by
  classical
  let g := fun x => f (zipGauss x)
  have hg : ParLaw g := by
    intro x y
    dsimp only [g]
    rw [map_add, map_sub]
    exact hf _ _
  refine ⟨(latticeGram g).mat.toQuadraticForm'.comp zipComplex.symm.toLinearMap, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := zipGauss_surjective y
  rw [QuadraticMap.comp_apply]
  change (latticeGram g).mat.toQuadraticForm' (zipComplex.symm (zipComplex (rvec x))) = g x
  rw [LinearEquiv.symm_apply_apply, ← hg.quad_latticeGram, Herm.quad_eq, star_trivial]
  exact Matrix.toBilin'_apply' _ _ _

public theorem gauss_ext {p q : QuadraticMap ℝ (ι → ℂ) ℝ}
    (h : ∀ y : ι → ZI, p (fun i => y i) = q (fun i => y i)) : p = q := by
  ext x
  induction x using gaussInduction with
  | closed =>
    exact isClosed_eq (continuous_const.quad_app continuous_id)
      (continuous_const.quad_app continuous_id)
  | int y => exact h y
  | smul c _ x ih => rw [p.map_smul, q.map_smul, ih]

private theorem exists_ext {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : (ι → ZI) → QuadraticMap ℝ E ℝ)
    (h : ∀ z, ParLaw fun u => f u z) :
    ∃ v : QuadraticMap ℝ E (QuadraticMap ℝ (ι → ℂ) ℝ),
      ∀ z (u : ι → ZI), v z (fun i => u i) = f u z := by
  choose q hq using fun z => (h z).exists_complexQuad
  have hp (x y : E) (u : ι → ZI) :
      QuadraticMap.polar q x y (fun i => u i) = QuadraticMap.polar (f u) x y := by
    simp only [QuadraticMap.polar, sub_apply, hq]
  refine ⟨.ofPolar q ?_ ?_ ?_, hq⟩
  · intro c x
    refine gauss_ext fun u => ?_
    rw [smul_apply, hq, hq, QuadraticMap.map_smul]
  · intro x z y
    refine gauss_ext fun u => ?_
    rw [add_apply, hp, hp, hp]
    exact (f u).polar_add_left ..
  · intro c x y
    refine gauss_ext fun u => ?_
    rw [smul_apply, hp, hp]
    exact (f u).polar_smul_left ..

/-! ## Positive quadratic kernels -/

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {Q : QuadraticMap ℝ E ℝ}

private theorem invariant (hp : ∀ x, 0 ≤ Q x)
    {x} (hx : Q x = 0) (y) : Q (x + y) = Q y := by
  rw [QuadraticMap.map_add Q, hx, zero_add]
  suffices QuadraticMap.polar Q x y = 0 by rw [this, add_zero]
  by_contra h
  let c := (-1 - Q y) / QuadraticMap.polar Q x y
  have h' := hp (c • x + y)
  rw [QuadraticMap.map_add Q, Q.map_smul, hx, smul_zero, zero_add, Q.polar_smul_left,
    smul_eq_mul, div_mul_cancel₀ _ h, add_sub_cancel] at h'
  exact not_le_of_gt (neg_neg_of_pos one_pos) h'

private theorem ckernel [Module ℂ E] [IsScalarTower ℝ ℂ E]
    (hp : ∀ x, 0 ≤ Q x) (hr : ∀ x, Q (Complex.I • x) = Q x)
    {x} (hx : Q x = 0) (c : ℂ) : Q (c • x) = 0 := by
  have H (r : ℝ) (y : E) : (r : ℂ) • y = r • y := IsScalarTower.algebraMap_smul ℂ r y
  rw [← Complex.re_add_im c, add_smul, mul_smul, H, H, invariant hp,
    Q.map_smul, hr, hx, smul_zero]
  rw [Q.map_smul, hx, smul_zero]

private theorem sum_kernel {α : Type*} (hp : ∀ x, 0 ≤ Q x)
    (x : α → E) (hx : ∀ i, Q (x i) = 0)
    (s : Finset α) : Q (∑ i ∈ s, x i) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Q.map_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, invariant hp (hx i), ih]
end

/-! ## Interpolation of score increments -/

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

private def qcolQuad (A : QHerm ι) : QuadraticMap ℝ (QCol ι) ℝ :=
  let B := LinearMap.mk₂ ℝ (fun x y : QCol ι => ⟪x, A.m * y⟫)
    (fun _ _ _ => inner_add_left ..)
    (fun _ _ _ => real_inner_smul_left ..)
    (by intros; rw [Matrix.mul_add, inner_add_right])
    (by intros; rw [Matrix.mul_smul, real_inner_smul_right]; rfl)
  LinearMap.BilinMap.toQuadraticMap B

private def probeQuad (A : QHerm ι) : QuadraticMap ℝ (ι → ℍ) ℝ :=
  (qcolQuad A).comp
    { toFun := QCol.ofFun
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem probe_right (A : QHerm ι) (z : ι → ℍ) (q : ℍ) (hq : ‖q‖ = 1) :
    A.eval (QCol.ofFun (fun i => z i * q)) = A.eval (QCol.ofFun z) := by
  rw [← QHerm.inner_rankOne, ← QHerm.inner_rankOne]
  apply congrArg
  ext i j : 2
  simp only [QHerm.rankOne_m, Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply,
    QCol.ofFun_apply, star_mul]
  rw [mul_assoc, ← mul_assoc q, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self, hq, mul_one, Quaternion.coe_one, one_mul]

variable [DecidableEq ι]

/-- Properties of theta degree increments, on Gaussian-integer channels. -/
public structure ScoreDelta (d : (ι → ZI) → QHerm ι) : Prop where
  par (p : QCol ι) : ParLaw fun u => (d u).eval p
  nonneg (p : QCol ι) (u) : 0 ≤ (d u).eval p
  rot (p : QCol ι) (u) :
    (d ((⟨Complex.I, I_mem_ZI⟩ : ZI) • u)).eval p = (d u).eval p
  transverse (p : QCol ι) (i : ι) (hz : p i () = 0) :
    (d (Pi.single i 1)).eval p = 0

public theorem ScoreDelta.interpolate {d : (ι → ZI) → QHerm ι} (hd : ScoreDelta d) :
    ∃ v : Score ι, IsScore v ∧
      ∀ z (u : ι → ZI), v z (fun i => u i) = (d u).eval (QCol.ofFun z) := by
  obtain ⟨v, hv⟩ := exists_ext (fun u => probeQuad (d u)) fun z => hd.par (QCol.ofFun z)
  change ∀ z (u : ι → ZI), v z (fun i => u i) = (d u).eval (QCol.ofFun z) at hv
  refine ⟨v, ?_, hv⟩
  have hp (z x) : 0 ≤ v z x := by
    induction x using gaussInduction with
    | closed => exact isClosed_le continuous_const (continuous_const.quad_app continuous_id)
    | int u => rw [hv]; exact hd.nonneg ..
    | smul c _ x ih =>
      rw [QuadraticMap.map_smul]
      exact mul_nonneg (mul_self_nonneg _) ih
  have hr (z x) : v z (Complex.I • x) = v z x := by
    induction x using gaussInduction with
    | closed =>
      exact isClosed_eq
        (continuous_const.quad_app (continuous_id.const_smul Complex.I))
        (continuous_const.quad_app continuous_id)
    | int u =>
      rw [hv]
      exact (hv z ((⟨Complex.I, I_mem_ZI⟩ : ZI) • u)).trans (hd.rot ..)
    | smul c _ x ih =>
      rw [smul_comm, QuadraticMap.map_smul, QuadraticMap.map_smul, ih]
  refine ⟨hp, hr, ?_, ?_⟩
  · intro q hq z
    have e : v (fun i => z i * q) = v z := by
      apply gauss_ext
      intro u
      rw [hv, hv]
      exact probe_right _ _ _ hq
    intro x
    rw [e]
  · intro i z hz x hx
    have he : x = x i • (fun j => ((Pi.single i 1 : ι → ZI) j : ℂ)) := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, hx j hj]
    rw [he]
    apply ckernel (hp z) (hr z)
    rw [hv]
    exact hd.transverse _ _ hz

/-! ## Two columns: factoring through the pure probe direction -/

private def doubleProbe : (ι → ℍ) →ₗ[ℝ] (ι × Fin 2 → ℍ) where
  toFun z i := z i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def injLeft : (ι → ℂ) →ₗ[ℝ] (ι × Fin 2 → ℂ) where
  toFun u i := if i.2 = 0 then u i.1 else 0
  map_add' := by
    intros
    funext i
    simp only [Pi.add_apply]
    split
    · rfl
    · rw [add_zero]
  map_smul' := by
    intros
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split
    · rfl
    · rw [smul_zero]

private def halfScore (v : Score (ι × Fin 2)) : Score ι :=
  let L : QuadraticMap ℝ (ι × Fin 2 → ℂ) ℝ →ₗ[ℝ] QuadraticMap ℝ (ι → ℂ) ℝ :=
    { toFun := fun q => q.comp injLeft
      map_add' := fun _ _ => QuadraticMap.ext fun _ => rfl
      map_smul' := fun _ _ => QuadraticMap.ext fun _ => rfl }
  L.compQuadraticMap (v.comp doubleProbe)

omit [Fintype ι] [DecidableEq ι] in
private theorem ok_halfScore {v : Score (ι × Fin 2)} (hv : IsScore v) :
    IsScore (halfScore v) where
  nonneg z u := hv.nonneg (doubleProbe z) (injLeft u)
  right q hq z u := hv.right q hq (doubleProbe z) (injLeft u)
  rot z u := by
    have e : injLeft (Complex.I • u) = Complex.I • injLeft u := by
      funext j
      by_cases h : j.2 = 0 <;> simp [injLeft, h]
    change v (doubleProbe z) (injLeft (Complex.I • u)) = v (doubleProbe z) (injLeft u)
    rw [e, hv.rot]
  transverse i z hz u hu := hv.transverse (i, 0) (doubleProbe z) hz (injLeft u) (by
    rintro ⟨j, k⟩ h
    change (if k = 0 then u j else 0) = 0
    split
    · apply hu
      rintro rfl
      exact h (by congr 1)
    · rfl)

private def diffVec (i : ι) : ι × Fin 2 → ZI :=
  colZI ![-1, 1] (Pi.single i 1)

private theorem decomposition (x : Fin 2 → ℝ) (u : ι × Fin 2 → ZI) :
    (fun p => x p.2 • (u p : ℂ)) =
      ∑ i, (x 1 • (u (i,1) : ℂ)) • (fun p => (diffVec i p : ℂ)) +
        injLeft (alongR x u) := by
  funext ⟨j, k⟩
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single j]
  · fin_cases k <;> simp [diffVec, colZI, injLeft, alongR, Fin.sum_univ_two]
  · intro i _ hij
    simp [diffVec, colZI, Ne.symm hij]
  · exact fun h => (h (Finset.mem_univ _)).elim

public theorem ScoreDelta.factor {d : (ι × Fin 2 → ZI) → QHerm (ι × Fin 2)}
    (hd : ScoreDelta d)
    (ht : ∀ (p : QCol (ι × Fin 2)) i, p (i,0) () = p (i,1) () →
      (d (colZI ![-1, 1] (Pi.single i 1))).eval p = 0) :
    ∃ v : Score ι, IsScore v ∧ ∀ (x : Fin 2 → ℝ) (z : ι → ℍ) (u : ι × Fin 2 → ZI),
      (d u).eval (colProbe x z) = v z (alongR x u) := by
  obtain ⟨v, hv, he⟩ := hd.interpolate
  refine ⟨halfScore v, ok_halfScore hv, ?_⟩
  intro x z u
  have h := hv.transfer (doubleProbe z) (fun p => x p.2) (fun p => u p)
  rw [he] at h
  refine h.trans ?_
  rw [decomposition]
  change _ = v (doubleProbe z) (injLeft (alongR x u))
  apply invariant (hv.nonneg _)
  apply sum_kernel (hv.nonneg _)
  intro i
  apply ckernel (hv.nonneg _) (hv.rot _)
  rw [he]
  exact ht _ _ rfl

/-! ## Tests used for splitting

To any probe add fixed 'noise' given by summing over the coordinate
vectors in the row-space, so the test is positive definite on its
column direction. Thus at large probes the noise is negligible.
-/

namespace Pad
@[expose] public section

variable (z : ι → ℍ)

/-- Padding list. -/
def padding : Option ι → ι → ℍ
  | none => z
  | some i => Pi.single i 1

/-- Padded column test. -/
def padded (x : Fin 2 → ℝ) : QHerm (ι × Fin 2) :=
  ∑ i, QHerm.rankOne (colProbe x (padding z i))

lemma inner_padded (x : Fin 2 → ℝ) (A : QHerm (ι × Fin 2)) :
    ⟪A, padded z x⟫ = ∑ i, A.eval (colProbe x (padding z i)) := by
  simp only [padded, inner_sum, QHerm.inner_rankOne]

/-- Padded signal. -/
def weighted : Double ι →+ (Score ι →ₗ[ℝ] ℝ) :=
  ∑ i, Score.test (padding z i)

lemma weighted_apply (L : Double ι) (v : Score ι) :
    weighted z L v = ∑ i, Score.test (padding z i) L v := by
  rw [weighted, AddMonoidHom.finsetSum_apply, LinearMap.sum_apply]

lemma weighted_of_nonneg {v : Score ι} (hv : IsScore v) (u : ι → ZI) :
    0 ≤ weighted z (.of u) v := by
  rw [weighted_apply]
  exact Finset.sum_nonneg fun i _ => by
    rw [Score.test_of_apply]
    exact mul_nonneg zero_le_two (hv.nonneg ..)

lemma weighted_separating (v : Score ι)
    (h : ∀ z u, weighted z (.of u) v = 0) :
    v = 0 := by
  refine QuadraticMap.ext fun z => gauss_ext fun u => ?_
  have e := (h z u).trans (h 0 u).symm
  simp only [weighted_apply, Score.test_of_apply, Fintype.sum_option, padding] at e
  rw [add_left_inj] at e
  rw [QuadraticMap.map_zero, zero_apply] at e
  exact mul_left_cancel₀ (two_ne_zero' ℝ) e

lemma padded_nonneg (x : Fin 2 → ℝ) : 0 ≤ padded z x :=
  Finset.sum_nonneg fun _ _ => QHerm.rankOne_nonneg _

lemma padded_slide (x y : Fin 2 → ℝ) {A : QHerm (ι × Fin 2)}
    (ha : A ≤ 0) (he : ⟪A, padded z y⟫ = 0) :
    ⟪A, padded z (x + y)⟫ = ⟪A, padded z x⟫ := by
  have hn (u) : A.eval u ≤ 0 := (ha u).trans_eq (QHerm.eval_zero u)
  rw [inner_padded] at he
  have hf := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hn _)).mp he
  rw [inner_padded, inner_padded, add_comm x]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_add, LinearMap.add_apply]
  have hp (u) : 0 ≤ (-qcolQuad A) u := neg_nonneg.mpr (hn u)
  exact neg_injective (invariant hp (neg_eq_zero.mpr (hf i hi)) _)

lemma padded_smul (c : ℝ) (x : Fin 2 → ℝ) :
    padded (c • z) x = c^2 • QHerm.rankOne (colProbe x z) + padded 0 x := by
  simp [padded, padding, Fintype.sum_option, QHerm.rankOne_smul]

private lemma padded_null (x : Fin 2 → ℝ) {p : QCol (ι × Fin 2)}
    (h : (padded z x).eval p = 0) (i : ι) :
    (colProbe x (Pi.single i 1))ᴴ * p = 0 := by
  rw [← QHerm.inner_rankOne, padded, sum_inner] at h
  simp only [QHerm.inner_rankOne, QHerm.eval_rankOne] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h' (some i) (Finset.mem_univ _)))

lemma padded_pd (f : Frame2) :
    (padded z f.x + padded z f.y).PD := by
  intro p hp
  rw [QHerm.eval_add]
  have hn (x) := QHerm.nonneg_iff.mp (padded_nonneg z x) p
  refine lt_of_le_of_ne (add_nonneg (hn _) (hn _)) fun he => hp ?_
  obtain ⟨hx, hy⟩ := (add_eq_zero_iff_of_nonneg (hn _) (hn _)).mp he.symm
  ext ⟨i,k⟩ _ : 1
  have hb : (colProbe (Pi.single k 1) (Pi.single i 1))ᴴ * p = 0 := by
    rw [← f.span_xy (Pi.single k 1)]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
      Matrix.smul_mul, padded_null z _ hx i, padded_null z _ hy i,
      smul_zero, add_zero]
  have := congrArg (fun M => M () ()) hb
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Pi.single_apply, apply_ite star] using this

end
end Pad
end OAI.NumberTheory.BSD.C11
