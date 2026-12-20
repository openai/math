module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.QSpace
public import OAI.NumberTheory.BSD.RADCOM.QMat.Analysis
public import OAI.NumberTheory.BSD.RADCOM.ST.QScalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12.Axes
open scoped Quaternion RealInnerProductSpace
variable {a : ℕ} {L : QSpace}
variable (I : QCol (Fin a) →ₗᵢ[ℝ] L)

/-- Averaging right translates against the left action. -/
def center : QCol (Fin a) →ₗ[ℝ] L where
  toFun v := ∑ i, star (qb i) • I (v * QMat.scalar (qb i))
  map_add' := by simp [QMat.add_mul, Finset.sum_add_distrib]
  map_smul' := by simp [QMat.smul_mul, smul_comm (_ : ℍ) (_ : ℝ), Finset.smul_sum]

lemma center_apply (v) :
    center I v = ∑ i, star (qb i) • I (v * QMat.scalar (qb i)) := rfl

lemma center_smul_qb (j) (v) :
    qb j • center I v = ∑ i, star (qb i) • I (v * QMat.scalar (qb i * qb j)) := by
  rw [center_apply, Finset.smul_sum]
  simp_rw [smul_smul]
  fin_cases j <;> simp [Fin.sum_univ_four] <;> abel

/-- On central vectors left multiplication is realized by right multiplication. -/
lemma center_smul (q : ℍ) (v) :
    q • center I v = ∑ i, star (qb i) • I (v * QMat.scalar (qb i) * QMat.scalar q) := by
  have h : q ∈ Submodule.span ℝ (Set.range qb) := by
    rw [show Submodule.span ℝ (Set.range qb) = ⊤ by simpa using qb.toBasis.span_eq]
    simp
  induction h using Submodule.span_induction with
  | mem q h =>
    obtain ⟨j,rfl⟩ := h
    simpa only [QMat.scalar_mul, QMat.mul_assoc] using center_smul_qb I j v
  | zero => simp
  | add q r _ _ hq hr => simp [add_smul, QMat.mul_add, Finset.sum_add_distrib, hq, hr]
  | smul t q _ hq =>
    simp [smul_assoc, hq, Finset.smul_sum, QMat.mul_smul, smul_comm (_ : ℍ) (_ : ℝ)]

/-- Reconstruction from four central averages. -/
lemma reconstruct (v) :
    ∑ i, qb i • center I (v * QMat.scalar (star (qb i))) = (4 : ℝ) • I v := by
  simp_rw [center_apply, Finset.smul_sum, smul_smul, QMat.mul_assoc, ← QMat.scalar_mul]
  rw [show (4 : ℝ) = 1+1+1+1 by norm_num, add_smul, add_smul, add_smul, one_smul]
  simp [Fin.sum_univ_four]
  abel

def Adjoint : Prop :=
  ∀ v w q, L.H (I (v * QMat.scalar q)) (I w) = L.H (I v) (I (w * QMat.scalar (star q)))

private lemma real_of_central (p : ℍ) (h : ∀ q, q * p = p * q) : p = ↑p.re := by
  obtain ⟨hj,hk⟩ := (qi_mul_comm_iff p).mp (h qi)
  have hi := congrArg (fun p : ℍ => p.imK) (h qj)
  simp at hi
  have hi : p.imI = 0 := by linarith
  ext <;> simp [hi,hj,hk]

lemma H_center (h : Adjoint I) (v w) :
    L.H (center I v) (center I w) = ↑⟪center I v, center I w⟫ := by
  rw [← L.H_re]
  apply real_of_central
  intro q
  rw [← L.H_smul, ← star_star q, ← L.H_smul_right, star_star]
  rw [center_smul, center_smul, center_apply, center_apply]
  simp_rw [L.H_sum, L.H_sum_right, L.H_smul, L.H_smul_right]
  simp_rw [h _ _ q]

lemma finrank_center :
    a ≤ Module.finrank ℝ (center I).range := by
  let f : QCol (Fin a) →ₗ[ℝ] Fin 4 → (center I).range := {
    toFun := fun v i => (center I).rangeRestrict (v * QMat.scalar (star (qb i)))
    map_add' := fun v w => funext fun i => by simp [QMat.add_mul]
    map_smul' := fun t v => funext fun i => by simp [QMat.smul_mul] }
  have hf : Function.Injective f := by
    intro v w h
    apply I.injective
    apply smul_right_injective L (by norm_num : (4:ℝ) ≠ 0)
    dsimp only
    rw [← reconstruct, ← reconstruct]
    apply Finset.sum_congr rfl
    exact fun i _ => congrArg (fun x : (center I).range => qb i • x.val) (congrFun h i)
  have hh := f.finrank_le_finrank_of_injective hf
  rw [QMat.finrank, Module.finrank_pi_fintype] at hh
  simpa using hh

def Ortho (o : Fin a → L) : Prop :=
  ∀ i j, L.H (o i) (o j) = if i = j then 1 else 0

theorem central_frame (h : Adjoint I) :
    ∃ o : Fin a → L, Ortho o ∧ ∀ i, o i ∈ (center I).range := by
  let b := stdOrthonormalBasis ℝ (center I).range
  let e := Fin.castLEEmb (finrank_center I)
  refine ⟨fun i => (b (e i)).val, ?_, fun _ => Subtype.property _⟩
  intro i j
  rw [show L.H _ _ = ↑⟪b (e i), b (e j)⟫ from ?_, orthonormal_iff_ite.mp b.orthonormal]
  · simp [e.injective.eq_iff, apply_ite]
  · obtain ⟨v, hv⟩ := (b (e i)).property
    obtain ⟨w, hw⟩ := (b (e j)).property
    simpa only [hv,hw] using! H_center I h v w

variable {Z : Type*} {s : Z → ℍ} {J : Type*} [Fintype J] {v : J → QCol (Fin a)}

/-- Invariance for basis vectors under unit phases implies adjunction for all. -/
theorem adjoint_of_invariance
    (hv : Function.Surjective fun x : J → ℝ => ∑ i, x i • v i)
    (hs : ∀ q, ∃ n, ∃ z : Fin n → Z, (∀ i, ‖s (z i)‖ = 1) ∧ ∑ i, s (z i) = q)
    (h : ∀ i j z, ‖s z‖ = 1 →
      L.H (I (v i * QMat.scalar (s z))) (I (v j * QMat.scalar (s z))) =
        L.H (I (v i)) (I (v j))) : Adjoint I := by
  intro x y q
  have hz (z) (e : ‖s z‖ = 1) :
      L.H (I (x * QMat.scalar (s z))) (I y) =
        L.H (I x) (I (y * QMat.scalar (star (s z)))) := by
    have hc (x w) : L.H (I (x * QMat.scalar (s z))) (I (w * QMat.scalar (s z))) =
        L.H (I x) (I w) := by
      obtain ⟨u,rfl⟩ := hv x
      obtain ⟨u',rfl⟩ := hv w
      simp [QMat.sum_mul, QMat.smul_mul, L.H_sum, L.H_sum_right, h _ _ z e]
    rw [← hc x]
    simp [QMat.mul_assoc, ← QMat.scalar_mul, Quaternion.star_mul_self,
      Quaternion.normSq_eq_norm_mul_self, e]
  obtain ⟨n,z,ez,rfl⟩ := hs q
  simp only [star_sum, ← QMat.scalarₗᵢ_apply, map_sum, QMat.mul_sum, L.H_sum, L.H_sum_right]
  exact Finset.sum_congr rfl (fun i _ => hz _ (ez i))

/-- Suppose a class of realizable vectors depending on z is closed under zero
and addition. If all right phase rotations of basis vectors are realizable
after left basis units and right coefficients, then in particular central
vectors are realizable after left phase and then any left coefficient. -/
theorem realize
    (s : Z → ℍ)
    (hv : Function.Surjective fun x : J → ℝ => ∑ i, x i • v i)
    (R : AddSubmonoid (Z → L))
    (h : ∀ i j (q : ℍˣ), (fun z => qb i • I (v j * QMat.scalar (q.val * s z))) ∈ R)
    {o} (ho : o ∈ (center I).range) (p : ℍ) :
    (fun z => p • s z • o) ∈ R := by
  have hb (i) (w : QCol (Fin a)) : (fun z => qb i • I (w * QMat.scalar (s z))) ∈ R := by
    obtain ⟨x,rfl⟩ := hv w
    convert R.sum_mem (t := Finset.univ)
      (f := fun j z => qb i • I ((x j • v j) * QMat.scalar (s z))) ?_ using 1
    · funext z
      simp [QMat.sum_mul, Finset.smul_sum]
    intro j _
    by_cases hj : x j = 0
    · simp [hj]; exact R.zero_mem
    have hne : (↑(x j) : ℍ) ≠ 0 := fun e => hj (congrArg (fun q : ℍ => q.re) e)
    simpa only [Units.val_mk0, QMat.scalar_mul, ← QMat.mul_assoc, QMat.scalar_real,
      QMat.mul_smul, QMat.mul_one] using h i j (Units.mk0 _ hne)
  have hc (q : ℍ) (w : QCol (Fin a)) : (fun z => q • I (w * QMat.scalar (s z))) ∈ R := by
    rw [← qb.sum_repr q]
    convert R.sum_mem (t := Finset.univ)
      (fun i _ => hb i (qb.repr q i • w)) using 1
    funext z
    simp [Finset.sum_smul, smul_assoc, QMat.smul_mul, smul_comm (_ : ℍ) (_ : ℝ)]
  obtain ⟨w,rfl⟩ := ho
  convert R.sum_mem (t := Finset.univ)
    (fun i _ => hc (p * star (qb i)) (w * QMat.scalar (qb i))) using 1
  funext z
  simp [center_smul, Finset.smul_sum, mul_smul]

section Ortho
variable {o : Fin a → L}

def eval (o : Fin a → L) (v : Fin a → ℍ) : L :=
  ∑ i, v i • o i

lemma Ortho.eval_pair (ho : Ortho o) (x y) :
    L.H (eval o x) (eval o y) = ∑ i, x i * star (y i) := by
  simp_rw [eval,L.H_sum,L.H_sum_right,L.H_smul,L.H_smul_right,ho _ _]
  simp

lemma eval_single (j q) : eval o (Pi.single j q) = q • o j := by
  simp [eval, Pi.single_apply, ite_smul]

lemma Ortho.norm (ho : Ortho o) (j) : ‖o j‖ = 1 := by
  have h := L.H_re (o j) (o j)
  rw [ho, ite_eq_left rfl, real_inner_self_eq_norm_sq, Quaternion.re_one] at h
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (h.symm.trans (one_pow _).symm)

end Ortho

section Gram

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Embed a Euclidean space given matched Gram data including a basis. -/
theorem gram_embed (x : Z → E) (y : Z → F) (e : J → Z)
    (b : Function.Bijective fun t : J → ℝ => ∑ i, t i • x (e i))
    (g : ∀ i j, ⟪y i, y j⟫ = ⟪x i, x j⟫) :
    ∃ f : E →ₗᵢ[ℝ] F, ∀ i, f (x i) = y i := by
  let p₀ : (J → ℝ) →ₗ[ℝ] E := {
    toFun t := ∑ i, t i • x (e i)
    map_add' := by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by simp [mul_smul, Finset.smul_sum] }
  let p := LinearEquiv.ofBijective p₀ b
  let q : (J → ℝ) →ₗ[ℝ] F := {
    toFun t := ∑ i, t i • y (e i)
    map_add' := by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by simp [mul_smul, Finset.smul_sum] }
  let f := q.comp p.symm.toLinearMap
  have fp (t) : f (p t) = ∑ i, t i • y (e i) := congrArg q (p.symm_apply_apply t)
  have pt (t) : p t = ∑ i, t i • x (e i) := rfl
  have fy (v i) : ⟪f v, y i⟫ = ⟪v, x i⟫ := by
    obtain ⟨t,rfl⟩ := p.surjective v
    rw [fp,pt]
    simp_rw [sum_inner, real_inner_smul_left, g]
  have ff (v w) : ⟪f v, f w⟫ = ⟪v, w⟫ := by
    obtain ⟨t,rfl⟩ := p.surjective w
    rw [fp,pt]
    simp_rw [inner_sum, real_inner_smul_right, fy]
  refine ⟨LinearMap.isometryOfInner f ff, fun i => ?_⟩
  change f (x i) = y i
  rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, ff,
    ← real_inner_comm (y i) (f (x i)), fy, g]
  abel

end Gram

end OAI.NumberTheory.BSD.RADCOM.C12.Axes
