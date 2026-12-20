module

public import OAI.NumberTheory.BSD.C03.Lit.Matrix

/-! # Literal ranks -/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Classical Topology Kronecker

namespace OAI.NumberTheory.BSD.Lit

section Matrix

variable {m n m' n' o : Type*}
variable [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [Fintype o]
variable {k l : Type*} [Field k] [Field l]

theorem matrix_rank_factorization (A : Matrix m n k) :
    ∃ (P : Matrix m (Fin A.rank) k) (Q : Matrix (Fin A.rank) n k)
      (P' : Matrix (Fin A.rank) m k) (Q' : Matrix n (Fin A.rank) k),
      P * Q = A ∧ P' * P = 1 ∧ Q * Q' = 1 := by
  let T := A.toLin'
  let e : T.range ≃ₗ[k] (Fin A.rank → k) := (Module.finBasis k T.range).equivFun
  let p := T.range.subtype ∘ₗ e.symm.toLinearMap
  let q := e.toLinearMap ∘ₗ T.rangeRestrict
  have hpq : p ∘ₗ q = T := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (T.rangeRestrict x))).val = _
    rw [e.symm_apply_apply]
    rfl
  have hp : Function.Injective p := Subtype.val_injective.comp e.symm.injective
  have hq : Function.Surjective q := e.surjective.comp T.surjective_rangeRestrict
  obtain ⟨p',hp'⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hp)
  obtain ⟨q',hq'⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  refine ⟨Matrix.toLin'.symm p, Matrix.toLin'.symm q, Matrix.toLin'.symm p',
    Matrix.toLin'.symm q', ?_, ?_, ?_⟩
  all_goals
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · exact hpq
  · rw [hp', Matrix.toLin'_one]
  · rw [hq', Matrix.toLin'_one]

theorem matrix_rank_of_factorization [DecidableEq o] {A : Matrix m n k}
    {P : Matrix m o k} {Q : Matrix o n k}
    {P' : Matrix o m k} {Q' : Matrix n o k}
    (h : P * Q = A) (hP : P' * P = 1) (hQ : Q * Q' = 1) :
    A.rank = Fintype.card o := by
  apply le_antisymm
  · rw [← h]
    exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_card_width _)
  · have H : P' * A * Q' = 1 := by
      rw [← h, ← Matrix.mul_assoc, hP, Matrix.one_mul, hQ]
    calc
      _ = (P' * A * Q').rank := by rw [H, Matrix.rank_one]
      _ ≤ _ := (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)

theorem matrix_rank_map (f : k →+* l) (A : Matrix m n k) :
    (A.map f).rank = A.rank := by
  obtain ⟨P,Q,P',Q',h,hP,hQ⟩ := matrix_rank_factorization A
  refine (matrix_rank_of_factorization (P:=P.map f) (Q:=Q.map f)
    (P':=P'.map f) (Q':=Q'.map f) ?_ ?_ ?_).trans (Fintype.card_fin _)
  · rw [← Matrix.map_mul,h]
  · rw [← Matrix.map_mul,hP,Matrix.map_one _ (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul,hQ,Matrix.map_one _ (map_zero f) (map_one f)]

theorem matrix_rank_kronecker (A : Matrix m n k) (B : Matrix m' n' k) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  obtain ⟨P,Q,P',Q',h,hP,hQ⟩ := matrix_rank_factorization A
  obtain ⟨S,T,S',T',h',hS,hT⟩ := matrix_rank_factorization B
  refine (matrix_rank_of_factorization (P:=P ⊗ₖ S) (Q:=Q ⊗ₖ T)
    (P':=P' ⊗ₖ S') (Q':=Q' ⊗ₖ T') ?_ ?_ ?_).trans (by simp)
  · rw [← Matrix.mul_kronecker_mul,h,h']
  · rw [← Matrix.mul_kronecker_mul,hP,hS,Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul,hQ,hT,Matrix.one_kronecker_one]

end Matrix

namespace Space

variable {X Y Z W : Space} {U : Ultrafilter ℕ+}

theorem tendsto_of_bounded (X : Space) {f : ℕ+ → ℕ} (hU : (U:Filter _) ≤ dlarge)
    (hf : ∀ᶠ D in (U:Filter _), f D ≤ Fintype.card (X.idx D)) :
    let g := fun D => (f D : ℝ) / (K D : ℝ)^X.grade
    Tendsto g (U:Filter _) (𝓝 (limUnder U g)) := by
  intro g
  obtain ⟨c,hc⟩ := X.bound
  have h : (U.map g : Filter ℝ) ≤ 𝓟 (Set.Icc 0 (c:ℝ)) := by
    rw [le_principal_iff]
    change ∀ᶠ D in (U:Filter _), g D ∈ _
    filter_upwards [hf,hc.filter_mono hU] with D hD hD'
    have hK := K_pos D
    exact ⟨by unfold g; positivity,
      (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hD.trans hD')⟩
  obtain ⟨r,-,hr⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  have hr : Tendsto g (U:Filter _) (𝓝 r) := hr
  rwa [hr.limUnder_eq]

theorem tendsto_rank (X : Space) (hU : (U:Filter _) ≤ dlarge) :
    Tendsto (fun D => (Fintype.card (X.idx D) : ℝ) / (K D : ℝ)^X.grade)
      (U:Filter _) (𝓝 (X.rank U)) :=
  X.tendsto_of_bounded hU (Eventually.of_forall fun _ => le_rfl)

theorem rank_nonneg (X : Space) (hU : (U:Filter _) ≤ dlarge) : 0 ≤ X.rank U :=
  ge_of_tendsto' (X.tendsto_rank hU) fun _ => by positivity

@[simp] theorem rank_unit : unit.rank U = 1 := by
  simp [unit, rank]
  exact tendsto_const_nhds.limUnder_eq

theorem rank_tens (X Y : Space) (hU : (U:Filter _) ≤ dlarge) :
    (X.tens Y).rank U = X.rank U * Y.rank U := by
  apply tendsto_nhds_unique ((X.tens Y).tendsto_rank hU)
  simpa [tens, div_mul_div_comm, pow_add] using
    (X.tendsto_rank hU).mul (Y.tendsto_rank hU)

theorem rank_sum (hU : (U:Filter _) ≤ dlarge) (hg : X.grade = Y.grade) :
    (X.sum Y).rank U = X.rank U + Y.rank U := by
  apply tendsto_nhds_unique ((X.sum Y).tendsto_rank hU)
  simpa [sum, hg, add_div] using (X.tendsto_rank hU).add (Y.tendsto_rank hU)

namespace Mat

theorem tendsto_rank (A : X.Mat Y) (hU : (U:Filter _) ≤ dlarge) :
    Tendsto (fun D => ((A D).rank : ℝ) / (K D : ℝ)^X.grade)
      (U:Filter _) (𝓝 (A.rank U)) :=
  X.tendsto_of_bounded hU (Eventually.of_forall fun _ => Matrix.rank_le_card_width _)

theorem rank_nonneg (A : X.Mat Y) (hU : (U:Filter _) ≤ dlarge) : 0 ≤ A.rank U :=
  ge_of_tendsto' (A.tendsto_rank hU) fun _ => by positivity

@[simp] theorem rank_zero : (0 : X.Mat Y).rank U = 0 := by
  simp [rank]
  exact tendsto_const_nhds.limUnder_eq

@[simp] theorem rank_one : (1 : X.Mat X).rank U = X.rank U := by
  simp [rank, Space.rank, Matrix.rank_one]

theorem rank_transpose (A : X.Mat Y) (hg : X.grade = Y.grade) :
    A.transpose.rank U = A.rank U := by
  simp [rank, Matrix.rank_transpose, hg]

theorem rank_tens (A : X.Mat Y) (B : Z.Mat W) (hU : (U:Filter _) ≤ dlarge) :
    (A.tens B).rank U = A.rank U * B.rank U := by
  apply tendsto_nhds_unique ((A.tens B).tendsto_rank hU)
  have e (D) : (A.tens B D).rank = (A D).rank * (B D).rank :=
    matrix_rank_kronecker (A D) (B D)
  simpa [e, pow_add, div_mul_div_comm] using
    (A.tendsto_rank hU).mul (B.tendsto_rank hU)

theorem rank_congr {A : X.Mat Y} {B : Z.Mat W} (hg : X.grade = Z.grade)
    (h : ∀ᶠ D in (U:Filter _), (A D).rank = (B D).rank) :
    A.rank U = B.rank U := by
  unfold rank
  unfold limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [h] with D hD
  rw [hD,hg]

theorem rank_mono {A : X.Mat Y} {B : Z.Mat W} (hU : (U:Filter _) ≤ dlarge)
    (hg : X.grade = Z.grade)
    (h : ∀ᶠ D in (U:Filter _), (A D).rank ≤ (B D).rank) :
    A.rank U ≤ B.rank U := by
  apply le_of_tendsto_of_tendsto (A.tendsto_rank hU) (B.tendsto_rank hU)
  filter_upwards [h] with D hD
  rw [hg]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hD) (by positivity)

theorem rank_mul_le_left (A : Y.Mat Z) (B : X.Mat Y) (hU : (U:Filter _) ≤ dlarge)
    (hg : X.grade = Y.grade) :
    (A*B).rank U ≤ A.rank U :=
  rank_mono hU hg (Eventually.of_forall fun D => Matrix.rank_mul_le_left (A D) (B D))

theorem rank_mul_le_right (A : Y.Mat Z) (B : X.Mat Y) (hU : (U:Filter _) ≤ dlarge) :
    (A*B).rank U ≤ B.rank U :=
  rank_mono hU rfl (Eventually.of_forall fun D => Matrix.rank_mul_le_right (A D) (B D))

theorem rank_le_source (A : X.Mat Y) (hU : (U:Filter _) ≤ dlarge) :
    A.rank U ≤ X.rank U := by
  simpa using rank_mul_le_right A (1 : X.Mat X) hU

theorem rank_le_target (A : X.Mat Y) (hU : (U:Filter _) ≤ dlarge)
    (hg : X.grade = Y.grade) : A.rank U ≤ Y.rank U := by
  rw [← A.rank_transpose hg]
  exact rank_le_source _ hU

theorem rank_scalar {s : ℕ+ → ℂ} (hs : ∀ᶠ D in (U:Filter _), s D ≠ 0) :
    (scalar X s).rank U = X.rank U := by
  rw [← rank_one]
  refine rank_congr rfl ?_
  filter_upwards [hs] with D hD
  rw [one_apply,Matrix.rank_one,scalar_eq_diagonal,diagonal_apply,Matrix.rank_diagonal]
  simp [hD]

end Mat
end Space
end OAI.NumberTheory.BSD.Lit

end
end
