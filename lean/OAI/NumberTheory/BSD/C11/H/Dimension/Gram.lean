module

public import OAI.NumberTheory.BSD.C11.F.Score

set_option autoImplicit false

noncomputable section
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C11
variable {ι κ : Type*}

@[expose] public section

abbrev Gram (ι : Type*) := QuadraticMap ℝ (ι → ℍ) ℝ

/-- Score on the all-ones channel. -/
def Score.gram (v : Score ι) : Gram ι :=
  let ev : QuadraticMap ℝ (ι → ℂ) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => q 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ev.compQuadraticMap v

theorem Score.gram_eval (v : Score ι) (z) : v.gram z = v z 1 := rfl

private theorem cs_aux (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousSMul ℝ E := inferInstance

theorem Score.continuous_gram [Finite ι] :
    Continuous (Score.gram (ι := ι)) := by
  let f : Score ι →ₗ[ℝ] Gram ι :=
    { toFun := Score.gram
      map_add' := fun _ _ => QuadraticMap.ext fun _ => rfl
      map_smul' := fun _ _ => QuadraticMap.ext fun _ => rfl }
  let : ContinuousSMul ℝ (Score ι) := cs_aux (Score ι)
  exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := Score ι) (F' := Gram ι) f

namespace Gram

private theorem continuous_comp [Finite ι] [Finite κ] (f : (ι → ℍ) →ₗ[ℝ] (κ → ℍ)) :
    Continuous (fun q : Gram κ => q.comp f) := by
  let L : Gram κ →ₗ[ℝ] Gram ι :=
    { toFun := fun q => q.comp f
      map_add' := fun _ _ => QuadraticMap.ext fun _ => rfl
      map_smul' := fun _ _ => QuadraticMap.ext fun _ => rfl }
  exact L.continuous_of_finiteDimensional

/-- Restrict from the codomain of an equivalence. -/
def res (q : Gram κ) (e : ι ≃ κ) : Gram ι :=
  q.comp { toFun := fun z j => z (e.symm j)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl }

def left (q : Gram (ι ⊕ κ)) : Gram ι :=
  q.comp
    { toFun := fun z => Sum.elim z 0
      map_add' := by intros; funext j; cases j <;> simp
      map_smul' := by intros; funext j; cases j <;> simp }

def right (q : Gram (ι ⊕ κ)) : Gram κ :=
  q.comp
    { toFun := fun z => Sum.elim 0 z
      map_add' := by intros; funext j; cases j <;> simp
      map_smul' := by intros; funext j; cases j <;> simp }

theorem res_apply (q : Gram κ) (e : ι ≃ κ) (z) :
    q.res e z = q (fun j => z (e.symm j)) := rfl

theorem left_apply (q : Gram (ι ⊕ κ)) (z) :
    q.left z = q (Sum.elim z 0) := rfl

theorem right_apply (q : Gram (ι ⊕ κ)) (z) :
    q.right z = q (Sum.elim 0 z) := rfl

theorem continuous_res [Finite ι] [Finite κ] (e : ι ≃ κ) :
    Continuous (fun q : Gram κ => q.res e) := by
  unfold res
  apply continuous_comp

theorem continuous_left [Finite ι] [Finite κ] : Continuous (left (ι:=ι) (κ:=κ)) := by
  unfold left
  apply continuous_comp

theorem continuous_right [Finite ι] [Finite κ] : Continuous (right (ι:=ι) (κ:=κ)) := by
  unfold right
  apply continuous_comp

end Gram
end

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (q : QuadraticMap ℝ E ℝ)

private theorem diag (x : E) : q.associated x x = q x :=
  QuadraticMap.associated_eq_self_apply ℝ q x

private theorem symm (x y : E) : q.associated x y = q.associated y x :=
  QuadraticMap.associated_isSymm ℝ q x y

private theorem add (x y : E) :
    q (x+y) = q x + q y + 2*q.associated x y := by
  rw [← diag]
  simp only [map_add, LinearMap.add_apply, diag]
  rw [symm q y x]
  ring

private theorem vanishing (hp : ∀ x, 0 ≤ q x)
    (x : E) (hx : q x = 0) (y : E) : q.associated x y = 0 := by
  by_contra h
  let c := (-1 - q y) / q.associated x y
  have hc : c * q.associated x y = -1 - q y := div_mul_cancel₀ _ h
  have h' := hp (c • x + y)
  rw [add, q.map_smul, hx, smul_zero, map_smul, LinearMap.smul_apply, smul_eq_mul, hc] at h'
  linarith [hp y]

end

section
variable [DecidableEq ι]
variable (q : QuadraticMap ℝ (ι → ℍ) ℝ)

-- A quadratic vanishing on both coordinate subspaces.
private theorem mixed {i j : ι} (hij : i ≠ j)
    (hi : ∀ z, z i = 0 → q z = 0) (hj : ∀ z, z j = 0 → q z = 0) (z : ι → ℍ) :
    q z = 2 * q.associated (Pi.single i (z i)) (Pi.single j (z j)) := by
  let x : ι → ℍ := Pi.single i (z i)
  let y : ι → ℍ := Pi.single j (z j)
  have hx : q x = 0 := hj _ (by simp [x, Ne.symm hij])
  have hd : q (z-x) = 0 := hi _ (by simp [x])
  have formula := add q x (z-x)
  rw [hx, hd, add_sub_cancel, add_zero, zero_add] at formula
  have hu := add q x ((z-x)-y)
  rw [hj _ (by simp [x, y, Ne.symm hij]), hx, hi _ (by simp [x, y, hij]),
    map_sub] at hu
  change q z = 2 * q.associated x y
  linarith

-- Nonnegative and supported on one coordinate.
omit [DecidableEq ι] in
private theorem pure_factor (hp : ∀ z, 0 ≤ q z)
    (i : ι) (hi : ∀ z, z i = 0 → q z = 0)
    (x y : ι → ℍ) (r : ℝ) (he : x i = r • y i) :
    q x = r * r * q y := by
  have hx : q (x - r • y) = 0 := hi _ (by simp [he])
  rw [← sub_add_cancel x (r • y), add, vanishing q hp _ hx, hx, q.map_smul]
  simp
end

variable {v : Score ι}

private theorem pair_factor [DecidableEq ι] (hv : IsScore v) (z : ι → ℍ) (t : ι → ℝ)
    (u : ι → ℂ) (i j : ι) :
    let x : ι → ι → ℂ := fun i => Pi.single i (u i)
    (v (fun k => t k • z k)).associated (x i) (x j)
      = t i * t j * (v z).associated (x i) (x j) := by
  intro x
  have ann (k : ι) (w : ι → ℍ) (hw : w k = 0) (y : ι → ℂ) :
      (v w).associated (x k) y = 0 := by
    apply vanishing (v w) (hv.nonneg w) (x k) _ y
    exact hv.transverse k w hw (x k) fun _ h => Pi.single_eq_of_ne h _
  let L : QuadraticMap ℝ (ι → ℂ) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.associated (x i) (x j)
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  let q : QuadraticMap ℝ (ι → ℍ) ℝ := L.compQuadraticMap v
  have hi (w) (h : w i = 0) : q w = 0 := ann i w h _
  have hj (w) (h : w j = 0) : q w = 0 :=
    (symm (v w) _ _).trans (ann j w h _)
  change q _ = t i * t j * q z
  by_cases h : i = j
  · subst j
    apply pure_factor q _ i hi _ z (t i) rfl
    intro w
    change 0 ≤ (v w).associated (x i) (x i)
    rw [diag]
    exact hv.nonneg ..
  · rw [mixed q h hi hj, mixed q h hi hj z, Pi.single_smul, Pi.single_smul]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

private theorem expand_channel [Fintype ι] [DecidableEq ι]
    (p : QuadraticMap ℝ (ι → ℂ) ℝ) (u : ι → ℂ) :
    p u = ∑ i, ∑ j, p.associated (Pi.single i (u i)) (Pi.single j (u j)) := by
  calc
    _ = p.associated (∑ i, Pi.single i (u i)) (∑ j, Pi.single j (u j)) := by
      rw [Finset.univ_sum_single, diag]
    _ = _ := by
      rw [map_sum (p.associated), LinearMap.sum_apply]
      simp only [map_sum]

public theorem IsScore.transfer [Finite ι] (hv : IsScore v) (z : ι → ℍ) (t : ι → ℝ)
    (u : ι → ℂ) :
    v (fun k => t k • z k) u = v z (fun k => t k • u k) := by
  classical
  cases nonempty_fintype ι
  rw [expand_channel, expand_channel (v z)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pair_factor hv z t u i j, Pi.single_smul, Pi.single_smul]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

public theorem IsScore.gram_apply [Finite ι] (hv : IsScore v) (z : ι → ℍ) (t : ι → ℝ) :
    v.gram (fun i => t i • z i) = v z (fun i => ↑(t i)) := by
  rw [Score.gram_eval, hv.transfer]
  simp [Complex.real_smul]

end OAI.NumberTheory.BSD.C11
