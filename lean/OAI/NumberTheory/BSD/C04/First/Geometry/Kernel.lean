module
public import OAI.NumberTheory.RankCircuits.EC.Torus
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
## Arithmetic of chart kernels

We count torus kernel points by the determinant on periods.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC
open Function
open scoped Matrix

variable {ι : Type} [Fintype ι] {G : Type} [AddCommGroup G]
  (M : Matrix ι ι ℤ)

def moveLin : (ι → G) →ₗ[ℤ] (ι → G) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x i => ∑ j, M i j • x j
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [smul_add, Finset.sum_add_distrib] }

def move (x : ι → G) : ι → G := moveLin (G := G) M x

lemma move_apply (x : ι → G) (i : ι) : move M x i = ∑ j, M i j • x j := rfl

lemma move_mul (N : Matrix ι ι ℤ) (x : ι → G) :
    move (M * N) x = move M (move N x) := by
  ext
  simp only [move_apply, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

variable [DecidableEq ι]

lemma move_one (x : ι → G) : move 1 x = x := by ext; simp [move_apply, Matrix.one_apply]

lemma move_diag (d : ℤ) (x : ι → G) : move (d • 1) x = d • x := by
  ext
  simp only [move_apply, Matrix.smul_apply, Matrix.one_apply]
  simp

lemma move_adjugate_left (x : ι → G) : move M.adjugate (move M x) = M.det • x := by
  rw [← move_mul, Matrix.adjugate_mul, move_diag]

lemma move_injective [IsAddTorsionFree G] (hd : M.det ≠ 0) :
    Injective (move (G := G) M) := by
  intro x y h
  have e : M.det • x = M.det • y := by rw [← move_adjugate_left, ← move_adjugate_left, h]
  funext i
  exact zsmul_right_injective hd (congrFun e i)

lemma move_surjective (hd : Surjective (fun x : G => M.det • x)) :
    Surjective (move (G := G) M) := by
  intro y
  choose x hx using fun i => hd (y i)
  refine ⟨move M.adjugate x, ?_⟩
  rw [← move_mul, Matrix.mul_adjugate, move_diag]
  exact funext hx

lemma move_surjective_pt (hd : M.det ≠ 0) : Surjective (move (G := Pt) M) :=
  move_surjective M fun x => ⟨_, DivisibleBy.div_cancel x hd⟩

lemma move_bijective [Module ℚ G] [IsAddTorsionFree G] (hd : M.det ≠ 0) :
    Bijective (move (G := G) M) := by
  refine ⟨move_injective M hd, move_surjective M fun x => ⟨(M.det : ℚ)⁻¹ • x, ?_⟩⟩
  dsimp only
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀ (by exact_mod_cast hd : (M.det : ℚ) ≠ 0)]

private lemma snakeCard {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →ₗ[ℤ] B) (q : B →ₗ[ℤ] C)
    (hi : Injective i) (hq : Surjective q)
    (he : ∀ x, q x = 0 ↔ ∃ y, i y = x)
    (a : A →ₗ[ℤ] A) (b : B →ₗ[ℤ] B) (c : C →ₗ[ℤ] C)
    (hb : Bijective b)
    (hab : ∀ x, i (a x) = b (i x)) (hbc : ∀ x, q (b x) = c (q x)) :
    Nat.card c.ker = Nat.card (A ⧸ a.range) := by
  let e := LinearEquiv.ofBijective b hb
  have re (x) : b (e.symm x) = x := e.apply_symm_apply x
  have le (x) : e.symm (b x) = x := e.symm_apply_apply x
  let ψ := q ∘ₗ e.symm.toLinearMap ∘ₗ i
  have hz (x) : q (i x) = 0 := (he _).mpr ⟨_, rfl⟩
  have kr : ψ.ker = a.range := by
    ext x
    change q (e.symm (i x)) = 0 ↔ ∃ y, a y = x
    rw [he]
    exact exists_congr fun y => by rw [← hi.eq_iff (a := a y), hab,
      ← hb.1.eq_iff (a := i y), re]
  have him (x) : ψ x ∈ c.ker := by
    change c (q (e.symm (i x))) = 0
    rw [← hbc, re, hz]
  let φ := ψ.codRestrict c.ker him
  have surj : Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hq y
    obtain ⟨z, hz'⟩ := (he (b x)).mp (by rw [hbc]; exact hy)
    exact ⟨z, Subtype.ext (show q (e.symm (i z)) = q x by rw [hz', le])⟩
  have kr' : φ.ker = a.range := (LinearMap.ker_codRestrict ..).trans kr
  rw [← kr']
  exact Nat.card_congr (φ.quotKerEquivOfSurjective surj).symm.toEquiv

private lemma cardKer (hd : M.det ≠ 0) :
    Nat.card (moveLin (G := Pt) M).ker = M.det.natAbs ^ 2 := by
  let i : ((ι → ℤ) × (ι → ℤ)) →ₗ[ℤ] (ι → Z) := AddMonoidHom.toIntLinearMap
    { toFun := fun x j => Z.mk (x.1 j) (x.2 j)
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp }
  have im (x) (j) : i x j = Z.mk (x.1 j) (x.2 j) := rfl
  have hi : Injective i := by
    intro x y h
    apply Prod.ext
    · ext j
      simpa [im] using congrArg Z.u (congrFun h j)
    · ext j
      simpa [im] using congrArg Z.v (congrFun h j)
  let q : (ι → Z) →ₗ[ℤ] (ι → Pt) := AddMonoidHom.toIntLinearMap
    { toFun := fun x j => pr (x j)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hq : Surjective q := fun x => ⟨fun j => (x j).up, funext (fun _ => pr_up _)⟩
  have he (x) : q x = 0 ↔ ∃ y, i y = x := by
    constructor
    · intro h
      choose a b e using fun j => (pr_eq_zero_iff (x j)).mp (congrFun h j)
      exact ⟨(a,b), (funext e).symm⟩
    · rintro ⟨y, rfl⟩
      exact funext fun j => (pr_eq_zero_iff _).mpr ⟨_, _, im y j⟩
  let l := M.toLin'
  have lm (x) (j) : l x j = ∑ k, M j k * x k := rfl
  let a := l.prodMap l
  have hab (x) : i (a x) = move M (i x) := by
    ext j <;> simp [im, a, lm, move_apply]
  have hbc (x) : q (move M x) = move M (q x) := by
    funext j
    change pr (move M x j) = move M (fun k => pr (x k)) j
    simp [move_apply]
  rw [snakeCard i q hi hq he a (moveLin M) _ (move_bijective M hd) hab hbc]
  have ha : Injective a := by
    intro x y h
    apply hi
    apply move_injective M hd
    rw [← hab, ← hab, h]
  have n := Submodule.natAbs_det_equiv a.range (LinearEquiv.ofInjective a ha)
  change (LinearMap.det a).natAbs = _ at n
  rw [← n]
  unfold a
  rw [LinearMap.det_prodMap, ← LinearMap.det_toMatrix']
  simp [l, pow_two, Int.natAbs_mul]

lemma move_card (hd : M.det ≠ 0) (x : ι → Pt) :
    Nat.card {y | move M y = x} = M.det.natAbs ^ 2 := by
  obtain ⟨y, rfl⟩ := move_surjective_pt M hd x
  show Nat.card {z // moveLin (G := Pt) M z = moveLin (G := Pt) M y} = _
  rw [← cardKer M hd]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.subRight y) ?_)
  intro z
  show _ ↔ moveLin (G := Pt) M (z - y) = 0
  rw [map_sub, sub_eq_zero]

lemma move_finite (hd : M.det ≠ 0) (x : ι → Pt) : {y | move M y = x}.Finite := by
  rw [Set.finite_coe_iff.symm]
  exact Nat.finite_of_card_ne_zero (by rw [move_card M hd]; simp [hd])

end OAI.NumberTheory.BSD.C04.First.GeoInj
