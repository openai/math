module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Scalar
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Determinant divisibility from kernel dimensions
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

noncomputable section

open Matrix

variable {p : ℕ} {R k : Type} [CommRing R] [Field k] {π : R →+* k}
    {I : Type} [Fintype I] [DecidableEq I]

public lemma corank (red : Crystal.Reduction p π) [IsLocalHom π] (M : Matrix I I R) :
    (p : R)^Module.finrank k (LinearMap.ker (M.map π).toLin') ∣ M.det := by
  let m := M.map π
  obtain ⟨_,U,e,⟨V,rfl⟩,u,h⟩ := exists_rank_normal_form m
  choose w hw using fun i j => red.surjective (U i j)
  let W := of w
  have mapped : W.map π = U := Matrix.ext hw
  have unit : IsUnit W.det := by
    rw [← isUnit_map_iff π, π.map_det]
    change IsUnit (W.map π).det
    rw [mapped,← isUnit_iff_isUnit_det]; exact u
  apply_fun ((V⁻¹).val * ·) at h
  rw [Matrix.mul_assoc V.val, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul] at h
  let l (j) : R := Sum.elim (fun _ => 1) (fun _ => p) (e j)
  have dvd (i j) : l j ∣ (M * W) i j := by
    unfold l
    cases hj : e j with
    | inl => exact one_dvd _
    | inr =>
      apply red.eq_zero.mp
      change ((M * W).map π) i j = 0
      rw [Matrix.map_mul,mapped,h,mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      rw [submatrix_apply,hj]
      cases e t <;> simp
  choose b hb using dvd
  have eq : M * W = of b * diagonal l := Matrix.ext fun i j => by
    rw [hb,mul_diagonal,mul_comm]; rfl
  have rank : Module.finrank k (LinearMap.ker (M.map π).toLin') = Fintype.card I - m.rank := by
    rw [← Module.finrank_fintype_fun_eq_card (R := k),
      ← LinearMap.finrank_range_add_finrank_ker (M.map π).toLin',
      show m.rank = Module.finrank k (LinearMap.range (M.map π).toLin') from rfl]
    omega
  rw [rank, ← unit.dvd_mul_right, ← det_mul,eq,det_mul,det_diagonal]
  unfold l
  rw [Equiv.prod_comp,Fintype.prod_sum_type]
  simp

section
open LinearMap Function Module

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module k A] [Module k B] [Module k C] [Module k D] [Module.Finite k D]
  (f : A →ₗ[k] B) (g : C →ₗ[k] D) [Module.Finite k C]

omit [Module.Finite k D] in
public lemma nullity_sub (i : A →ₗ[k] C) (hi : Injective i)
    (h : ∀ x, f x = 0 → g (i x) = 0) :
    finrank k (LinearMap.ker f) ≤ finrank k (LinearMap.ker g) := by
  apply LinearMap.finrank_le_finrank_of_injective
    (f := i.restrict (fun x hx => show i x ∈ LinearMap.ker g from h x hx))
  exact fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))

public lemma nullity_quot [Module.Finite k A] [Module.Finite k B]
    (d : finrank k A = finrank k B) (d' : finrank k C = finrank k D)
    (j : D →ₗ[k] B) (hj : Surjective j)
    (h : ∀ x, j (g x) ∈ LinearMap.range f) :
    finrank k (LinearMap.ker f) ≤ finrank k (LinearMap.ker g) := by
  let q := (LinearMap.range g).mapQ (LinearMap.range f) j (by rintro _ ⟨x,rfl⟩; exact h x)
  have s : Surjective q := fun y => by
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x,rfl⟩ := hj y
    exact ⟨(LinearMap.range g).mkQ x,rfl⟩
  have := LinearMap.finrank_le_finrank_of_surjective s
  have := (LinearMap.range f).finrank_quotient_add_finrank
  have := (LinearMap.range g).finrank_quotient_add_finrank
  have := f.finrank_range_add_finrank_ker
  have := g.finrank_range_add_finrank_ker
  omega

end

variable [CharP k p] [Fact p.Prime]

omit [Fact p.Prime] in
public lemma nat_unit_of_not_dvd (π : R →+* k) [IsLocalHom π] {n : ℕ}
    (h : ¬ p ∣ n) : IsUnit (n : R) := by
  rw [← isUnit_map_iff π, map_natCast,isUnit_iff_ne_zero,Ne,CharP.cast_eq_zero_iff k p]
  exact h

public lemma cast_dvd_power (π : R →+* k) [IsLocalHom π] {n d : ℕ}
    (pos : 0 < n) (small : n ≤ p^d) : (n : R) ∣ (p : R)^d := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero] at small
    rw [le_antisymm small pos,Nat.cast_one]
    exact one_dvd _
  | succ d ih =>
    by_cases dvd : p ∣ n
    · obtain ⟨m,rfl⟩ := dvd
      rw [pow_succ'] at small
      rw [Nat.cast_mul,pow_succ']
      exact mul_dvd_mul_left _ (ih (Nat.pos_of_mul_pos_left pos)
        (Nat.le_of_mul_le_mul_left small (Fact.out : p.Prime).pos))
    · exact (nat_unit_of_not_dvd π dvd).dvd

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
