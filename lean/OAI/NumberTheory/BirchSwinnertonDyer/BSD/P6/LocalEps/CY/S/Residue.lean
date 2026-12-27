module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.ResImpl.ResidueImpl

/-!
# Laurent residue

At a ready cyclotomic level, take the coefficient of X⁻¹ in f(X)/(1 + X).
`residue_mon` fixes the normalization on the test functions (1 + X)Xⁱ.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S

open Common.Hodge Filter

private theorem res_exists (p : Nat.Primes) (J : Band) :
    ∃ r : S p J →L[ℚ_[p]] ℚ_[p],
      (∀ x, ‖r x‖ ≤ ‖x‖) ∧
      (∀ {n}, Ready p J n → ∀ i,
        r (mon p J n i * (1 + X p J n)) = if i = -1 then 1 else 0) ∧
      (∀ g x, chiQp p g * r (gal g x) = r x) := by
  exact ResImpl.exists_r p J

variable {p : Nat.Primes} {I J : Band} {n : ℕ}

/-- Laurent residue against dlog(1+X). -/
def residue : S p J →L[ℚ_[p]] ℚ_[p] := (res_exists p J).choose

theorem norm_residue (x : S p J) : ‖residue x‖ ≤ ‖x‖ :=
  (res_exists p J).choose_spec.1 x

theorem residue_mon (h : Ready p J n) (i : ℤ) :
    residue (mon p J n i * (1 + X p J n)) = if i = -1 then 1 else 0 :=
  (res_exists p J).choose_spec.2.1 h i

theorem residue_gal (g : Gp p) (x : S p J) :
    chiQp p g * residue (gal g x) = residue x :=
  (res_exists p J).choose_spec.2.2 g x

theorem residue_res (e : J ≤ I) : ∀ x : S p I, residue (res e x) = residue x := by
  refine indY (isClosed_eq (residue.continuous.comp (continuous_res e)) residue.continuous) ?_ ?_ ?_
  · filter_upwards [Ready.eventually_ready p I] with n h i
    rw [map_mul, map_add, map_one, res_mon h, res_X, residue_mon h, residue_mon (h.sub e)]
  · intro x y hx hy; rw [map_add,map_add,map_add,hx,hy]
  · intro _ _ hx; rw [map_smul,map_smul,map_smul,hx]

theorem residue_phi (e : J.shift p ≤ I) : ∀ x, residue (phi e x) = residue x := by
  refine indY (isClosed_eq (residue.continuous.comp (continuous_phi e)) residue.continuous) ?_ ?_ ?_
  · rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [Ready.eventually_ready p I, Ready.eventually_ready p J] with n h g i
    have h' := h.mono (Nat.le_succ _)
    have u : phi e (mon p I (n+1) i) = mon p J n i :=
      map_unit_pow (phi e).toMonoidHom _ _ (by rw [U_eq h', U_eq g]; exact phi_X ..) _
    rw [map_mul, map_add, map_one, u, phi_X, residue_mon h', residue_mon g]
  · intro x y hx hy; rw [map_add,map_add,map_add,hx,hy]
  · intro _ _ hx; rw [map_smul,map_smul,map_smul,hx]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S
