module

public import OAI.NumberTheory.Langlands.Balance.PD

/-!
## Volumes/determinants and strict monotonicity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Balance

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

def d (g : GLm n) := ‖g.val.det‖

theorem d_pos (g : GLm n) : 0 < d g :=
  norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

theorem d_pair (g : GLm n) : d g * d g⁻¹ = 1 := by
  rw [d, d, ← norm_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, det_one, norm_one]

namespace PD

variable (A B : PD n)

def vol := ‖A.m.det‖

theorem vol_pos : 0 < A.vol := d_pos A.u

theorem vol_one : (1 : PD n).vol = 1 := by rw [vol, m_one, det_one, norm_one]

theorem vol_pull (g) : (A.pull g).vol = d g ^ 2 * A.vol := by
  simp only [vol, m_pull, det_mul, det_conjTranspose, norm_mul, norm_star, d]
  ring

theorem pair_vol (g) :
    (A.pull g).vol * (A.pull g⁻¹).vol = A.vol ^ 2 := by
  rw [vol_pull, vol_pull, mul_mul_mul_comm, ← mul_pow, d_pair, one_pow, one_mul, sq]

theorem vol_scale {t} (ht : 0 < t) :
    (A.scale ht).vol = t ^ Fintype.card n * A.vol := by
  rw [vol, m_scale, det_smul_of_tower, norm_smul, norm_pow,
    Real.norm_of_nonneg ht.le, vol]

theorem cross_vol : (A⁻¹.pull B.u).vol * A.vol = B.vol ^ 2 := by
  rw [vol_pull, _root_.mul_assoc, mul_comm A⁻¹.vol]
  have : A.vol * A⁻¹.vol = 1 := by
    change d A.u * d A⁻¹.u = 1
    rw [u_inv, d_pair]
  rw [this, mul_one]
  rfl

theorem gm_vol : (A.gm B).vol ^ 2 = A.vol * B.vol := by
  have : A⁻¹.pull (A.gm B).u = B := by
    apply ext; rw [m_pull, val_u, herm, gm_m]
  rw [← cross_vol A, this, mul_comm]

private theorem strict_one {A : PD n} (h : 1 < A) : 1 < A.vol := by
  have p := A.pd.isHermitian
  have he (i) : 1 ≤ p.eigenvalues i := by
    let f := (Unitary.conjStarAlgAut ℂ _) (star p.eigenvectorUnitary)
    have k := Matrix.le_iff.mp (show 1 ≤ A.m from h.le)
    have k' : (f (A.m - 1)).PosSemidef := k.mul_mul_conjTranspose_same _
    rw [map_sub, map_one, show f A.m = _ from p.conjStarAlgAut_star_eigenvectorUnitary] at k'
    have z := sub_nonneg.mp (by simpa only [Matrix.sub_apply, diagonal_apply_eq,
      Function.comp_apply, Matrix.one_apply_eq] using k'.diag_nonneg (i := i) :
        0 ≤ RCLike.ofReal (p.eigenvalues i) - (1 : ℂ))
    exact z.1
  obtain ⟨i, hi⟩ : ∃ i, 1 < p.eigenvalues i := by
    by_contra! hh
    apply h.ne'
    apply ext
    have e : (RCLike.ofReal ∘ p.eigenvalues) = (fun _ => (1 : ℂ)) := by
      funext i; rw [Function.comp_apply, le_antisymm (hh i) (he i), RCLike.ofReal_one]
    exact p.spectral_theorem.trans (by rw [e, diagonal_one, map_one, m_one])
  rw [vol, p.det_eq_prod_eigenvalues, norm_prod]
  have hr (j) : p.eigenvalues j ≤ ‖(RCLike.ofReal (p.eigenvalues j) : ℂ)‖ :=
    Complex.re_le_norm (p.eigenvalues j)
  calc
    _ = ∏ _j : n, (1 : ℝ) := by simp
    _ < _ := Finset.prod_lt_prod₀ (fun _ _ => one_pos) (fun j _ => (he j).trans (hr j))
      ⟨i, Finset.mem_univ i, hi.trans_le (hr i)⟩

theorem strictMono_vol : StrictMono (vol (n := n)) := by
  intro A B h
  let g := A.sqrt.u⁻¹
  have k : A.pull g < B.pull g := by
    refine lt_of_le_of_ne (pull_mono g h.le) (fun e => h.ne ?_)
    simpa only [← pull_mul, mul_inv_cancel, pull_one] using
      congrArg (fun x => pull x g⁻¹) e
  have k' : (A.pull g).vol < (B.pull g).vol := by
    rw [show A.pull g = 1 from A.normalize] at k ⊢
    rw [vol_one]; exact strict_one k
  rw [vol_pull, vol_pull] at k'
  exact lt_of_mul_lt_mul_left k' (sq_nonneg _)

end PD
end OAI.NumberTheory.Langlands.Balance
