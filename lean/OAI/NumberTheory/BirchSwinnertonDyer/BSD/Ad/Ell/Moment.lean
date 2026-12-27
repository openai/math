module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Avg

/-!
## Logarithmic moment estimates on elliptic grids

We need uniform bounds on the second moments of the depth
`-log dstar` for the grid lists encountered in theta estimates.

Proof by dyadic recursion. In one coordinate, of two children
(pre-images under doubling), one depth is close to that of
the parent; the other is bounded.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

open Info

lemma dz_double {x : ℝ} (hx : dz x < 1 / 4) : dz (2*x) = 2 * dz x := by
  rw [dz_eq] at hx
  have h : round (2*x) = 2 * round x := by
    rw [round_eq_iff]
    push_cast
    constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
  rw [dz_eq, h, dz_eq]
  push_cast
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]


lemma dz_split (x : ℝ) : 1/4 ≤ dz x ∨ 1/4 ≤ dz (x + 1/2) := by
  by_contra! h
  rw [dz_eq, dz_eq, abs_lt, abs_lt] at h
  let n := round x
  let m := round (x + 1/2)
  have : n < m := by exact_mod_cast (by unfold n m; linarith : (n:ℝ) < m)
  have : m < n + 1 := by exact_mod_cast (by unfold n m; linarith : (m:ℝ) < n + 1)
  omega

private def ψ (x : ℝ) := Real.log (dz x) ^ 2

private lemma psi_far {x : ℝ} (h : 1/4 ≤ dz x) : ψ x ≤ 9 := by
  unfold ψ
  have hd := dz_le_half x
  have h0 : Real.log (dz x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h' := Real.log_le_log (by norm_num) h
  rw [one_div, Real.log_inv] at h'
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  nlinarith

private lemma psi_near (x : ℝ) : ψ x ≤ 3/2 * ψ (2*x) + 9 := by
  rcases le_or_gt (1/4) (dz x) with h|h
  · apply (psi_far h).trans
    exact le_add_of_nonneg_left (by unfold ψ; positivity)
  unfold ψ
  rw [dz_double h]
  by_cases hx : dz x = 0
  · rw [hx]; norm_num
  rw [Real.log_mul (by norm_num) hx]
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [sq_nonneg (Real.log (dz x) + 3 * Real.log 2), Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]


private lemma psi_pair (x : ℝ) : ψ x + ψ (x+1/2) ≤ 3/2 * ψ (2*x) + 18 := by
  rcases dz_split x with h|h
  · have h' := psi_near (x + 1/2)
    rw [show ψ (2*(x+1/2)) = ψ (2*x) by
      unfold ψ
      rw [show 2*(x+1/2) = 2*x + ((1:ℤ):ℝ) by push_cast; ring, dz_add_intCast]] at h'
    linarith [psi_far h]
  · linarith [psi_far h, psi_near x]

private lemma psi_bit_pair (b : V) (i : Fin 2) (x : Sq 2) :
    ψ (tile b x i) + ψ (tile b (x+1) i) ≤ 3/2 * ψ (b i) + 18 := by
  have h := psi_pair (b i / 2)
  rw [show 2*(b i / 2) = b i by ring] at h
  have cases2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have ht (y : Sq 2) : tile b y i =
      if y i = 0 then b i / 2 else b i / 2 + 1/2 := by
    rw [tile_def, Pi.smul_apply, Pi.add_apply, zcast_apply, vals_apply, smul_eq_mul]
    rcases cases2 (y i) with h|h
    · rw [h, ZMod.val_zero, _root_.ite_eq_left rfl]
      push_cast
      ring
    · rw [h, show (1 : ZMod 2).val = 1 by rfl, _root_.ite_eq_right (by decide)]
      push_cast
      ring
  rw [ht, ht (x+1), Pi.add_apply, Pi.one_apply]
  rcases cases2 (x i) with h'|h'
  · rwa [h', _root_.ite_eq_left rfl, _root_.ite_eq_right (by decide)]
  · rwa [h', _root_.ite_eq_right (by decide), _root_.ite_eq_left (by decide), add_comm (ψ _)]


private lemma psi_bit (b : V) (i : Fin 2) :
    avg (fun x : Sq 2 => ψ (tile b x i)) ≤ (3/4)*ψ (b i) + 9 := by
  have h := avg_le (psi_bit_pair b i)
  rw [avg_add] at h
  have hre : avg (fun x : Sq 2 => ψ (tile b (x+1) i)) =
      avg (fun x : Sq 2 => ψ (tile b x i)) :=
    avg_relabel (Equiv.addRight 1) (fun x : Sq 2 => ψ (tile b x i))
  rw [hre] at h
  linarith

private lemma psi_small (b : V) (hd : Deno 3 b) (i : Fin 2) :
    ψ (b i) ≤ 9 := by
  obtain ⟨z,hz⟩ := hd
  rcases lt_or_ge (dz (b i)) (1/4) with h|h
  · have hz' := congrFun hz i
    rw [Pi.smul_apply, zcast_apply, smul_eq_mul] at hz'
    norm_num at hz'
    rw [dz_eq, abs_lt] at h
    let c := round (b i)
    have : z i < 3*c + 1 := by
      exact_mod_cast (by unfold c; linarith : (z i : ℝ) < 3*c + 1)
    have : 3*c < z i + 1 := by
      exact_mod_cast (by unfold c; linarith : 3*(c:ℝ) < z i + 1)
    have he : z i = 3*c := by omega
    rw [he] at hz'
    push_cast at hz'
    have he' : b i = c := by linarith
    rw [he']
    simp [ψ]
  · exact psi_far h


private lemma psi_grid (b : V) (hd : Deno 3 b) (j : ℕ) (i : Fin 2) :
    avg (fun x : Sq (2^j) => ψ (tile b x i)) ≤ 36 := by
  induction j with
  | zero =>
    change avg (fun x : Sq 1 => ψ (tile b x i)) ≤ 36
    refine avg_le fun x => ?_
    rw [Subsingleton.elim x 0, tile_zero]
    exact (psi_small b hd i).trans (by norm_num)
  | succ j ih =>
    rw [← avg_relabel (join (pow_succ 2 j)), avg_prod]
    simp only [tile_join]
    apply (avg_mono fun x => psi_bit (tile b x) i).trans
    rw [avg_add, avg_mul, avg_const]
    linarith

private lemma psi_grid_double (b : V) (hd : Deno 3 b) (j : ℕ) (i : Fin 2) :
    avg (fun x : Sq (2^j) => ψ (((2:ℝ) • tile b x) i)) ≤ 36 := by
  cases j with
  | zero =>
    change avg (fun x : Sq 1 => ψ (((2:ℝ) • tile b x) i)) ≤ 36
    refine avg_le fun x => ?_
    rw [Subsingleton.elim x 0, tile_zero]
    apply (psi_small _ _ _).trans (by norm_num)
    obtain ⟨z,hz⟩ := hd
    exact ⟨z+z,by rw [two_smul, smul_add, hz, map_add]⟩
  | succ j =>
    rw [← avg_relabel (join (pow_succ 2 j)), avg_prod]
    simp only [tile_join]
    refine (avg_mono ?_).trans (psi_grid b hd j i)
    intro x
    apply avg_le
    intro y
    have h := tile_mul (tile b x) y
    push_cast at h
    rw [h, add_comm, Pi.add_apply, zcast_apply]
    unfold ψ
    rw [dz_add_intCast]


/-- Logarithmic depth, used away from lattice points. -/
def depth (v : V) := -Real.log (dstar v)

lemma depth_eq (v : V) : depth v = -Real.log (dstar v) := by rfl

lemma depth_nonneg (v : V) : 0 ≤ depth v :=
  neg_nonneg.mpr (Real.log_nonpos (dstar_nonneg _)
    ((dstar_le _).trans ((dlat_le_half _).trans (by norm_num))))

lemma exp_neg_depth (v : V) (hv : 0 < dlat v) :
    Real.exp (-depth v) = dstar v := by
  rw [depth_eq, neg_neg, Real.exp_log ((dstar_pos _).mpr hv)]

@[simp] lemma depth_add_zcast (v : V) (z : Z) : depth (v + zcast z) = depth v := by
  simp [depth]

@[simp] lemma depth_frac (v : V) : depth (frac v) = depth v := by
  rw [frac_def, sub_eq_add_neg, ← map_neg, depth_add_zcast]

private lemma depth_sq_le (v : V) : depth v ^ 2 ≤ ψ (v 0) + ψ (v 1) := by
  rw [depth_eq, neg_sq, dstar_eq]
  unfold ψ
  split
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma depth_tile (b : V) (hd : Deno 3 b) (j : ℕ) :
    avg (fun x : Sq (2^j) => depth (tile b x)^2) ≤ 72 := by
  refine (avg_mono fun _ => depth_sq_le _).trans ?_
  rw [avg_add]
  exact (add_le_add (psi_grid b hd j 0) (psi_grid b hd j 1)).trans (by norm_num)


lemma depth_tile_double (b : V) (hd : Deno 3 b) (j : ℕ) :
    avg (fun x : Sq (2^j) => depth ((2:ℝ) • tile b x)^2) ≤ 72 := by
  refine (avg_mono fun _ => depth_sq_le _).trans ?_
  rw [avg_add]
  exact (add_le_add (psi_grid_double b hd j 0) (psi_grid_double b hd j 1)).trans (by norm_num)

open scoped MatrixGroups

lemma depth_move (g : SL(2,ℤ)) (j : ℕ) :
    avg (fun x : Sq (2^j) => depth ((g:SL(2,ℝ)) • tile third x)^2) ≤ 72 := by
  obtain ⟨e,he⟩ := tile_move (n := 2^j) g third
  have h := depth_tile _ (third_deno.move g).frac j
  rw [← avg_relabel e] at h
  refine le_trans (avg_mono fun x => ?_) h
  rw [← he, depth_frac]

lemma depth_move_double (g : SL(2,ℤ)) (j : ℕ) :
    avg (fun x : Sq (2^j) => depth ((2:ℝ) • (g:SL(2,ℝ)) • tile third x)^2) ≤ 72 := by
  obtain ⟨e,he⟩ := tile_move (n := 2^j) g third
  have h := depth_tile_double _ (third_deno.move g).frac j
  rw [← avg_relabel e] at h
  refine le_trans (avg_mono fun x => ?_) h
  rw [← he, frac_def, smul_sub, two_smul ℝ (zcast _), ← map_add,
    sub_eq_add_neg, ← map_neg, depth_add_zcast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
