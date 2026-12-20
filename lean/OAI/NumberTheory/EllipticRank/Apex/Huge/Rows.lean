module
public import OAI.NumberTheory.EllipticRank.Apex.Huge.Radii

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

theorem card_lt : Fintype.card (I e) ≤ dim (I e) + 1 := by simp [dim]

theorem tmin : 1 ≤ t e := by lcash [ssmall e] unfold [t]
theorem trim30 : 0 < 1-e.s^30 := by lcash [ssmall e]
theorem trim40 : 0 < 1-e.s^40 := by lcash [ssmall e]

namespace Target

variable {e} {Z : Sector (I e)} (T : Target e Z)

def A (k : T.Key) := (T.Ry/T.Rx k) ^ (dim (I e)+1) / t e ^ dim (I e)

theorem Amin (k : T.Key) : t e ≤ T.A k := by
  rw [A, le_div_iff₀ (pow_pos (t_pos e) _), ← pow_succ']
  apply pow_le_pow_left₀ (t_pos e).le
  refine le_trans ?_ (T.ratio_min k)
  lcash [ssmall e] unfold [t]

theorem prod_width :
    (1-e.s^30) * (∏ i, T.w i) ≤ t e ^ (Fintype.card (I e)) * ∏ i, T.side i := by
  refine (mul_le_mul_of_nonneg_right (trim e (card_lt e))
    (Finset.prod_nonneg fun _ _ => (T.w_pos _).le)).trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (trim40 e).le (T.w_pos _).le)
    (fun _ _ => T.side_lower _)

/-- Tile/destination mass ratio covers nearly `A*t`, with `A` the ACT load. -/
theorem relative (k : T.Key) :
    (1-e.s^30)^2 * (T.A k * t e) * Z.mass ≤ (T.tile k).mass := by
  have ta := (t_pos e).trans_le (T.Amin k)
  have dy := dens_pos (I e) (show 0 < T.Ry from over_pos _)
  calc
    _ = (T.A k * t e) * ((1-e.s^30) * ((1-e.s^30)*Z.mass)) := by ring
    _ ≤ (T.A k * t e) * ((1-e.s^30) * (dens (I e) T.Ry * ∏ i, T.w i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left T.target_upper (trim30 e).le)
        (mul_pos ta (t_pos e)).le
    _ = (T.A k * t e * dens (I e) T.Ry) * ((1-e.s^30) * ∏ i, T.w i) := by ring
    _ ≤ (T.A k * t e * dens (I e) T.Ry) * (t e ^ Fintype.card (I e) * ∏ i, T.side i) :=
      mul_le_mul_of_nonneg_left T.prod_width (mul_pos (mul_pos ta (t_pos e)) dy).le
    _ = dens (I e) (T.Rx k) * (∏ i, T.side i) := by
      rw [← mul_assoc]
      congr 1
      rw [A, dens, dens, div_pow]
      have : t e ^ dim (I e) = t e ^ Fintype.card (I e) * t e := by simp [dim,pow_succ]
      rw [this]
      have hy : 0 < T.Ry := over_pos _
      have := t_pos e
      field_simp
    _ ≤ _ := (T.tile_mass k).1

/-- Assign disjoint rows to tiles according to mass. Thus output capacity
per tile comparable to source capacity of that tile; and this meets ACT's
row requirement (`rows_ge`). -/
def rows (k : T.Key) := ⌊l e * (T.tile k).mass / Z.mass⌋₊

private theorem weaken (k : T.Key) :
    (1 - q e) * (1+t e) * (1+T.A k) + 1 ≤ (1-e.s^30)^2 * (T.A k * t e) := by
  have a : 4*e.s^30 ≤ q e := by lcash [ssmall e] unfold [q]
  have b : 10 ≤ q e * t e := by lcash [ssmall e] unfold [t,q]
  have a0 := T.Amin k
  have t0 := tmin e
  have g : 1 - q e/2 ≤ (1-e.s^30)^2 := by nlinarith only [a, sq_nonneg (e.s^30)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right g (mul_nonneg ((t_pos _).le.trans a0) (t_pos _).le))
  have qp : 0 ≤ q e := by unfold q; positivity
  linarith only [a0,t0,mul_nonneg qp (show 0 ≤ 1 + t e + T.A k by linarith),
    mul_le_mul_of_nonneg_right b ((t_pos _).le.trans a0)]

theorem rows_ge (k : T.Key) :
    (1 - q e) * l e * (1+t e) * (1+T.A k) ≤ T.rows k := by
  have h : _ ≤ l e * (T.tile k).mass / Z.mass := (le_div_iff₀ Z.mass_pos).mpr
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (T.relative k) (by positivity) :
      l e * ((1-e.s^30)^2 * (T.A k * t e)) * Z.mass ≤ _)
  have g := (mul_le_mul_of_nonneg_left (T.weaken k) (Nat.cast_nonneg (l e))).trans h
  have fl := Nat.lt_floor_add_one (l e * (T.tile k).mass / Z.mass)
  have : (1:ℝ) ≤ l e := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (l e))
  unfold rows
  linarith only [g,fl,this]

def rowMap : (Σ k, Fin (T.rows k)) ↪ Fin (m e Z) :=
  Nonempty.some (by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
    calc
      _ ≤ ∑ k, l e * (T.tile k).mass / Z.mass :=
        Finset.sum_le_sum fun k _ => Nat.floor_le
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.tile k).mass_pos.le) Z.mass_pos.le)
      _ ≤ m e Z := by
        rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ Z.mass_pos]
        exact (mul_le_of_le_one_right (Nat.cast_nonneg _) T.tiles_upper).trans (m_lower e Z))

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
