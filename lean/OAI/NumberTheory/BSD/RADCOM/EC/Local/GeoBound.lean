module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Proj
import OAI.NumberTheory.RankCircuits.EC.Parameter
import OAI.NumberTheory.RankCircuits.EC.Addition
import OAI.NumberTheory.RankCircuits.EC.Metric
import OAI.NumberTheory.ShaFiniteness.Green.Local

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open OAI.NumberTheory.RankCircuits.EC

variable (E : Curve) {r : RP} {p : Nat.Primes}

public section
variable (r)

open Classical in
@[expose] def geoSlack : ℝ :=
  match r with
  | none => max 2 (E.geo.Cgeo : ℝ)
  | some p => if E.Good p then 1 else max 2 (E.geo.Cgeo : ℝ)

@[simp] theorem geoSlack_none : E.geoSlack none = max 2 (E.geo.Cgeo : ℝ) := rfl

theorem geoSlack_good (hp : E.Good p) : E.geoSlack (some p) = 1 := ite_eq_left hp

theorem one_le_geoSlack : 1 ≤ E.geoSlack r := by
  have h := E.Cgeo_ge.trans (le_max_right (2:ℝ) _)
  cases r with
  | none => exact h
  | some p => simp only [geoSlack]; split <;> [exact le_rfl; exact h]

theorem geoSlack_max : E.geoSlack r ≤ max 2 (E.geo.Cgeo : ℝ) := by
  cases r with
  | none => exact le_rfl
  | some p =>
    simp only [geoSlack]
    split
    · exact E.Cgeo_ge.trans (le_max_right ..)
    exact le_rfl

end

private theorem world_slack (v : Abs r) :
    ∃ w : World, (∀ x, w.v (algebraMap KB ℂ x) = v.abs x) ∧ E.geo.slack w = E.geoSlack r := by
  cases r with
  | none =>
    obtain ⟨_,h⟩ := v.exists_arch
    exact ⟨_, h, E.geo.slack_inf ..⟩
  | some p =>
    obtain ⟨_,h⟩ := v.exists_finite
    exact ⟨_, h, E.geo.slack_fin ..⟩

public section
variable (v : Abs r)

theorem geoSlack_coeff :
    v.abs E.a ≤ E.geoSlack r ∧ v.abs E.b ≤ E.geoSlack r := by
  obtain ⟨w,h,hs⟩ := E.world_slack v
  rw [← h, ← h, ← hs, map_intCast (algebraMap KB ℂ), map_intCast (algebraMap KB ℂ)]
  exact E.geo.v_coeff w

theorem greenV_le (P) : E.greenV v P ≤ E.geoSlack r := by
  obtain ⟨w,h,hs⟩ := E.world_slack v
  rw [E.greenV_eq v w h, ← hs]
  exact OAI.NumberTheory.ShaFiniteness.green_le ..

theorem greenV_xz (P : E.Point KB) :
    let u := E.greenV v P ^ 2 * max (v.abs P.toProj.x) (v.abs P.toProj.z ^ 2)
    u ≤ E.geoSlack r ∧ 1 ≤ E.geoSlack r * u := by
  obtain ⟨w,h,hs⟩ := E.world_slack v
  have ez : max (v.abs P.toProj.x) (v.abs P.toProj.z ^ 2) = max 1 (v.abs P.x) := by
    induction P using E.cases (F := KB) <;> simp [max_comm]
  rw [ez, E.greenV_eq v w h, ← hs, ← h, ← x_uc, ← x_uniform]
  exact OAI.NumberTheory.ShaFiniteness.green_xy ..

theorem greenV_xz_good (hp : E.Good p) (v : Abs (some p)) (P : E.Point KB) :
    E.greenV v P ^ 2 * max (v.abs P.toProj.x) (v.abs P.toProj.z ^ 2) = 1 := by
  obtain ⟨u,l⟩ := E.greenV_xz v P
  rw [E.geoSlack_good hp] at u l
  rw [one_mul] at l
  exact u.antisymm l

theorem greenV_y (P : E.Point KB) :
    E.greenV v P ^ 3 * v.abs P.toProj.y ≤ E.geoSlack r ^ 5 := by
  rcases eq_or_ne P 0 with rfl|hp
  · simpa using one_le_pow₀ (n := 5) (E.one_le_geoSlack r)
  have hy : P.toProj.y = P.y := by
    rw [← Point.affine_xy hp]
    rfl
  obtain ⟨w,h,hs⟩ := E.world_slack v
  rw [hy, E.greenV_of_ne _ hp, E.deltaV_eq v w h, ← hs, ← h, ← y_uc, ← y_uniform]
  exact (E.geo.delta_xy ..).2

theorem deltaV_proj (P : E.Point KB) :
    E.deltaV v P = E.greenV v P * v.abs P.toProj.z := by
  induction P using E.cases (F := KB) with
  | zero => simp
  | affine => rw [E.greenV_of_ne _ (E.affine_ne_zero _ _ _)]; simp

theorem greenV_chord (P Q : E.Point KB) :
    E.greenV v P ^ 2 * E.greenV v Q ^ 2 *
      v.abs (P.toProj.x * Q.toProj.z ^ 2 - Q.toProj.x * P.toProj.z ^ 2) =
    E.deltaV v (P + Q) * E.deltaV v (P - Q) := by
  induction P using E.cases (F := KB) with
  | zero =>
    rw [zero_add, zero_sub, deltaV_neg, deltaV_proj]
    simp
    ring
  | affine x y h =>
    induction Q using E.cases (F := KB) with
    | zero =>
      rw [add_zero, sub_zero, deltaV_proj]
      simp [sq]
    | affine u t e =>
      rw [E.greenV_of_ne _ (E.affine_ne_zero x y h), E.greenV_of_ne _ (E.affine_ne_zero u t e)]
      simpa using E.deltaV_chord v (E.affine_ne_zero x y h) (E.affine_ne_zero u t e)

theorem u_grid {P : E.Point KB} {n : ℕ} (h : P ∈ E.grid n) :
    E.uniform (E.uc P) ∈ OAI.NumberTheory.RankCircuits.EC.grid n := by
  rw [OAI.NumberTheory.RankCircuits.EC.mem_grid, ← map_nsmul, ← map_nsmul, E.mem_grid.mp h, map_zero, map_zero]

theorem deltaV_grid {P} {n : ℕ} (hn : 0 < n) (h : P ∈ E.grid n) (ne : P ≠ 0) :
    1 ≤ n * E.geoSlack r * E.deltaV v P := by
  obtain ⟨w,hw,hs⟩ := E.world_slack v
  rw [E.deltaV_eq v w hw, ← hs, mul_assoc]
  exact (E.geo.rho_grid w hn (E.u_grid h) (by simpa)).trans
    (mul_le_mul_of_nonneg_left (E.geo.delta_compare ..).2 (by positivity))

theorem deltaV_grid_good (hp : E.Good p) (v : Abs (some p))
    {P} {n : ℕ} (hn : ¬p.val ∣ n) (h : P ∈ E.grid n) (ne : P ≠ 0) :
    E.deltaV v P = 1 := by
  obtain ⟨g,hg⟩ := v.exists_finite
  rw [E.deltaV_eq _ _ hg, E.geo.delta_good g hp]
  exact E.geo.rho_grid_unit _ ((World.v_nat_unit g n).mpr hn) (E.u_grid h) (by simpa)

theorem deltaV_dyadic_good (hp : E.Good p) (v : Abs (some p))
    {P} (h : P ∈ E.dyadic) (ne : P ≠ 0) :
    E.deltaV v P = 1 := by
  obtain ⟨n,hn⟩ := h
  refine E.deltaV_grid_good hp v ?_ hn ne
  intro hd
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2)
    (lt_of_lt_of_le (by decide) hp.1) (p.property.dvd_of_dvd_pow hd)

end

private theorem geo_double (G : Geo) (w : World) (P : Pt) :
    G.delta w ((2:ℕ) • P) = w.v (2 * G.T.y P) * G.delta w P ^ 4 := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  have e := congrArg w.v (G.T.sigma_double u)
  rw [G.metric, map_add, ← two_nsmul, G.logN_nsmul, neg_mul, map_mul, AbsoluteValue.map_neg,
    map_pow, G.metric, mul_pow, ← mul_assoc, ← Real.exp_nat_mul] at e
  rw [show ((2:ℕ):ℝ)^2 = (4:ℕ) by norm_num] at e
  exact mul_right_cancel₀ (Real.exp_ne_zero _) e

private theorem geo_half (G : Geo) (w : World) {P : Pt}
    (hne : P ≠ 0) (h : (2:ℕ) • P = 0) :
    w.v (3 * G.T.x P ^ 2 + G.a) * G.delta w P ^ 4 = 1 := by
  have ht : IsOfFinAddOrder P := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, h⟩
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [two_nsmul] at h
  have e := congrArg w.v (G.T.eps_double hne h)
  rw [w.v_eps (by rw [map_add,h]), G.fits.A, map_mul, AbsoluteValue.map_neg, map_pow,
    G.metric, G.logN_tors _ ht, Real.exp_zero, mul_one] at e
  exact e.symm

public section
variable (v : Abs r)

theorem deltaV_double (P : E.Point KB) :
    E.deltaV v ((2:ℕ) • P) = v.abs (2 * P.y) * E.deltaV v P ^ 4 := by
  unfold deltaV
  rw [map_nsmul, map_nsmul, geo_double, y_uniform, y_uc, ← v.v_world,
    map_mul (algebraMap KB ℂ), map_ofNat]

theorem deltaV_half {P : E.Point KB} (hne : P ≠ 0) (h : (2:ℕ) • P = 0) :
    v.abs (3 * P.x ^ 2 + E.a) * E.deltaV v P ^ 4 = 1 := by
  rw [← v.v_world, map_add, map_mul (algebraMap KB ℂ), map_ofNat,
    map_pow, map_intCast, ← x_uc, ← x_uniform]
  exact geo_half E.geo _ (by simpa)
    (by rw [← map_nsmul, ← map_nsmul, h, map_zero, map_zero])

theorem half_y {P : E.Point KB} (h : (2:ℕ) • P = 0) : P.y = 0 := by
  have H : -P = P := (neg_eq_iff_add_eq_zero).mpr (by rwa [← two_nsmul])
  have J := Point.y_neg P
  rw [H] at J
  linear_combination J / 2

/-- Compatibility with rigidified doubling of twice the origin line.
If the scalar in Kummer coordinates is `h`, it has this absolute value. -/
theorem greenV_dup (P : E.Point KB) (h : KB)
    (hx : h * ((2:ℕ) • P).toProj.x =
      let X := P.toProj.x
      let U := P.toProj.z ^ 2
      (X ^ 2 - E.a * U ^ 2) ^ 2 - 8 * E.b * X * U ^ 3)
    (hz : h * ((2:ℕ) • P).toProj.z ^ 2 =
      let X := P.toProj.x
      let U := P.toProj.z ^ 2
      4 * U * (X ^ 3 + E.a * X * U ^ 2 + E.b * U ^ 3)) :
    E.greenV v ((2:ℕ) • P) ^ 2 = v.abs h * E.greenV v P ^ 8 := by
  rcases eq_or_ne P 0 with rfl|hp
  · have : h = 1 := by simpa using hx
    simp [this]
  have ex : P.toProj.x = P.x := by rw [← Point.affine_xy hp]; rfl
  have ez : P.toProj.z = 1 := by rw [← Point.affine_xy hp]; rfl
  have e := Point.on hp
  unfold On at e
  rw [E.greenV_of_ne _ hp]
  rcases eq_or_ne ((2:ℕ) • P) 0 with H|H
  · have eh : h = (3 * P.x ^ 2 + E.a) ^ 2 := by
      simp [H, ex, ez] at hx
      rw [E.half_y H] at e
      linear_combination hx + 8 * P.x * e
    rw [H, greenV_zero, eh, map_pow, ← E.deltaV_half v hp H, mul_pow, ← pow_mul]
  · have ez' : ((2:ℕ) • P).toProj.z = 1 := by rw [← Point.affine_xy H]; rfl
    have eh : h = (2 * P.y) ^ 2 := by
      simpa only [ez', ex, ez, one_pow, mul_one, ← e,
        show 4 * P.y ^ 2 = (2 * P.y) ^ 2 by ring] using hz
    rw [eh, E.greenV_of_ne _ H, deltaV_double, map_pow, mul_pow, ← pow_mul]

end
end OAI.NumberTheory.BSD.RADCOM.Curve
