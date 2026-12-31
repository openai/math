module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Disk.Guard.Oval
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.WeightedPolynomials
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Disk.PolynomialRealization
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.TransferOfMeridianPolynomials
public import OAI.Analysis.AsymptoticField.KSet


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology
namespace HarmonicTransfer.Meridian.Disk.Guard
open Analysis.AsymptoticField
open scoped FastNormed FastCol FastAv

variable [Scale]

section Cone


variable {b k : ℕ}

/-- Derivative of `a V` along the normalized cone tangent (height one). -/
def test (c : 𝓡) (V : Bin k 𝓡) (r : 𝓡) : 𝓡 :=
  V.eval (r, 1) + r * fderiv 𝓡 V.eval (r, 1) (1, (2 * c)⁻¹)

theorem test_smul (c : 𝓡) (V : Bin k 𝓡) (α r : 𝓡) :
    test c (α • V) r = α * test c V r := by
  have e : (α • V : Bin k 𝓡).eval = _ := funext (Bin.eval_smul V α)
  rw [test, test, e, fderiv_const_mul (V.diff _)]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem curve_der {f : 𝓡 × 𝓡 → 𝓡} (df : Differentiable 𝓡 f)
    {g : 𝓡 → 𝓡 × 𝓡} {t} {v} (h : HasDerivAt g v t) :
    HasDerivAt (fun x => f (g x)) (fderiv 𝓡 f (g t) v) t :=
  (df _).hasFDerivAt.comp_hasDerivAt t h

theorem euler {c : 𝓡} (hc : c ≠ 0) (V : Bin k 𝓡) :
    test c V c = (1 + k / 2) * V.eval (c, 1) := by
  have d := hasDerivAt_id' (1 : 𝓡)
  have p := curve_der V.diff (((d.fun_pow 2).mul_const c).prodMk (d.mul_const 1))
  simp only [Bin.eval_scale] at p
  have e := p.unique ((d.fun_pow k).mul_const _)
  norm_num at e
  rw [show (2 * c, 1) = (2 * c) • ((1 : 𝓡), (2 * c)⁻¹) by
    ext <;> simp [-mul_inv_rev, hc], map_smul, smul_eq_mul] at e
  unfold test
  linear_combination e / 2

private theorem da (r : 𝓡) : HasDerivAt (fun t => r + t) 1 0 :=
  (hasDerivAt_id' (0 : 𝓡)).const_add r

private theorem dz (k : 𝓡) : HasDerivAt (fun t => 1 + k * t) k 0 := by
  simpa using ((hasDerivAt_id' (0 : 𝓡)).const_mul k).const_add 1

/-- Normalize the cone derivative to height one, using weighted homogeneity. -/
theorem scale_der (P : PolyB b 𝓡) (c r : 𝓡) {z : 𝓡} (hz : z ≠ 0) :
    fderiv 𝓡 P.stream (z ^ 2 * r, z) (1, (2 * c * z)⁻¹) =
      ∑ k, z ^ k.val * test c (P k) r := by
  unfold PolyB.stream
  rw [fderiv_fun_mul differentiableAt_fst (P.diff _), fderiv_fst]
  simp [-mul_inv_rev]
  unfold PolyB.eval
  rw [fderiv_fun_sum (fun k _ => (P k).diff _),
    sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Compare line derivatives at (r,1) with those at the scaled point.
  have da := da r
  have dz := dz (2 * c)⁻¹
  have eq := curve_der (P k).diff ((da.const_mul (z ^ 2)).prodMk (dz.const_mul z))
  simp only [Bin.eval_scale] at eq
  have e := eq.unique ((curve_der (P k).diff (da.prodMk dz)).const_mul _)
  simp only [mul_zero, add_zero, mul_one] at e
  have v : (z ^ 2, z * (2 * c)⁻¹) = z ^ 2 • ((1 : 𝓡), (2 * c * z)⁻¹) := by
    rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_inv_rev (2 * c), ← mul_assoc]
    simp [sq, hz]
  rw [v, map_smul, smul_eq_mul] at e
  have e0 := (P k).eval_scale z r 1
  rw [mul_one] at e0
  rw [test, e0]
  linear_combination r * e

variable {c h : 𝓡}

/-- Definiteness of the cone derivative. -/
def barrier (c h : 𝓡) (P : PolyB b 𝓡) : Prop :=
  ∀ {a z : 𝓡}, 0 ≤ a → Limited a → 0 < z → z ^ 2 = h⁻¹ ^ 2 + a / c →
    Fat (fderiv 𝓡 P.stream (a, z) (1, (2 * c * z)⁻¹))

@[fun_prop] theorem test_av (hc : Fat c) :
    AvReg (fun p : Bin k 𝓡 × 𝓡 => test c p.1 p.2) := by
  have := (fat_two.mul hc).inv.limited
  unfold test
  fun_prop (disch := simp)

def prev (b : ℕ) : Fin (b + 1) := ⟨b - 1, by omega⟩
private def lows (b : ℕ) := (Finset.univ.erase (Fin.last b)).erase (prev b)

omit [Scale] in
private theorem lows_lt {k : Fin (b + 1)} (hk : k ∈ lows b) : k.val < b - 1 := by
  simp [lows, prev, Fin.ext_iff] at hk
  omega

private def base (c : 𝓡) (W : Bin (b - 1) 𝓡) (P : PolyB b 𝓡) (v r : 𝓡) :=
  test c W r + ∑ k ∈ lows b, v ^ (b - 1 - k.val) * test c (P k) r

private theorem base_zero (c) (W : Bin (b - 1) 𝓡) (P : PolyB b 𝓡) (r) :
    base c W P 0 r = test c W r := by
  unfold base
  rw [Finset.sum_eq_zero, add_zero]
  intro k hk
  rw [zero_pow (Nat.sub_pos_of_lt (lows_lt hk)).ne', zero_mul]

private theorem split_der (hb : 0 < b) {P : PolyB b 𝓡} {Z : Bin b 𝓡}
    {W : Bin (b - 1) 𝓡} (ht : P (Fin.last b) = (-h ^ 2) • Z) (hw : P (prev b) = W)
    (c r : 𝓡) {z : 𝓡} (hz : z ≠ 0) :
    fderiv 𝓡 P.stream (z ^ 2 * r, z) (1, (2 * c * z)⁻¹) =
      z ^ (b - 1) * (base c W P z⁻¹ r - z * h ^ 2 * test c Z r) := by
  rw [scale_der P c r hz]
  have hp : prev b ∈ Finset.univ.erase (Fin.last b) := by simp [prev, Fin.ext_iff]; omega
  have zb : z ^ b = z ^ (b - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hb]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last b)),
    ← Finset.add_sum_erase _ _ hp, ht, hw]
  change z ^ b * test c ((-h ^ 2) • Z) r + (z ^ (b - 1) * test c W r + _) = _
  rw [test_smul, zb]
  have E : z ^ (b - 1) * ∑ k ∈ lows b, z⁻¹ ^ (b - 1 - k.val) * test c (P k) r =
      ∑ k ∈ lows b, z ^ k.val * test c (P k) r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← mul_assoc, inv_pow, ← div_eq_mul_inv]
    congr 1
    rw [div_eq_iff (pow_ne_zero _ hz), ← pow_add, Nat.add_sub_of_le (lows_lt hk).le]
  rw [base, mul_sub, mul_add, E]
  unfold lows
  ring

/-- Parameterize the cone by `u = 1 / (h z)`. Slope is the ratio `a / z²`. -/
private def slope (c u : 𝓡) := c * (1 - u ^ 2)

private theorem slope_mem (hc : Fat c) {u : 𝓡} (hu : u ∈ Icc (0 : 𝓡) 1) :
    slope c u ∈ Icc 0 c := by
  exact ⟨mul_nonneg hc.pos.le (sub_nonneg.mpr (pow_le_one₀ hu.1 hu.2)),
    mul_le_of_le_one_right hc.pos.le (sub_le_self _ (sq_nonneg _))⟩

private theorem cone_coord (hc : Fat c) (hh : Fat h) {a z : 𝓡}
    (ha : 0 ≤ a) (la : Limited a) (hz : 0 < z) (he : z ^ 2 = h⁻¹ ^ 2 + a / c) :
    Fat z ∧ ∃ u ∈ Icc (0 : 𝓡) 1, z⁻¹ = h * u ∧ a = z ^ 2 * slope c u := by
  have lb : h⁻¹ ≤ z := (sq_le_sq₀ hh.inv.pos.le hz.le).mp
    (he.symm ▸ le_add_of_nonneg_right (div_nonneg ha hc.pos.le))
  have lz : Limited (z ^ 2) := he.symm ▸ (hh.inv.limited.pow 2).add
    (by rw [div_eq_mul_inv]; exact la.mul hc.inv.limited)
  have fz : Fat z := by
    obtain l | l := le_total z 1
    · exact hh.inv.between limited_one lb l
    · exact hh.inv.between lz lb (le_self_pow₀ l (by decide))
  refine ⟨fz, h⁻¹ / z,
    ⟨(div_pos hh.inv.pos hz).le, (div_le_one hz).mpr lb⟩, by field_simp [hh.ne], ?_⟩
  calc
    _ = c * (z ^ 2 - h⁻¹ ^ 2) := by rw [he, add_sub_cancel_left]; field_simp [hc.ne]
    _ = _ := by unfold slope; field_simp

variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀]

/-- Uniform cone test, allowing weight b−1 to be prescribed independently. -/
theorem barrier_uniform {Z : Bin b 𝓡} (hb : 0 < b) (hc : Fat c)
    (hZ : Limited Z) (hz : Fat (-Z.eval (c, 1)))
    {P : 𝓡 × X → PolyB b 𝓡} (hP : AvReg P)
    {W : 𝓡 × X → Bin (b - 1) 𝓡} (hW : AvReg W)
    (hs : ∀ x, Limited x → ∀ r ∈ Icc 0 c, Fat (test c (W (0, x)) r))
    {R : 𝓡} (hR : Limited R) :
    ∀ᶠ h in aNhd (0 : 𝓡), Fat h → ∀ x, cmag x ≤ R →
      P (h, x) (Fin.last b) = (-h ^ 2) • Z →
      P (h, x) (prev b) = W (h, x) →
      barrier c h (P (h, x)) := by
  have endpt : Fat (-test c Z c) := by
    rw [euler hc.ne, ← mul_neg]
    refine Fat.mul ?_ hz
    have fb : Fat (b : 𝓡) := by simpa using fat_fixed (r := b) (by positivity)
    exact fat_one.add (fb.div fat_two)
  have lc := hc.limited
  obtain ⟨g, hg, eg⟩ := peel (f := fun p : 𝓡 × 𝓡 => test c Z (slope c p.2))
    (by unfold slope; fun_prop (disch := simp))
  -- Normalized derivative after dropping the (positive) endpoint contribution.
  -- Smooth up to h = 0 and u = 0.
  let F (p : 𝓡 × X × 𝓡) :=
    base c (W (p.1, p.2.1)) (P (p.1, p.2.1)) (p.1 * p.2.2) (slope c p.2.2) - p.1 * g (0, p.2.2)
  have hF : AvReg F := by
    unfold F base slope
    fun_prop (disch := simp)
  have I := aCompact_Icc (limited_zero (X := 𝓡)) limited_one
  have K := (aCompact_cmag (X := X) hR).prod I
  have H := K.uniform_aNhd (y := (0 : 𝓡)) (P := fun h p => Fat (F (h, p))) fun p hp => by
    have lp := K.limited hp
    have h0 : Fat (F (0, p)) := by
      simpa only [F, zero_mul, base_zero, sub_zero] using hs p.1 lp.fst _ (slope_mem hc hp.2)
    exact (av_tend hF (limited_zero.prod lp) rfl).eventually h0.eventually
  filter_upwards [H] with h H hh x hx ht hw a z ha la zpos he
  obtain ⟨fz, u, hu, invz, ea⟩ := cone_coord hc hh ha la zpos he
  rw [ea, split_der hb ht hw c _ fz.ne, invz]
  refine (fz.pow _).mul ?_
  have lhs : Fat (F (h, x, u) + z * h ^ 2 * (-test c Z c)) :=
    (H (x, u) ⟨hx, hu⟩).add ((fz.mul (hh.pow _)).mul endpt)
  have e : test c Z (slope c u) = test c Z c + u * g (0, u) := by
    simpa [slope] using eg 0 limited_zero u (I.limited hu)
  have cancel : z * h ^ 2 * u = h := by
    rw [show z * h ^ 2 * u = h * z * (h * u) by ring, ← invz]; field_simp
  rw [e, mul_add, ← mul_assoc _ u, cancel]
  unfold F at lhs
  rw [mul_neg] at lhs
  simpa only [sub_eq_add_neg, neg_add_rev, add_assoc] using lhs

/-! ## Passing the test by factors -/

/-- A good factor: positive, with nonnegative cone derivative (along a line). -/
def Positive (c r : 𝓡) (f : Plane → 𝓡) : Prop :=
  Fat (f (r, 1)) ∧ ∃ d, Limited d ∧ 0 ≤ d ∧
    HasDerivAt (fun t => f (r + t, 1 + (2 * c)⁻¹ * t)) d 0

namespace Positive
variable {r : 𝓡} {f g : Plane → 𝓡}

theorem const {α : 𝓡} (h : Fat α) : Positive c r (fun _ => α) := by
  exact ⟨h, 0, limited_zero, le_rfl, hasDerivAt_const _ _⟩

theorem mul (hf : Positive c r f) (hg : Positive c r g) :
    Positive c r (fun x => f x * g x) := by
  rcases hf with ⟨f0, d, lf, fp, df⟩
  rcases hg with ⟨g0, e, lg, gp, dg⟩
  refine ⟨f0.mul g0, _, (lf.mul g0.limited).add (f0.limited.mul lg),
    add_nonneg (mul_nonneg fp g0.pos.le) (mul_nonneg f0.pos.le gp), ?_⟩
  simpa only [mul_zero, add_zero] using df.fun_mul dg

theorem pow (hf : Positive c r f) (n : ℕ) :
    Positive c r (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const fat_one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem axis (hc : Fat c) : Positive c r Prod.snd := by
  have h := (fat_two.mul hc).inv
  exact ⟨fat_one, _, h.limited, h.pos.le, dz _⟩

theorem factor {s : 𝓡} (hs : Fat s) (hc : Fat c) (h : Fat (s - c)) (hr : r ∈ Icc 0 c) :
    Positive c r (fun x => s * x.2 ^ 2 - x.1) := by
  have lr := (aCompact_Icc limited_zero hc.limited).limited hr
  refine ⟨?_, _, (h.div hc).limited, (h.div hc).pos.le, ?_⟩
  · simp
    exact h.mono (hs.limited.sub lr) (sub_le_sub_left hr.2 _)
  have der := (((dz (2 * c)⁻¹).fun_pow 2).const_mul s).fun_sub (da r)
  simp only [mul_zero, add_zero, one_pow] at der
  convert der using 1
  norm_num
  field_simp [hc.ne]

theorem pass {V : Bin k 𝓡} (hf : Positive c r V.eval) (hc : Fat c) (hr : r ∈ Icc 0 c) :
    Fat (test c V r) := by
  have lr := (aCompact_Icc limited_zero hc.limited).limited hr
  rcases hf with ⟨h, d, l, p, der⟩
  have D := curve_der V.diff ((da r).prodMk (dz (2 * c)⁻¹))
  simp only [mul_zero, add_zero] at D
  rw [test, D.unique der]
  exact h.mono (h.limited.add (lr.mul l)) (le_add_of_nonneg_right (mul_nonneg hr.1 p))

end Positive

end Cone

section Leading

omit [Scale]

variable {R : Type*} [NontriviallyNormedField R]
variable {b d : ℕ} {f F g G : R × R → R}

/-! ## Leading terms -/

/-- Record a degree bound and the leading weighted term via the effect of
scaling. We use `t` near zero and the dilatation by `1/t`. -/
structure Lead (b : ℕ) (f F : R × R → R) : Prop where
  poly : IsPoly b f
  tends (x : R × R) : Tendsto (fun t => t ^ b * f (t⁻¹ ^ 2 * x.1, t⁻¹ * x.2))
    (𝓝[≠] (0 : R)) (𝓝 (F x))

namespace Lead

theorem add (hf : Lead b f F) (hg : Lead b g G) :
    Lead b (fun x => f x + g x) (fun x => F x + G x) :=
  ⟨hf.poly.add hg.poly, fun x => by simpa only [mul_add] using (hf.tends x).add (hg.tends x)⟩

theorem sub (hf : Lead b f F) (hg : Lead b g G) :
    Lead b (fun x => f x - g x) (fun x => F x - G x) :=
  ⟨hf.poly.sub hg.poly, fun x => by simpa only [mul_sub] using (hf.tends x).sub (hg.tends x)⟩

theorem mul (hf : Lead b f F) (hg : Lead d g G) :
    Lead (b + d) (fun x => f x * g x) (fun x => F x * G x) := by
  refine ⟨hf.poly.mul hg.poly, fun x => ((hf.tends x).mul (hg.tends x)).congr' ?_⟩
  exact Eventually.of_forall fun t => by beta_reduce; rw [pow_add, mul_mul_mul_comm]

theorem pow (hf : Lead b f F) (n : ℕ) :
    Lead (b * n) (fun x => f x ^ n) (fun x => F x ^ n) :=
  ⟨hf.poly.pow n, fun x => by simpa only [pow_mul, mul_pow] using (hf.tends x).pow n⟩

theorem const (c : R) : Lead 0 (fun _ => c) (fun _ => c) :=
  ⟨IsPoly.const _, fun _ => by simp⟩

theorem const_mul (c : R) (hf : Lead b f F) :
    Lead b (fun x => c * f x) (fun x => c * F x) := by
  simpa using (const c).mul hf

theorem homogeneous (hf : IsPoly b f)
    (he : ∀ t a z, f (t ^ 2 * a, t * z) = t ^ b * f (a, z)) :
    Lead b f f := by
  refine ⟨hf, fun x => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  rw [he, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht), one_mul]

theorem fst : Lead (R := R) 2 Prod.fst Prod.fst :=
  homogeneous IsPoly.fst (by simp)

theorem snd : Lead (R := R) 1 Prod.snd Prod.snd :=
  homogeneous IsPoly.snd (by simp)

theorem bin (V : Bin b R) : Lead b V.eval V.eval :=
  homogeneous (V.isPoly le_rfl) V.eval_scale

theorem raise (hf : Lead d f F) (h : d < b) : Lead b f (fun _ => 0) := by
  refine ⟨hf.poly.mono h.le, fun x => ?_⟩
  have t : Tendsto (fun t : R => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have e := (t.pow (b - d)).mul (hf.tends x)
  simpa only [zero_pow (Nat.sub_pos_of_lt h).ne', zero_mul, ← mul_assoc,
    ← pow_add, Nat.sub_add_cancel h.le] using e

theorem polyB (P : PolyB b R) : Lead b P.eval (P (Fin.last b)).eval := by
  refine ⟨P.isPoly, fun x => ?_⟩
  unfold PolyB.eval
  simp only [Finset.mul_sum]
  let w := (P (Fin.last b)).eval x
  have e : (P (Fin.last b)).eval x = ∑ k, if k = Fin.last b then w else 0 := by simp [w]
  rw [e]
  refine tendsto_finsetSum _ fun k _ => ?_
  split
  · subst k
    exact (bin (P _)).tends x
  · rename_i hk
    have h : k.val < b := by simp only [Fin.ext_iff, Fin.val_last] at hk; omega
    exact ((bin (P k)).raise h).tends x

theorem add_low (hf : Lead b f F) (hg : IsPoly d g) (h : d < b) :
    Lead b (fun x => f x + g x) F := by
  rcases hg with ⟨P, rfl⟩
  simpa using hf.add ((polyB P).raise h)

theorem coeff [CharZero R] (hf : Lead d f F)
    {P : PolyB b R} (hP : P.eval = f) (h : d ≤ b) :
    (P ⟨d, by omega⟩).eval = F := by
  rcases hf.poly with ⟨Q, rfl⟩
  have e : P = Q.extend b :=
    PolyB.eval_injective (by rw [hP]; exact (funext (Q.eval_extend h)).symm)
  rw [e]
  simp only [PolyB.extend, le_refl, ↓reduceDIte]
  exact funext fun x => tendsto_nhds_unique ((polyB Q).tends x) (hf.tends x)

end Lead

theorem axis_zero (hb : 0 < b) {P : PolyB b R} {m n : ℕ}
    (hm : 1 < m) (hn : 1 < n) {f g : R → R}
    (hf : DifferentiableAt R f 0) (hg : DifferentiableAt R g 0)
    (e : ∀ t, P.eval (0, t) = f t * t ^ m + g t * t ^ n) :
    P 0 0 = 0 ∧ P ⟨1, by omega⟩ 0 = 0 := by
  have hm0 := zero_pow (M₀ := R) (by omega : m ≠ 0)
  have hn0 := zero_pow (M₀ := R) (by omega : n ≠ 0)
  refine ⟨?_, ?_⟩
  · rw [← P.eval_origin]
    simpa only [hm0, hn0, mul_zero, add_zero] using! e 0
  rw [← P.axial_origin hb]
  have hd := P.axial_axis
  rw [funext e] at hd
  rw [hd.unique ((hf.hasDerivAt.fun_mul (hasDerivAt_pow m _)).fun_add
    (hg.hasDerivAt.fun_mul (hasDerivAt_pow n _)))]
  simp [hm0, hn0, zero_pow (show m - 1 ≠ 0 by omega), zero_pow (show n - 1 ≠ 0 by omega)]

end Leading

section Family

/-! ## Disk family -/

structure Split (b : ℕ) where
  big : 200 ≤ b
  c : 𝓡
  Z : Bin b 𝓡
  r : 𝓡
  s : 𝓡
  C : Bin (b - 4) 𝓡
  hc : Fat c
  cone_le : c ≤ 1
  hZ : Limited Z
  signZ : Fat (-Z.eval (c, 1))
  hr : Fat r
  hs : Fat s
  gapr : Fat (r - c)
  gaps : Fat (s - c)
  hC : Limited C
  factor (a z) : Z.eval (a, z) = ((r * z ^ 2 - a) * (s * z ^ 2 - a)) * C.eval (a, z)

namespace Split
variable {b d : ℕ} (S : Split b)

/-- Oval polynomial; its relevant component is at scale δ about (1,1). -/
def Q (δ : 𝓡) (l : Tone) (x : Plane) :=
  (S.r * (x.2 - 1) ^ 2 - (x.1 - 1)) * (S.s * (x.2 - 1) ^ 2 - (x.1 - 1)) +
    ((x.2 - 1) ^ 2 - δ ^ 2 * (1 + l.1))

def Q₄ (x : Plane) := (S.r * x.2 ^ 2 - x.1) * (S.s * x.2 ^ 2 - x.1)

def unshift (δ : 𝓡) (x : Plane) := (δ⁻¹ * (x.1 - 1), δ⁻¹ * (x.2 - 1))

def shape (l : Tone) (t : 𝓡) := 1 - l.2.1 - l.2.2 * t

/-- Low terms, including disk perturbation `p`. -/
def low (δ : 𝓡) (l : Tone) (p : PolyB d 𝓡) (x : Plane) :=
  let t := δ⁻¹ ^ 2 * S.Q δ l x
  (S.Q δ l x * x.1) *
    (cpi * shape l t + t ^ 2 * p.eval (unshift δ x))

/-- Add the sub-leading barrier. -/
def lower (δ : 𝓡) (l : Tone) (p : PolyB d 𝓡) (x : Plane) :=
  S.Q δ l x ^ 3 * x.2 ^ (b - 13) + S.low δ l p x

/-- Formula for divided target: add the guard term. -/
def F (δ h : 𝓡) (l : Tone) (p : PolyB d 𝓡) (x : Plane) :=
  -h ^ 2 * (S.Q δ l x * S.C.eval x) + S.lower δ l p x

/-- Disk target family as coefficient vectors. Knobs `l` are to be chosen later
as functions of δ (disk scale) and h (reciprocal cone height). -/
def family (δ h : 𝓡) (l : Tone) (p : PolyB d 𝓡) :=
  extractPoly b (S.F δ h l p)

section Algebra

variable (δ h : 𝓡) (l : Tone) (p : PolyB d 𝓡)

theorem Q_lead : Lead 4 (S.Q δ l) S.Q₄ := by
  have ha : Lead 2 (fun x : Plane => x.1 - 1) Prod.fst := by
    simpa [sub_eq_add_neg] using Lead.fst.add_low (IsPoly.const (b := 0) (-1 : 𝓡)) (by decide)
  have hz : Lead 1 (fun x : Plane => x.2 - 1) Prod.snd := by
    simpa [sub_eq_add_neg] using Lead.snd.add_low (IsPoly.const (b := 0) (-1 : 𝓡)) (by decide)
  have term := fun r => ((hz.pow 2).const_mul r).sub ha
  exact ((term S.r).mul (term S.s)).add_low ((hz.pow 2).poly.sub (IsPoly.const _)) (by decide)

theorem low_poly : IsPoly ((4 + 2) + (8 + d)) (S.low δ l p) := by
  have hp : IsPoly d (fun x => p.eval (unshift δ x)) := by
    simpa only [mul_one, unshift] using p.isPoly.comp (d := 1)
      ((IsPoly.fst.sub (IsPoly.const 1)).const_mul δ⁻¹)
      ((IsPoly.snd.sub (IsPoly.const 1)).const_mul δ⁻¹)
  have hq := (S.Q_lead δ l).poly
  have t := hq.const_mul (δ⁻¹ ^ 2)
  exact (hq.mul IsPoly.fst).mul
    ((((IsPoly.const _).sub (t.const_mul _)).const_mul cpi).mono (by omega) |>.add
      ((t.pow 2).mul hp))

variable (hd : d + 30 ≤ b)
include hd

theorem lower_lead : Lead (b - 1) (S.lower δ l p) (fun x => S.Q₄ x ^ 3 * x.2 ^ (b - 13)) := by
  have w := ((S.Q_lead δ l).pow 3).mul (Lead.snd.pow (b - 13))
  rw [show 4 * 3 + 1 * (b - 13) = b - 1 by omega] at w
  exact w.add_low (S.low_poly δ l p) (by omega)

theorem F_lead : Lead b (S.F δ h l p) (fun x => -h ^ 2 * (S.Q₄ x * S.C.eval x)) := by
  have w := ((S.Q_lead δ l).mul (Lead.bin S.C)).const_mul (-h ^ 2)
  rw [show 4 + (b - 4) = b by omega] at w
  exact w.add_low (S.lower_lead δ l p hd).poly (by omega)

theorem family_eval : (S.family δ h l p).eval = S.F δ h l p :=
  funext (S.F_lead δ h l p hd).poly.eval_extract

theorem family_top : S.family δ h l p (Fin.last b) = (-h ^ 2) • S.Z := by
  apply Bin.eval_injective (k := b)
  refine ((S.F_lead δ h l p hd).coeff (S.family_eval δ h l p hd) le_rfl).trans ?_
  funext ⟨a, z⟩
  rw [Bin.eval_smul, S.factor]
  rfl

theorem family_pass (r) (hr : r ∈ Icc 0 S.c) :
    Fat (test S.c (S.family δ 0 l p (prev b)) r) := by
  refine Positive.pass ?_ S.hc hr
  have e : (S.family δ 0 l p).eval = S.lower δ l p := by
    rw [S.family_eval δ 0 l p hd]; ext; simp [F]
  have e' : (S.family δ 0 l p (prev b)).eval = fun x => S.Q₄ x ^ 3 * x.2 ^ (b - 13) :=
    (S.lower_lead δ l p hd).coeff e (by omega)
  rw [e']
  have r1 := Positive.factor S.hr S.hc S.gapr hr
  have r2 := Positive.factor S.hs S.hc S.gaps hr
  exact ((r1.mul r2).pow _).mul ((Positive.axis S.hc).pow _)

theorem family_axis :
    S.family δ h l p 0 0 = 0 ∧ S.family δ h l p ⟨1, by omega⟩ 0 = 0 := by
  have dq : DifferentiableAt 𝓡 (fun z => S.Q δ l (0, z)) 0 := by unfold Q; fun_prop
  refine axis_zero (m := b - 4) (n := b - 13) (by omega) (by omega) (by omega)
    ((dq.mul_const (S.C 0)).const_mul (-h ^ 2)) (dq.pow 3) ?_
  intro t
  rw [S.family_eval δ h l p hd, F, Bin.eval_axis, lower, low]
  simp only [mul_zero, zero_mul, add_zero, Pi.pow_apply, mul_assoc]

end Algebra

section Regularity

variable {δ : 𝓡} {l : 𝓡 → Tone}

theorem family_av (hδ : Fat δ) (hl : AvReg l) :
    AvReg (fun p : 𝓡 × PolyB d 𝓡 => S.family δ p.1 (l p.1) p.2) := by
  apply avReg_extractPoly
  have hr := S.hr.limited
  have hs := S.hs.limited
  have hC := S.hC
  have ld := hδ.limited
  have li := hδ.inv.limited
  unfold Function.uncurry F lower low Q shape unshift
  dsimp only
  fun_prop (disch := simp)

theorem family_barrier (hd : d + 30 ≤ b) (hδ : Fat δ) (hl : AvReg l)
    {R : 𝓡} (hR : Limited R) :
    ∀ᶠ h in aNhd (0 : 𝓡), Fat h → ∀ p : PolyB d 𝓡, cmag p ≤ R →
      barrier S.c h (S.family δ h (l h) p) := by
  let P (p : 𝓡 × PolyB d 𝓡) := S.family δ p.1 (l p.1) p.2
  have hP : AvReg P := S.family_av hδ hl
  have hW : AvReg (fun p => P p (prev b)) := by fun_prop
  filter_upwards [barrier_uniform (by omega) S.hc S.hZ S.signZ hP hW
    (fun x _ => S.family_pass δ (l 0) x hd) hR] with h H hh p hp
  exact H hh p hp (S.family_top _ _ _ _ hd) rfl

theorem family_target (hd : d + 30 ≤ b) (hδ : Fat δ) (hl : AvReg l)
    {h : 𝓡} (hh : Limited h) {P : 𝓡 → PolyB d 𝓡}
    (hP : AvReg P) (hr : Regular P) (hp : Function.Periodic P 1) (lp : ∀ t, Limited (P t)) :
    Avg.Target (fun t => S.family δ h (l h) (P t)) 0 := by
  have av := S.family_av (d := d) hδ hl
  have r : Regular (fun t => (h, P t)) := by fun_prop
  exact {
    pos := by omega
    reg := av.regOn.comp (f := fun t => (h, P t)) r (fun {t} _ => hh.prod (lp t))
    avr := av.comp (f := fun t => (h, P t)) (by fun_prop (disch := assumption))
    period := fun t => congrArg (S.family δ h (l h)) (hp t)
    constant := fun t => (S.family_axis δ h (l h) (P t) hd).1
    linear := fun t => (S.family_axis δ h (l h) (P t) hd).2
  }

end Regularity

/-! ## Calibration -/

abbrev Space := (Plane × Tone) × Plane

/-- Oval function at disk scale, after cancellation to extend through δ = 0. -/
def R (p : Space) :=
  let δ := p.1.1.1; let l := p.1.2; let x := p.2
  (δ * S.r * x.2 ^ 2 - x.1) * (δ * S.s * x.2 ^ 2 - x.1) + x.2 ^ 2 - (1 + l.1)

/-- Background stream (target without disk perturbation, multiplied by the
variable `a`) at disk scale, with `π R` factored out.
See `normalized` below. -/
def K (p : Space) :=
  let δ := p.1.1.1; let h := p.1.1.2; let l := p.1.2; let y := shift δ p.2
  y.1 ^ 2 * shape l (S.R p) +
    cpi⁻¹ * y.1 * (-h ^ 2 * S.C.eval y + (δ ^ 2 * S.R p) ^ 2 * y.2 ^ (b - 13))

@[fun_prop] theorem R_av : AvReg S.R := by
  have hr := S.hr.limited
  have hs := S.hs.limited
  unfold R
  dsimp only
  fun_prop (disch := simp)

@[local fun_prop] theorem shift_av : AvReg (fun p : 𝓡 × Plane => shift p.1 p.2) := by
  unfold shift
  have : Limited ((1, 1) : Plane) := limited_one.prod limited_one
  fun_prop (disch := assumption)

theorem K_av : AvReg S.K := by
  have hC := S.hC
  have : Limited cpi⁻¹ := (fat_fixed Real.pi_pos).inv.limited
  unfold K shape
  dsimp only
  fun_prop (disch := simp)

theorem R_zero (l x) : S.R ((0, l), x) = q x - l.1 := by
  simp [R, q, rsq]
  ring

theorem K_zero (l x) : S.K ((0, l), x) = shape l (q x - l.1) := by
  simp [K, R_zero, shift]

theorem Q_shift (w l x) : S.Q w.1 l (shift w.1 x) = w.1 ^ 2 * S.R ((w, l), x) := by
  simp [Q, shift, R]
  ring

theorem normalized (hd : d + 30 ≤ b) (w : Plane) (hne : w.1 ≠ 0) (l x) (p : PolyB d 𝓡) :
    (S.family w.1 w.2 l p).stream (shift w.1 x) / w.1 ^ 2 =
      cpi * (S.R ((w, l), x) * S.K ((w, l), x)) +
      (shift w.1 x).1 ^ 2 * S.R ((w, l), x) ^ 3 * p.eval x := by
  have e : unshift w.1 (shift w.1 x) = x := by simp [shift, unshift, hne]
  rw [PolyB.stream, S.family_eval _ _ _ _ hd, F, lower, low, S.Q_shift w, e, inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ hne)]
  simp only [K]
  field_simp [cpi_pos.ne']
  ring

/-- Present the calibrated disk target family to the flexibility construction.
The parameters are δ and h; the chosen `l`, chart, remainder and weight are
smooth in them. The profile equation holds for *any* input perturbation `P`
of degree at most d (time-dependent). -/
theorem backdrop (hd : d + 30 ≤ b) {ε : 𝓡} (hε : Fat ε) :
    ∃ (l : Plane → Tone) (L : Backdrop), AvReg l ∧ L.Good ε ∧
      ∀ᶠ w in aNhd (0 : Plane), w.1 ≠ 0 → ∀ P : 𝓡 → PolyB d 𝓡,
        L.Profile w P w.1 (fun t => S.family w.1 w.2 (l w) (P t)) := by
  let a : 𝓡 := min (ε / 4) (1 / 16)
  have ha : Thin a :=
    ⟨(hε.div (fat_num 4)).min (fat_one.div (fat_num 16)), min_le_right ..⟩
  obtain ⟨l, φ, ψ, e, M, hl, _, hc, he, hM, start, near⟩ :=
    calibrate_factored ha S.R_av S.K_av S.R_zero S.K_zero
  let L : Backdrop :=
    { φ := fun w x => φ (w, x)
      ψ := fun w x => ψ (w, x)
      m := fun w x => cpi * e (w, x)
      w := fun w x => (shift w.1 (φ (w, x))).1 ^ 2 * M (w, x) ^ 3 }
  refine ⟨l, L, hl, ⟨hc.fwd, hc.bwd, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change AvReg (fun p => cpi * e p)
    fun_prop (disch := simp)
  · change AvReg (fun p => (shift p.1.1 (φ p)).1 ^ 2 * M p ^ 3)
    have := hc.fwd
    fun_prop (disch := simp)
  · intro x hx
    exact ⟨(hc.start x hx).1, (hc.start x hx).2, by simp [L, start x hx, shift]⟩
  · filter_upwards [hc.near] with w hw x hx
    obtain ⟨i, j, k, h⟩ := hw x hx
    refine ⟨i, j, k, fun h' => h ?_⟩
    rcases h' with q|q
    · have : a ≤ ε / 4 := min_le_left ..
      linarith [hε.pos, neg_le_abs (Disk.q x)]
    · unfold Disk.q
      linarith [ha.small, le_abs_self (rsq x - 1)]
  · filter_upwards [near] with w hw hne P t _ x hx
    obtain ⟨i, j⟩ := hw x hx
    simp only [L]
    rw [S.normalized hd w hne, i, j]
    ring

end Split

end Family

end HarmonicTransfer.Meridian.Disk.Guard

/-! ## Getting the split

Peel off two factors beyond a negative cone slope.
-/

open Filter Set
open scoped Topology ContDiff

namespace HarmonicTransfer.Meridian

open Analysis.AsymptoticField Disk
open scoped FastNormed FastCol FastAv
variable [Scale] {k : ℕ}

namespace Bin

private theorem limsum {ι : Type} (s : Finset ι) {f : ι → Bin k 𝓡} (h : ∀ i, Limited (f i)) :
    Limited (∑ i ∈ s, f i) :=
  Finset.sum_induction f Limited (fun _ _ => Limited.add) limited_zero (fun i _ => h i)

private theorem eval_sum {ι : Type} (s : Finset ι) (f : ι → Bin k 𝓡) (x) :
    Bin.eval (∑ i ∈ s, f i) x = ∑ i ∈ s, (f i).eval x := by
  simp_rw [eval, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem peel {d : ℕ} (hk : d + 2 = k) {P : Bin k 𝓡} (hp : Limited P)
    {r : 𝓡} (hr : Limited r) (root : P.eval (r, 1) = 0) :
    ∃ Q : Bin d 𝓡, Limited Q ∧ ∀ a z, P.eval (a, z) = (a - r * z ^ 2) * Q.eval (a, z) := by
  let q (i : Fin (k / 2 + 1)) (j : Fin i.val) : Bin d 𝓡 :=
    Pi.single (⟨j.val, by omega⟩ : Fin (d / 2 + 1)) (P i * r ^ (i.val - 1 - j.val))
  refine ⟨∑ i, ∑ j, q i j, limsum _ (fun i => limsum _ (fun j => ?_)), ?_⟩
  · refine limited_pi.mpr fun n => ?_
    simp only [q, Pi.single_apply]
    split
    · exact (limited_pi.mp hp i).mul (hr.pow _)
    · exact limited_zero
  · intro a z
    have h : P.eval (z ^ 2 * r, z) = 0 := by simpa [root] using P.eval_scale z r 1
    rw [mul_comm _ r] at h
    rw [← sub_zero (P.eval _), ← h, eval, eval, ← Finset.sum_sub_distrib, eval_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← sub_mul, ← mul_sub, ← geom_sum₂_mul, ← Fin.sum_univ_eq_sum_range, eval_sum,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (q i j).eval (a, z) = P i * r ^
      (i.val - 1 - j.val) * a ^ j.val * z ^ (d - 2 * j.val) := by
      simp [eval, q, Pi.single_apply]
    rw [e, show d - 2 * j.val = 2 * (i.val - 1 - j.val) + (k - 2 * i.val) by omega]
    ring

end Bin

private theorem root_between (P : Bin k 𝓡) {a b : 𝓡} (h : a < b)
    (hs : P.eval (a, 1) < 0 ∧ 0 < P.eval (b, 1) ∨ 0 < P.eval (a, 1) ∧ P.eval (b, 1) < 0) :
    ∃ r, a < r ∧ r < b ∧ P.eval (r, 1) = 0 := by
  have reg : RegularOn (fun t => P.eval (t, 1)) (uIcc a b) := by unfold Bin.eval; fun_prop
  have iv := reg.ni.ivt
  rw [uIcc_of_le h.le] at iv
  obtain ⟨r, hr, e⟩ := iv (a := 0) (by
    rcases hs with s | s
    · exact mem_uIcc_of_le s.1.le s.2.le
    · exact mem_uIcc_of_ge s.2.le s.1.le)
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, e⟩
  all_goals rintro rfl; dsimp only at e; rw [e] at hs; simp at hs

/-- A robust negative sector before two robustly later factors. -/
theorem zon_split (hk : Even k) (hk' : 200 ≤ k) :
    ∃ c, ∀ᶠ Z in aNhd (zon 𝓡 k), ∃ S : Guard.Split k, S.c = c ∧ S.Z = Z := by
  obtain ⟨c, u, v, w, hc1, hc, cu, uv, vw, C, U, V, W⟩ := ZSphere.alternating hk hk'
  refine ⟨fixed c, ?_⟩
  have av (x : ℝ) : AvRegAt (fun Z : Bin k 𝓡 => Z.eval (fixed x, 1)) (zon 𝓡 k) := by
    have := limited_zon k
    fun_prop (disch := simp)
  have eq (x : ℝ) : Represents (fun _ => (zon ℝ k).eval (x, 1)) ((zon 𝓡 k).eval (fixed x, 1)) :=
    Bin.represents_eval (represents_zon k) ((represents_fixed x).prod Represents.one)
  have neg {x} (h : (zon ℝ k).eval (x, 1) < 0) :
      ∀ᶠ Z in aNhd (zon 𝓡 k), Fat (-Z.eval (fixed x, 1)) := by
    apply (av x).neg.tendsto.eventually (Fat.eventually _)
    rw [(eq x).neg.eq (represents_fixed _)]
    exact fat_fixed (neg_pos.mpr h)
  have pos : Fat ((zon 𝓡 k).eval (fixed v, 1)) := (eq v).eq (represents_fixed _) ▸ fat_fixed V
  filter_upwards [(limited_zon k).eventually, neg C, neg U, neg W,
    (av v).tendsto.eventually pos.eventually] with Z hZ cZ uZ wZ vZ
  have gap {x y : ℝ} (h : x < y) : Fat (fixed y - fixed x) := by
    rw [← fixed_sub]; exact fat_fixed (sub_pos.mpr h)
  obtain ⟨r, ru, rv, er⟩ := root_between Z (sub_pos.mp (gap uv).pos)
    (.inl ⟨neg_pos.mp uZ.pos, vZ.pos⟩)
  obtain ⟨s, sv, sw, es⟩ := root_between Z (sub_pos.mp (gap vw).pos)
    (.inr ⟨vZ.pos, neg_pos.mp wZ.pos⟩)
  have fr := (fat_fixed (hc.trans cu)).between (limited_fixed _) ru.le rv.le
  have fs := fr.between (limited_fixed _) (rv.trans sv).le sw.le
  obtain ⟨Q, hQ, eQ⟩ := Bin.peel (d := k - 2) (by omega) hZ fr.limited er
  rw [eQ, one_pow, mul_one] at es
  obtain ⟨T, hT, eT⟩ := Bin.peel (d := k - 4) (by omega) hQ fs.limited
    ((mul_eq_zero.mp es).resolve_left (sub_pos.mpr (rv.trans sv)).ne')
  have cone_le : fixed c ≤ 1 := by simpa using fixed_le.mpr hc1
  refine ⟨⟨hk', fixed c, Z, r, s, T, fat_fixed hc, cone_le, hZ, cZ, fr, fs,
    (gap cu).mono (fr.limited.sub (limited_fixed _)) (by gcongr),
    (gap (cu.trans uv)).mono (fs.limited.sub (limited_fixed _)) (by gcongr),
    hT, ?_⟩, rfl, rfl⟩
  intro a z
  rw [eQ, eT]
  ring

end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes
