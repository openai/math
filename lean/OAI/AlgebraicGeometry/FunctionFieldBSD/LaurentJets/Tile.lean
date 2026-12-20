module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Inflate
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Tiling jets

Write an inflated-size jet uniquely in terms of q² smaller jets.
This describes Frobenius pushforward. Vertically we tile using x,t;
on bands we tile using x/t,t. A carry bit relates the two conventions
(with the same indexing of the little tiles throughout).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

namespace Jet

variable {k S : Type} [Field k] {d : ℕ} {w : Option ℕ}
variable {z z' : Jet k S d w} {i j : ℤ}


/-- Digits of the x,t degrees. -/
abbrev Digit (q : ℕ) := Fin q × Fin q

namespace Digit

variable {q : ℕ}

/-- Carry into the total-degree exponent. -/
def carry (p : Digit q) : ℤ :=
  if q ≤ p.1.val + p.2.val then 1 else 0

lemma carry_bounds (p : Digit q) : 0 ≤ p.carry ∧ p.carry ≤ 1 := by
  unfold carry; split <;> omega

def corr (p : Digit q) : Option ℕ → ℤ
  | none => 0
  | some _ => p.carry

/-- Chosen t offset. -/
def dy (p : Digit q) (w : Option ℕ) : ℤ := p.2 - q * p.corr w

@[simp] lemma dy_none (p : Digit q) : p.dy none = p.2 := by simp [dy, corr]

lemma carry_rem (p : Digit q) : 0 ≤ (p.1 : ℤ) + p.2 - q * p.carry ∧
    (p.1 : ℤ) + p.2 - q * p.carry < q := by
  unfold carry; split <;> simp only [mul_zero, mul_one] <;> omega

lemma total_bounds (p : Digit q) (b : ℕ) :
    0 ≤ (p.1 : ℤ) + p.dy (some b) ∧ (p.1 : ℤ) + p.dy (some b) < q := by
  rw [dy, corr, ← add_sub_assoc]
  exact p.carry_rem

lemma dy_lt (p : Digit q) (w : Option ℕ) : p.dy w < q := by
  cases w with
  | none => rw [dy_none]; omega
  | some b => have := p.total_bounds b; omega

lemma pos (p : Digit q) (w : Option ℕ) : Pos (grow q w) p.1 (p.dy w) := by
  cases w with
  | none => exact pos_none.mpr (by omega)
  | some b => exact pos_some.mpr ⟨by omega, (p.total_bounds b).1⟩

lemma mod_x (p : Digit q) (a : ℤ) : (q*a + p.1) % (q : ℤ) = p.1 := by
  rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

lemma mod_y (p : Digit q) (w : Option ℕ) (a : ℤ) :
    (q*a + p.dy w) % (q : ℤ) = p.2 := by
  rw [Int.mul_add_emod_self_left, dy, Int.sub_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)]

end Digit

variable (q : ℕ) [NeZero q]

private lemma qpos' : 0 < (q : ℤ) := by have := NeZero.ne q; omega

lemma exists_digit (w : Option ℕ) (i j : ℤ) :
    ∃ (p : Digit q) (a b : ℤ), i = q*a + p.1 ∧ j = q*b + p.dy w := by
  let digit (n : ℤ) : Fin q :=
    ⟨(n % (q : ℤ)).toNat, by
      have := Int.emod_lt_of_pos n (qpos' q)
      have := qpos' q
      omega⟩
  let p : Digit q := (digit i, digit j)
  have hd (n : ℤ) : n = q * (n / q) + digit n := by
    dsimp [digit]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (qpos' q).ne'),
      add_comm, Int.emod_add_mul_ediv]
  refine ⟨p, i/q, j/q + p.corr w, hd i, ?_⟩
  rw [mul_add, Digit.dy]
  have : j = q * (j / q) + p.2 := hd j
  omega

private lemma scale_le (m a : ℤ) {r : ℤ} (hr : 0 ≤ r) (hr' : r < q) :
    q*m ≤ q*a + r ↔ m ≤ a := by
  constructor
  · intro h
    by_contra! hn
    have := mul_le_mul_of_nonneg_left (show a+1 ≤ m by omega) (qpos' q).le
    rw [mul_add, mul_one] at this
    omega
  · intro h
    exact (mul_le_mul_of_nonneg_left h (qpos' q).le).trans (le_add_of_nonneg_right hr)

private lemma scale_box (n : ℕ) (a : ℤ) {r : ℤ} (hr : 0 ≤ r) (hr' : r < q) :
    (0 ≤ q*a + r ↔ 0 ≤ a) ∧ (q*a + r < ((q*n : ℕ) : ℤ) ↔ a < n) := by
  exact ⟨by simpa using scale_le q 0 a hr hr',
    by rw [Nat.cast_mul]; exact lt_iff_lt_of_le_iff_le (scale_le q _ _ hr hr')⟩

lemma box_tile (p : Digit q) (a b : ℤ) :
    Box (q*d) (grow q w) (q*a + p.1) (q*b + p.dy w) ↔ Box d w a b := by
  have hx := scale_box q d a (r := p.1) (by omega) (by omega)
  cases w with
  | none =>
    rw [grow, box_none, box_none, hx.1, hx.2]
  | some width =>
    have ht := p.total_bounds width
    have hy := scale_box q width (a+b) ht.1 ht.2
    rw [grow, box_some, box_some, hx.1, hx.2,
      add_add_add_comm, ← mul_add, hy.1, hy.2]

private def tileL :
    (Digit q → Jet k S d w) →ₗ[k] Jet k S (q*d) (grow q w) where
  toFun f := ∑ p : Digit q, mono p.1 (Digit.dy p w) * boost q (f p)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, map_smul, mul_smul_comm, RingHom.id_apply, Finset.smul_sum]

private lemma cf_tileL (p : Digit q) (a b : ℤ) (f : Digit q → Jet k S d w) :
    cf (q*a + p.1) (q*b + p.dy w) (tileL q f) = cf a b (f p) := by
  by_cases hp : Box d w a b
  swap
  · rw [cf_zero_of_not_box hp, cf_zero_of_not_box (mt (box_tile q p a b).mp hp)]
  have hx := (box_tile q p a b).mpr hp
  simp only [tileL, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  rw [Finset.sum_eq_single p]
  · rw [cf_mono_mul (p.pos w) hx, add_sub_cancel_right, add_sub_cancel_right, cf_boost_scaled]
  · intro p' _ hn
    rw [cf_mono_mul (p'.pos w) hx]
    by_contra he
    obtain ⟨a',b',ha,hb⟩ := scaled_of_cf_boost q he
    rw [sub_eq_iff_eq_add] at ha hb
    have : (p.1 : ℤ) = p'.1 := by rw [← p.mod_x a, ha, Digit.mod_x]
    have : (p.2 : ℤ) = p'.2 := by rw [← p.mod_y w b, hb, Digit.mod_y]
    exact hn (Prod.ext (by omega) (by omega))
  · simp

private lemma tileL_bijective :
    Function.Bijective
      (tileL q : (Digit q → Jet k S d w) → Jet k S (q*d) (grow q w)) := by
  constructor
  · intro f g he
    exact funext fun p ↦ ext fun a b ↦ by rw [← cf_tileL q, he, cf_tileL]
  intro z
  let c (p : Digit q) (a b : ℤ) := cf (q*a+p.1) (q*b+p.dy w) z
  have hc (p : Digit q) : Bounded d w (c p) := by
    obtain ⟨m,hm⟩ := z.bdd_cf
    refine ⟨m/q, fun a b _ he ↦ ?_⟩
    have h := hm (q*a+p.1) (q*b+p.dy w) he
    have := p.dy_lt w
    apply Int.lt_add_one_iff.mp
    rw [Int.ediv_lt_iff_lt_mul (qpos' q)]
    rw [mul_comm, mul_add, mul_one]
    omega
  refine ⟨fun p ↦ ofCf (c p), ext_box fun i j hp ↦ ?_⟩
  obtain ⟨p,a,b,rfl,rfl⟩ := exists_digit q w i j
  exact (cf_tileL q p a b _).trans (cf_ofCf (hc p) ((box_tile q p a b).mp hp))

/-- Interleave q² smaller jets. -/
@[no_expose] def tile :
    (Digit q → Jet k S d w) ≃ₗ[k] Jet k S (q*d) (grow q w) :=
  LinearEquiv.ofBijective (tileL q) (tileL_bijective q)

lemma tile_apply (f : Digit q → Jet k S d w) :
    tile q f = ∑ p : Digit q, mono p.1 (Digit.dy p w) * boost q (f p) := by rfl

lemma cf_tile (p : Digit q) (a b : ℤ) (f : Digit q → Jet k S d w) :
    cf (q*a + p.1) (q*b + p.dy w) (tile q f) = cf a b (f p) := cf_tileL q p a b f

lemma tile_mul (u : Jet k S d w) (f : Digit q → Jet k S d w) :
    tile q (fun p ↦ u * f p) = boost q u * tile q f := by
  rw [tile_apply, tile_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [map_mul, mul_left_comm]

lemma tile_cn_mul (c : S → k) (f : Digit q → Jet k S d w) :
    tile q (fun p ↦ cn c * f p) = cn c * tile q f := by
  rw [tile_mul, boost_cn]

lemma cf_tile_jet (p : Digit q) (a b : ℤ) (f : Digit q → Jet k S d) :
    cf (q*a + p.1) (q*b + p.2) (tile q f) = cf a b (f p) := by
  rw [← p.dy_none, cf_tile q p a b f]

private lemma tile_bound (D : Dir) (m : ℤ) (f : Digit q → Jet k S d w) :
    (tile q f).Bound D m ↔
      ∀ p a b, cf a b (f p) ≠ 0 → m ≤ D.wt (q*a + p.1) (q*b + p.dy w) := by
  constructor
  · intro h p a b he
    exact h (by rw [cf_tile q p a b]; exact he)
  · intro h i j he
    obtain ⟨p,a,b,rfl,rfl⟩ := exists_digit q w i j
    exact h p a b ((cf_tile q p a b f) ▸ he)

lemma vert_tile (m : ℤ) (f : Digit q → Jet k S d) :
    (tile q f).Vert (q*m) ↔ ∀ p, (f p).Vert m := by
  rw [Vert, tile_bound]
  simp only [Digit.dy_none, Dir.wt,
    scale_le q m _ (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Fin.isLt _))]
  rfl

lemma X_tile (m : ℤ) (f : Digit q → Jet k S d w) :
    (tile q f).X (q*m) ↔ ∀ p, (f p).X m := by
  rw [X, tile_bound]
  simp only [Dir.wt,
    scale_le q m _ (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Fin.isLt _))]
  rfl

private lemma hor_scale (m a b : ℤ) (p : Digit q) :
    q*m ≤ q*a + p.1 + (q*b + p.2) ↔ m - p.carry ≤ a+b := by
  have h := scale_le q m (a+b+p.carry) p.carry_rem.1 p.carry_rem.2
  rw [mul_add, mul_add] at h
  omega

lemma hor_tile (m : ℤ) (f : Digit q → Jet k S d) :
    (tile q f).Hor (q*m) ↔ ∀ p, (f p).Hor (m - p.carry) := by
  rw [Hor, tile_bound]
  simp only [Digit.dy_none, Dir.wt, hor_scale]
  rfl

/-- Tiling in both coordinate systems, compatible via the carry offset. -/
lemma paint_tile (m : ℤ) (b : ℕ) (f : Digit q → Jet k S d) :
    paint (q*b) (t (q*m) * tile q f) =
      tile q (fun p ↦ paint b (t (m+p.carry) * f p)) := by
  refine ext_box fun i j hp ↦ ?_
  obtain ⟨p,a,u,rfl,rfl⟩ := exists_digit q (some b) i j
  have h0 : Box d (some b) a u := (box_tile q p a u).mp hp
  have e : q*u + p.dy (some b) - q*m = q*(u-(m+p.carry)) + p.2 := by
    rw [Digit.dy, Digit.corr, mul_sub, mul_add]
    omega
  rw [cf_paint hp, cf_t_mul, cf_tile q p a u
    (fun p ↦ paint b (t (m+p.carry) * f p))]
  rw [cf_paint h0, cf_t_mul, e, cf_tile_jet q p _ _ f]

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
