module

public import OAI.NumberTheory.Langlands.MGL.Cat
public import OAI.NumberTheory.Langlands.MGL.BorelDelta
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.Uniformizer
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import Mathlib.Tactic.Abel

/-!
# Iwasawa cone arithmetic

The lattice of diagonal exponents, coordinatized instead by consecutive
differences and final coordinate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open MGL

variable {n : ℕ}

/-- Exponents lattice (consecutive-difference coordinates). -/
abbrev Grid (n : ℕ) := Fin n → ℤ

def cut (i : Fin n) : ℕ := i.val+1
lemma cut_pos (i : Fin n) : 0 < cut i := Nat.succ_pos _
lemma cut_le (i : Fin n) : cut i ≤ n := i.isLt

section
variable (r t : Grid n)

/-- Total degree (determinant valuation). -/
def deg : ℤ := ∑ i, cut i * r i

lemma deg_add : deg (r+t) = deg r + deg t := by
  simp only [deg, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma deg_single (i : Fin n) (c : ℤ) :
    deg (Pi.single i c) = cut i * c := by simp [deg, Pi.single_apply]

def vals (j : Fin n) : ℤ := ∑ i, if j ≤ i then r i else 0

lemma vals_zero : vals (0 : Grid n) = 0 := by funext j; simp [vals]

lemma vals_add : vals (r + t) = vals r + vals t := by
  funext j
  rw [Pi.add_apply, vals, vals, vals, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by split <;> simp

lemma vals_single (i : Fin n) (c : ℤ) (j : Fin n) :
    vals (Pi.single i c) j = if j ≤ i then c else 0 := by

  rw [vals, Fintype.sum_eq_single i, Pi.single_eq_same]
  intro k hk; simp [hk]

lemma vals_gap (i j : Fin n) (h : cut i = j.val) :
    vals r i - vals r j = r i := by
  unfold cut at h
  rw [vals, vals, ← Finset.sum_sub_distrib, Fintype.sum_eq_single i,
    ite_eq_left le_rfl, ite_eq_right (show ¬ j ≤ i by omega), sub_zero]
  intro k hk
  have : i ≤ k ↔ j ≤ k := by omega
  simp only [this, sub_self]

lemma vals_last (i : Fin n) (h : cut i = n) : vals r i = r i := by
  rw [vals, Fintype.sum_eq_single i, ite_eq_left le_rfl]
  intro k hk
  exact ite_eq_right (by unfold cut at h; omega)

lemma sum_vals : ∑ i, vals r i = deg r := by
  unfold vals; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (· ≤ i) = Finset.Iic i := by ext; simp
  rw [e, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
  rfl

lemma vals_bijective : Function.Bijective (vals (n := n)) := by
  let D (v : Grid n) i := if h : cut i < n then v i - v ⟨cut i,h⟩ else v i
  have e (r : Grid n) : D (vals r) = r := by
    funext i; dsimp [D]; split
    · exact vals_gap r i _ rfl
    · exact vals_last r i (by have := cut_le i; omega)
  constructor
  · exact Function.LeftInverse.injective e

  · intro v
    refine ⟨D v, ?_⟩
    funext i
    refine wellFounded_gt.induction (C := fun i => vals (D v) i = v i) i fun i ih => ?_
    have hh := congrFun (e (D v)) i
    change D _ i = D _ i at hh
    dsimp only [D] at hh
    split at hh
    · rename_i h
      have := ih ⟨cut i,h⟩ (Nat.lt_succ_self i.val)
      rw [this] at hh
      exact sub_left_inj.mp hh
    · exact hh

lemma deg_mono {r t : Grid n} (h : r ≤ t) : deg r ≤ deg t :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)

lemma vals_mono {r t : Grid n} (h : r ≤ t) : vals r ≤ vals t := fun _ =>
  Finset.sum_le_sum fun i _ => by split; exact h i; exact le_rfl

lemma finite_deg_le (a : Grid n) (b : ℤ) :
    Set.Finite {r | a ≤ r ∧ deg r ≤ b} := by
  refine (Set.Finite.pi' (fun i => Set.finite_Icc (a i) (a i + (b - deg a)))).subset ?_
  rintro r ⟨h,hb⟩
  intro i
  refine ⟨h i, ?_⟩
  have : cut i * (r i - a i) ≤ deg r - deg a := by
    rw [deg, deg, ← Finset.sum_sub_distrib, mul_sub]
    exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (h j) (by positivity))) (Finset.mem_univ i)
  have hi : (1:ℤ) ≤ cut i := by exact_mod_cast cut_pos i
  have hh : r i - a i ≤ deg r - deg a := le_trans (le_mul_of_one_le_left (sub_nonneg.mpr (h i)) hi) this
  omega

section Pad

variable (d : ℕ)

/-- Extend with zeroes. -/
def pad (d : ℕ) (r : Grid n) : Grid (n+d) := cat rfl r 0

lemma pad_apply (i : Fin n) : pad d r (i.castAdd d) = r i := cat_left _ _ _ _

lemma pad_zero : pad 0 r = r := funext (pad_apply r 0)

lemma pad_add : pad d (r+t) = pad d r + pad d t := by
  rw [pad, pad, pad, cat_add, add_zero]

lemma pad_single (i : Fin n) (c : ℤ) :
    pad d (Pi.single i c) = Pi.single (i.castAdd d) c := by
  apply cat_ext (rfl (a := n+d))
  · intro j
    simp [pad, Pi.single_apply, Fin.ext_iff]
  · intro j
    rw [pad, cat_right, Pi.single_eq_of_ne]
    · rfl
    · simp only [Ne, Fin.ext_iff, val_catR, Fin.val_castAdd]; omega

lemma vals_pad : vals (pad d r) = cat rfl (vals r) 0 := by
  apply cat_ext (rfl (a := n+d))
  · intro j
    rw [vals, cat_left, vals, cat_sum (rfl (a := n+d))]
    simp only [pad, cat_left, cat_right, Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
    rfl
  · intro j
    rw [vals, cat_right, cat_sum (rfl (a := n+d))]
    simp only [pad, cat_left, cat_right, Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (by
      rw [Fin.le_def, val_catR, val_catL]; omega)

lemma deg_pad : deg (pad d r) = deg r := by
  rw [deg, cat_sum (rfl (a := n+d))]
  simp only [pad, cat_left, cat_right, Pi.zero_apply, mul_zero]; simp [deg, cut]

end Pad

section Binary

variable {a b : ℕ} (h : a+b=n) {R : Type} [CommRing R]
  (x : Fin a → Rˣ) (y : Fin b → Rˣ)

lemma diag_cat : diag (cat h x y) = block₂ a b h (diag x, diag y) := by
  refine ext_mulVec_cat h fun u v => ?_
  rw [block₂_mulVec_cat]
  apply cat_ext h <;> simp [Matrix.mulVec_diagonal]

include h in
private lemma prod_cat (f : Fin n → ℝ) :
    ∏ i, f i = (∏ i, f (catL h i)) * ∏ j, f (catR h j) := by
  rw [← Equiv.prod_comp (catIdx h), Fintype.prod_sum_type]
  rfl

variable [TopologicalSpace R] [UnitVol R]

lemma borelDelta_cat_one :
    borelDelta (cat h x 1) = borelDelta x * (∏ i, uvol (x i)) ^ b := by
  simp only [borelDelta_apply, Finset.prod_filter]
  rw [prod_cat h, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hs (i j) : catL h i < catR h j := (Nat.lt_add_right _ i.isLt)

  refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one _)
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [prod_cat h]
    simp [hs, show ∀ i j, catL h i < catL h j ↔ i < j from fun _ _ => Iff.rfl]
  · refine Finset.prod_eq_one fun j _ => ?_
    rw [prod_cat h]
    simp [fun i => (hs i j).not_gt]

lemma borelDelta_const (c : Rˣ) : borelDelta (fun _ : Fin n => c) = 1 := by
  simp [borelDelta_apply, (uvol_pos c).ne']

end Binary

end

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (r t : Grid n)

/-- Diagonal entries. -/
def avec (j : Fin n) : Kˣ := uniformizer K ^ vals r j

def tor : MGL n K := diag (avec K r)

lemma avec_add : avec K (r+t) = avec K r * avec K t := by
  funext j
  rw [avec, vals_add, Pi.add_apply, zpow_add]; rfl

lemma tor_add : tor K (r+t) = tor K r * tor K t := by rw [tor, avec_add, map_mul]; rfl

lemma avec_gap (i j : Fin n) (h : cut i = j.val) :
    avec K r i / avec K r j = uniformizer K ^ r i := by
  rw [avec, avec, div_eq_mul_inv, ← zpow_sub, vals_gap _ i j h]

lemma avec_last (i : Fin n) (h : cut i = n) :
    avec K r i = uniformizer K ^ r i := by rw [avec, vals_last _ _ h]

lemma prod_avec : ∏ i, avec K r i = uniformizer K ^ deg r := by
  rw [← sum_vals]
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add]; rfl

lemma det_tor : det (tor K r) = uniformizer K ^ deg r := by rw [tor, det_diag, prod_avec]

lemma avec_pad (d : ℕ) : avec K (pad d r) = cat rfl (avec K r) 1 := by
  apply cat_ext (rfl (a := n+d)) <;> simp [avec, vals_pad]

lemma tor_pad (d : ℕ) :
    tor K (pad d r) = block₂ n d rfl (tor K r,1) := by
  rw [tor, avec_pad, diag_cat, map_one]; rfl

lemma avec_single (i : Fin n) {b : ℕ} (h : cut i + b = n) (c : ℤ) :
    avec K (Pi.single i c) = cat h (fun _ => uniformizer K ^ c) 1 := by
  apply cat_ext h
  · intro j; rw [avec, vals_single, ite_eq_left (show catL h j ≤ i from Nat.le_of_lt_succ j.isLt), cat_left]
  · intro j
    have : ¬ catR h j ≤ i := by rw [Fin.le_def, val_catR]; unfold cut; omega
    rw [avec, vals_single, ite_eq_right this, zpow_zero, cat_right]; rfl

lemma tor_single (i : Fin n) {b : ℕ} (h : cut i + b = n) (c : ℤ) :
    tor K (Pi.single i c) = block₂ _ _ h (scalar _ (uniformizer K ^ c),1) := by
  rw [tor, avec_single K i h, diag_cat, map_one]; rfl

/-- Half Borel modulus. -/
def half : ℝ := Real.sqrt (borelDelta (avec K r))

lemma half_pos : 0 < half K r := Real.sqrt_pos.2 (borelDelta_pos _)

lemma half_sq : half K r ^ 2 = borelDelta (avec K r) := Real.sq_sqrt (borelDelta_pos _).le

lemma half_add : half K (r+t) = half K r * half K t := by
  rw [half, avec_add, map_mul, Real.sqrt_mul (borelDelta_pos _).le]; rfl

lemma half_pad (d : ℕ) :
    half K (pad d r) = half K r * detNorm (tor K r) ^ ((d:ℝ) / 2) := by
  rw [half, avec_pad, borelDelta_cat_one, ← map_prod, prod_avec,
    Real.sqrt_mul (borelDelta_pos _).le, ← det_tor]
  have h := (uvol_pos (det (tor K r))).le
  rw [Real.sqrt_eq_rpow (_ ^ _), ← Real.rpow_natCast_mul h, mul_one_div]
  rfl

lemma half_single_sq (i : Fin n) {b : ℕ} (h : cut i + b = n) (c : ℤ) :
    half K (Pi.single i c) ^ 2 = uvol (uniformizer K ^ c) ^ (cut i * b) := by
  rw [half_sq, avec_single K i h, borelDelta_cat_one, borelDelta_const,
    one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]

lemma half_le_one (h : 0 ≤ r) : half K r ≤ 1 := by
  rw [half, Real.sqrt_le_one, borelDelta_apply]
  have aux (i j : Fin n) : 0 ≤ uvol (avec K r i) / uvol (avec K r j) :=
    div_nonneg (uvol_pos _).le (uvol_pos _).le
  refine Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => aux _ _) fun i _ =>
    Finset.prod_le_one₀ (fun _ _ => aux _ _) fun j hj => ?_
  have hval : vals r j ≤ vals r i := by
    unfold vals
    refine Finset.sum_le_sum fun k _ => ?_
    split
    · rw [ite_eq_left (le_trans (Finset.mem_filter.mp hj).2.le ‹_›)]
    · split; exact h k; exact le_rfl
  rw [div_le_one (uvol_pos _), avec, avec, map_zpow, map_zpow]
  have hh : uvol (uniformizer K) ≤ 1 := by
    rw [uvol_eq_modulus, coe_modulus]
    exact pow_le_one₀ (norm_nonneg _) (norm_uniformizer_lt_one K).le
  exact zpow_right_anti₀ (uvol_pos _) hh hval

lemma half_anti {r t : Grid n} (h : r ≤ t) : half K t ≤ half K r := by
  rw [← sub_add_cancel t r, half_add]
  exact mul_le_of_le_one_left (half_pos K _).le (half_le_one K _ (sub_nonneg.mpr h))

open Filter Topology

def upow (i : ℤ) : K := ↑(uniformizer K ^ i)

lemma upow_ne (i : ℤ) : upow K i ≠ 0 := Units.ne_zero _

lemma upow_neg (i : ℤ) : upow K (-i) = (upow K i)⁻¹ := by
  rw [upow, upow, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, zpow_neg]

lemma upow_norm_anti : StrictAnti (fun i => ‖upow K i‖) := by
  simp only [upow, Units.val_zpow_eq_zpow_val, norm_zpow]
  exact zpow_right_strictAnti₀ (norm_pos_iff.mpr (Units.ne_zero _))
    (norm_uniformizer_lt_one K)

lemma upow_lim : Tendsto (upow K) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_order.mpr
  refine ⟨fun b hb => .of_forall fun _ => hb.trans_le (norm_nonneg _), fun b hb => ?_⟩
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (norm_uniformizer_lt_one K)).eventually (gt_mem_nhds hb)).exists
  have : ‖upow K n‖ < b := by simpa [upow] using hn
  exact (eventually_ge_atTop _).mono fun i hi => ((upow_norm_anti K).antitone hi).trans_lt this

lemma exists_upow (C : ℝ) : ∃ a, C ≤ ‖upow K a‖ := by
  obtain ⟨n,hn⟩ := (((upow_lim K).norm.const_mul C).eventually
    (gt_mem_nhds (show C * ‖(0 : K)‖ < 1 by simp))).exists
  change C * ‖upow K n‖ < 1 at hn
  exact ⟨-n, by
    rw [upow_neg, norm_inv, ← one_div, le_div_iff₀ (norm_pos_iff.mpr (upow_ne K _))]
    exact hn.le⟩

end OAI.NumberTheory.Langlands.FiniteRS
