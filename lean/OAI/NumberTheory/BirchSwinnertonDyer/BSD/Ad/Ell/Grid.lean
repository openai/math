module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Net

/-!
## Arithmetic of the two-dimensional grid

API used both for knots and theta gates.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

open scoped MatrixGroups
open Matrix

/-- Two-dimensional residues. -/
abbrev Sq (n : ℕ) := Fin 2 → ZMod n

/-- Map to residues. -/
def res (n : ℕ) : Z →+ Sq n where
  toFun z i := z i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] lemma res_apply (n : ℕ) (z : Z) (i) : res n z i = z i := by rfl

def vals {n : ℕ} (x : Sq n) : Z := fun i => (x i).val

lemma vals_apply {n : ℕ} (x : Sq n) (i) : vals x i = (x i).val := by rfl

variable {m n : ℕ}

@[simp] lemma res_vals [NeZero n] (x : Sq n) : res n (vals x) = x := by ext; simp [vals_apply]

lemma vals_bounds [NeZero n] (x : Sq n) (i) : 0 ≤ vals x i ∧ vals x i < n := by
  rw [vals_apply]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩


lemma vals_res [NeZero n] (z : Z) (hz : ∀ i, 0 ≤ z i ∧ z i < n) :
    vals (res n z) = z := by
  ext i
  rw [vals_apply, res_apply, ZMod.val_intCast, Int.emod_eq_of_lt (hz i).1 (hz i).2]

@[simp] lemma vals_zero : vals (0 : Sq n) = 0 := by ext; simp [vals_apply]

lemma res_kernel (n : ℕ) (z : Z) :
    res n z = 0 ↔ ∃ k, z = n • k := by
  simp only [funext_iff, res_apply, Pi.zero_apply, nsmul_eq_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Classical.skolem

@[simp] lemma res_mul (n : ℕ) (z : Z) : res n (n • z) = 0 :=
  (res_kernel _ _).mpr ⟨_,rfl⟩

lemma res_eq (n : ℕ) (z w : Z) :
    res n z = res n w ↔ ∃ k, z = w + n • k := by
  rw [← sub_eq_zero, ← map_sub, res_kernel]
  exact exists_congr fun _ => by rw [sub_eq_iff_eq_add, add_comm]

lemma res_real_eq (n : ℕ) (z w : Z) :
    res n z = res n w ↔ ∃ k, zcast z = zcast w + (n:ℝ) • zcast k := by
  simp only [res_eq, ← zcast_nsmul, ← map_add, zcast_inj]

lemma res_smul (g : SL(2, ℤ)) (z : Z) :
    res n (g • z) = (g : SL(2, ZMod n)) • res n z := by
  ext i
  simp [SpecialLinearGroup.smul_def, smul_eq_mulVec, mulVec, dotProduct]

lemma card_sq [NeZero n] : Fintype.card (Sq n) = n^2 := by
  simp [Sq, ZMod.card]

lemma nat_card_sq [NeZero n] : Nat.card (Sq n) = n^2 := by
  rw [Nat.card_eq_fintype_card, card_sq]

section
variable [NeZero m] [NeZero n] {k : ℕ}

lemma vals_combine (h : k = m*n) (x : Sq m) (y : Sq n) :
    vals (res k (vals x + m • vals y)) = vals x + m • vals y := by
  subst k
  apply vals_res
  intro i
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul]
  obtain ⟨hx,hx'⟩ := vals_bounds x i
  obtain ⟨hy,hy'⟩ := vals_bounds y i
  constructor
  · positivity
  · nlinarith [show (vals y i + 1) ≤ (n:ℤ) by omega]


/-- Combine low digits and high digits. -/
def join (h : k = m*n) : Sq m × Sq n ≃ Sq k :=
  Equiv.ofBijective (fun (x,y) => res k (vals x + m • vals y)) (by
    subst k
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨x,y⟩ ⟨u,v⟩ h
      change res _ _ = res _ _ at h
      apply_fun vals at h
      rw [vals_combine rfl, vals_combine rfl] at h
      have := congrArg (res m) h
      simp only [map_add, res_vals, res_mul, add_zero] at this
      subst u
      rw [add_right_inj] at h
      have h' : vals y = vals v := by
        ext i
        have hi := congrFun h i
        rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hi
        exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne m) hi
      congr 1
      simpa using congrArg (res n) h'
    · rw [Fintype.card_prod, card_sq, card_sq, card_sq, mul_pow])

lemma join_eq (h : k = m*n) (x : Sq m) (y : Sq n) :
    join h (x,y) = res k (vals x + m • vals y) := by rfl

lemma vals_join (h : k = m*n) (x : Sq m) (y : Sq n) :
    vals (join h (x,y)) = vals x + m • vals y := vals_combine h x y

end


/-- Offset point (offset in mesh units). -/
def tile (b : V) (x : Sq n) : V := (n:ℝ)⁻¹ • (zcast (vals x) + b)

lemma tile_def (b : V) (x : Sq n) : tile b x = (n:ℝ)⁻¹ • (zcast (vals x) + b) := by rfl

lemma tile_mul [NeZero n] (b : V) (x : Sq n) :
    (n:ℝ) • tile b x = zcast (vals x) + b := smul_inv_smul₀ (by exact_mod_cast NeZero.ne n) _

lemma tile_join [NeZero m] [NeZero n] {k : ℕ}
    (h : k = m*n) (b : V) (x : Sq m) (y : Sq n) :
    tile b (join h (x,y)) = tile (tile b x) y := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [tile_def, vals_join, map_add, zcast_nsmul, h, Nat.cast_mul,
    _root_.mul_inv_rev, mul_smul, tile_def, tile_def]
  congr 1
  simp only [smul_add, inv_smul_smul₀ hm]
  abel

@[expose] def Small (b : V) := ∀ i, 0 ≤ b i ∧ b i < 1

lemma frac_small (v : V) : Small (frac v) :=
  fun _ => by rw [frac_apply]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma Small.frac_eq {b : V} (h : Small b) : frac b = b := by
  ext i
  rw [frac_apply]
  simp only [Int.fract, Int.floor_eq_zero_iff.mpr (h i)]
  simp

lemma Small.norm_le {b : V} (h : Small b) : ‖b‖ ≤ 1 := by
  rw [← h.frac_eq]
  apply norm_frac_le

lemma zero_small : Small 0 := by intro i; simp

lemma Small.tile [NeZero n] {b : V} (h : Small b) (x : Sq n) : Small (tile b x) := by
  intro i
  rw [tile_def, Pi.smul_apply, smul_eq_mul, Pi.add_apply, zcast_apply]
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨hb,hb'⟩ := h i
  obtain ⟨hx,hx'⟩ := vals_bounds x i
  constructor
  · positivity
  · rw [inv_mul_lt_iff₀ hn, mul_one]
    exact lt_of_lt_of_le (add_lt_add_right hb' _) (by exact_mod_cast hx')

lemma tile_zero (b : V) : tile b (0 : Sq 1) = b := by simp [tile_def]


lemma real_smul_comm (g : SL(2, ℝ)) (a : ℝ) (v : V) :
    g • a • v = a • g • v := by
  simp [SpecialLinearGroup.smul_def, mulVec_smul]

lemma tile_move [NeZero n] (g : SL(2, ℤ)) (b : V) :
    ∃ e : Sq n ≃ Sq n, ∀ x,
      frac ((g : SL(2,ℝ)) • tile b x) = tile (frac ((g : SL(2,ℝ)) • b)) (e x) := by
  let t := floors ((g : SL(2,ℝ)) • b)
  let e : Sq n ≃ Sq n :=
    (MulAction.toPerm (g : SL(2,ZMod n))).trans (Equiv.addRight (res n t))
  refine ⟨e,fun x => ?_⟩
  have : res n (g • vals x + t) = res n (vals (e x)) := by
    rw [map_add, res_smul, res_vals, res_vals]
    rfl
  obtain ⟨z,hz⟩ := (res_real_eq ..).mp this
  rw [map_add, zcast_smul] at hz
  rw [← ((frac_small _).tile _).frac_eq]
  refine frac_eq.mpr ⟨z,?_⟩
  rw [tile_def, tile_def, real_smul_comm, smul_add (↑g : SL(2,ℝ)), frac_def]
  rw [show zcast (vals (e x)) = _ from (eq_sub_iff_add_eq.mpr hz.symm)]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  dsimp only [t]
  simp only [smul_add, smul_sub, inv_smul_smul₀ hn]
  abel


/-- Having a denominator. -/
@[expose] def Deno (n : ℕ) (v : V) := ∃ z, (n:ℝ) • v = zcast z

lemma Deno.of_dvd {v : V} (h : Deno m v) (d : m ∣ n) : Deno n v := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨k,rfl⟩ := d
  exact ⟨k • z, by rw [zcast_nsmul, ← hz, Nat.cast_mul, mul_comm, mul_smul]⟩

lemma Deno.tile [NeZero n] {b : V} (h : Deno m b) (x : Sq n) :
    Deno (m*n) (tile b x) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨m • vals x + z, ?_⟩
  rw [map_add, zcast_nsmul, ← hz, Nat.cast_mul, mul_smul, tile_mul, smul_add]

lemma Deno.frac {v : V} (h : Deno n v) : Deno n (frac v) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z - n • floors v, by rw [frac_def, smul_sub, hz, map_sub, zcast_nsmul]⟩

lemma Deno.move {v : V} (h : Deno n v) (g : SL(2,ℤ)) : Deno n ((g : SL(2,ℝ)) • v) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨g • z, by rw [zcast_smul, ← hz, real_smul_comm]⟩


lemma Deno.move_shift {v : V} [NeZero n] (h : Deno n v) (g : SL(2,ℤ))
    (hg : (g : SL(2,ZMod (n*m))) = 1) :
    ∃ z, (g : SL(2,ℝ)) • v = v + zcast (m • z) := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨z,hz⟩ := (res_real_eq (n*m) (g • w) w).mp (by rw [res_smul, hg, one_smul])
  refine ⟨z,?_⟩
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  apply smul_right_injective _ hn
  dsimp only
  rw [← real_smul_comm, smul_add, hw, ← zcast_smul, hz, Nat.cast_mul, mul_smul, zcast_nsmul]

/-- Offset used for both elliptic variables. -/
def third : V := ![1/3,0]

lemma third_eq : third = ![1/3,0] := by rfl

lemma third_small : Small third := by
  intro i
  rw [third_eq]
  fin_cases i <;> norm_num

lemma third_deno : Deno 3 third := by
  refine ⟨![1,0],?_⟩
  rw [third_eq]
  ext i
  fin_cases i <;> norm_num

lemma dlat_tile_double_pos [NeZero n] (x : Sq n) :
    0 < dlat ((2:ℝ) • tile third x) := by
  apply lt_of_le_of_ne (dlat_nonneg _)
  intro h
  obtain ⟨w,hw⟩ := (dlat_eq_zero _).mp h.symm
  apply_fun ((n:ℝ) • ·) at hw
  rw [smul_comm _ (2:ℝ), tile_mul, ← zcast_nsmul] at hw
  have h' := congrFun hw 0

  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, third_eq, cons_val_zero, zcast_apply, zcast_apply] at h'
  generalize vals x 0 = a, (n • w) 0 = b at h'
  have : 6 * a + 2 = 3 * b := by
    exact_mod_cast (by linarith only [h'] : 6 * (a:ℝ) + 2 = 3 * b)
  omega

lemma dlat_of_double_pos (v : V) (h : 0 < dlat ((2:ℝ) • v)) : 0 < dlat v := by
  apply lt_of_le_of_ne (dlat_nonneg _)
  intro h'
  obtain ⟨w,rfl⟩ := (dlat_eq_zero _).mp h'.symm
  exact h.ne' ((dlat_eq_zero _).mpr ⟨w+w,by rw [map_add, two_smul]⟩)

lemma dlat_tile_pos [NeZero n] (x : Sq n) : 0 < dlat (tile third x) :=
  dlat_of_double_pos _ (dlat_tile_double_pos x)

lemma tile_dist [NeZero n] (b c : V) (x : Sq n) :
    dist (tile b x) (tile c x) = dist b c / n := by
  rw [tile_def, tile_def, dist_eq_norm, ← smul_sub, norm_smul, add_sub_add_left_eq_sub,
    dist_eq_norm, norm_inv, Real.norm_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
