module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Grid

/-!
## Symplectic pairing

Phases on the torus, finite Fourier matrices on paired residues.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

open scoped MatrixGroups
open Matrix

@[expose] def br (v w : V) : ℝ := v 0 * w 1 - v 1 * w 0

lemma br_swap (v w : V) : br v w = -br w v := by unfold br; ring

@[simp] lemma br_self (v : V) : br v v = 0 := by unfold br; ring
@[simp] lemma br_zero (v : V) : br v 0 = 0 := by simp [br]
@[simp] lemma zero_br (v : V) : br 0 v = 0 := by simp [br]

lemma br_add (u v w : V) : br u (v+w) = br u v + br u w := by
  simp only [br,Pi.add_apply]; ring

lemma add_br (u v w : V) : br (u+v) w = br u w + br v w := by
  simp only [br,Pi.add_apply]; ring

lemma br_smul (a : ℝ) (v w : V) : br v (a • w) = a * br v w := by
  simp only [br,Pi.smul_apply,smul_eq_mul]; ring

lemma smul_br (a : ℝ) (v w : V) : br (a • v) w = a * br v w := by
  simp only [br,Pi.smul_apply,smul_eq_mul]; ring

lemma br_int (z w : Z) : ∃ n : ℤ, br (zcast z) (zcast w) = n :=
  ⟨z 0 * w 1 - z 1 * w 0,by simp [br]⟩

lemma br_move (g : SL(2,ℝ)) (v w : V) : br (g • v) (g • w) = br v w := by
  have h := g.property
  rw [det_fin_two] at h
  simp only [SpecialLinearGroup.smul_def, br, smul_eq_mulVec, mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * h

lemma br_move' (g : SL(2,ℝ)) (v w : V) :
    br v (g • w) = br (g⁻¹ • v) w := by
  rw [← br_move g (g⁻¹ • v), smul_inv_smul]

open scoped Real ComplexConjugate

def ph (x : ℝ) : ℂˣ := Units.mk0 (Complex.exp (2 * π * Complex.I * x)) (Complex.exp_ne_zero _)

lemma ph_val (x : ℝ) : (ph x : ℂ) = Complex.exp (2 * π * Complex.I * x) := by rfl

@[simp] lemma ph_norm (x : ℝ) : ‖(ph x : ℂ)‖ = 1 := by simp [ph_val, Complex.norm_exp]

lemma ph_add (x y : ℝ) : ph (x+y) = ph x * ph y := by
  ext : 1
  simp [ph_val,mul_add,Complex.exp_add]

lemma ph_neg (x : ℝ) : ph (-x) = (ph x)⁻¹ := by
  ext : 1
  simp [ph_val,Complex.exp_neg]

lemma ph_conj (x : ℝ) : conj (ph x : ℂ) = (ph (-x) : ℂ) := by
  simp [ph_val, ← Complex.exp_conj, map_ofNat]


lemma ph_eq_one (x : ℝ) : ph x = 1 ↔ ∃ n : ℤ, x = n := by
  have h : 2 * π * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) Real.pi_ne_zero)
      Complex.I_ne_zero
  rw [Units.ext_iff, ph_val, Units.val_one, Complex.exp_eq_one_iff]
  exact exists_congr fun n => by
    rw [mul_comm, mul_left_inj' h]
    exact_mod_cast Iff.rfl

@[simp] lemma ph_int (n : ℤ) : ph n = 1 := (ph_eq_one _).mpr ⟨_,rfl⟩

@[simp] lemma ph_zero : ph 0 = 1 := by simpa using ph_int 0

@[simp] lemma ph_br_int (z w : Z) : ph (br (zcast z) (zcast w)) = 1 :=
  (ph_eq_one _).mpr (br_int z w)



/-- Row bit sign. -/
def sgn (σ : Fin 2) : ℝ := if σ = 0 then 1 else -1

@[simp] lemma sgn_zero : sgn 0 = 1 := by rfl
@[simp] lemma sgn_one : sgn 1 = -1 := by rfl

lemma ph_sgn (σ : Fin 2) (x : ℝ) : ph (sgn σ * x) = 1 ↔ ph x = 1 := by
  fin_cases σ <;> simp [ph_neg]

variable {n : ℕ}

/-- Bicharacter. -/
def chi (σ : Fin 2) (a b : Sq n) :=
  ph (sgn σ * (br (zcast (vals a)) (zcast (vals b)) / n))

lemma chi_def (σ) (a b : Sq n) :
    chi σ a b = ph (sgn σ * (br (zcast (vals a)) (zcast (vals b)) / n)) := by rfl

lemma chi_swap (σ) (a b : Sq n) : chi σ a b = (chi σ b a)⁻¹ := by
  rw [chi_def, chi_def, br_swap, neg_div, mul_neg, ph_neg]

@[simp] lemma chi_norm (σ) (a b : Sq n) : ‖(chi σ a b : ℂ)‖ = 1 := by simp [chi]

@[simp] lemma zero_chi (σ) (b : Sq n) : chi σ 0 b = 1 := by simp [chi]

variable [NeZero n]


lemma res_chi (σ) (z : Z) (b : Sq n) :
    chi σ (res n z) b = ph (sgn σ * (br (zcast z) (zcast (vals b)) / n)) := by
  obtain ⟨w,hw⟩ := (res_real_eq ..).mp (res_vals (res n z))
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [chi_def, hw, add_br, smul_br, add_div, mul_div_cancel_left₀ _ hn,
    mul_add, ph_add, (ph_sgn ..).mpr (ph_br_int ..), mul_one]

lemma chi_res (σ) (a : Sq n) (z : Z) :
    chi σ a (res n z) = ph (sgn σ * (br (zcast (vals a)) (zcast z) / n)) := by
  rw [chi_swap, res_chi, br_swap, neg_div, mul_neg, ph_neg, inv_inv]

lemma add_chi (σ) (a b c : Sq n) : chi σ (a+b) c = chi σ a c * chi σ b c := by
  have h : a+b = res n (vals a + vals b) := by simp
  rw [h, res_chi, map_add, add_br, add_div, mul_add, ph_add, chi_def, chi_def]

lemma chi_add (σ) (a b c : Sq n) : chi σ a (b+c) = chi σ a b * chi σ a c := by
  rw [chi_swap, add_chi, mul_inv, ← chi_swap, ← chi_swap]

lemma neg_chi (σ) (a b : Sq n) : chi σ (-a) b = (chi σ a b)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← add_chi, neg_add_cancel, zero_chi]


lemma chi_conj (σ) (a b : Sq n) : conj (chi σ a b : ℂ) = (chi σ (-a) b : ℂ) := by
  rw [neg_chi, chi_def, ph_conj, ph_neg]

lemma chi_separates (σ) (a : Sq n) (h : ∀ b, chi σ a b = 1) : a = 0 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hi (i) : ∃ k : ℤ, (vals a i : ℝ) = n * (k:ℝ) := by
    obtain ⟨z,hz⟩ : ∃ z, br (zcast (vals a)) (zcast z) = vals a i := by
      fin_cases i
      · exact ⟨![0,1],by simp [br]⟩
      · exact ⟨![-1,0],by simp [br]⟩
    have hw := h (res n z)
    rw [chi_res, ph_sgn, hz, ph_eq_one] at hw
    obtain ⟨k,hk⟩ := hw
    exact ⟨k,by rw [mul_comm, ← (div_eq_iff hn)]; exact hk⟩
  choose k hk using hi
  rw [← res_vals a, res_kernel]
  refine ⟨k,?_⟩
  ext i
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact_mod_cast hk i


lemma chi_sum (σ) (a : Sq n) :
    ∑ b, (chi σ a b : ℂ) = if a = 0 then (n:ℂ)^2 else 0 := by
  split
  · subst a
    simp
  · rename_i ha
    obtain ⟨b,hb⟩ : ∃ b, chi σ a b ≠ 1 := by
      by_contra! h
      exact ha (chi_separates σ a h)
    have h : ∑ c, (chi σ a (b+c) : ℂ) = ∑ c, (chi σ a c : ℂ) :=
      Equiv.sum_comp (Equiv.addLeft b) (fun c => (chi σ a c : ℂ))
    simp only [chi_add, Units.val_mul, ← Finset.mul_sum] at h
    by_contra! hs
    exact hb (Units.ext (mul_right_cancel₀ hs (by simpa)))

lemma chi_orthog (σ) (a b : Sq n) :
    ∑ c, conj (chi σ (-a) c : ℂ) * (chi σ (-b) c : ℂ) =
      if a = b then (n:ℂ)^2 else 0 := by
  simp only [chi_conj, neg_neg, ← Units.val_mul, ← add_chi]
  simp only [chi_sum, ← sub_eq_add_neg, sub_eq_zero]



/-- Bit-controlled Fourier transform. -/
def ft (n : ℕ) : Matrix (Sq n × Fin 2) (Sq n × Fin 2) ℂ :=
  Matrix.of fun i j => if i.2 = j.2 then (chi i.2 (-j.1) i.1 : ℂ) / n else 0

omit [NeZero n] in
lemma ft_apply (i j : Sq n × Fin 2) :
    ft n i j = if i.2 = j.2 then (chi i.2 (-j.1) i.1 : ℂ) / n else 0 := by rfl

lemma ft_unitary : ft n ∈ Matrix.unitaryGroup (Sq n × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext ⟨a,σ⟩ ⟨b,τ⟩
  simp only [star_eq_conjTranspose, mul_apply, conjTranspose_apply,
    RCLike.star_def, Fintype.sum_prod_type, ft_apply, one_apply]
  simp only [apply_ite (starRingEnd ℂ), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases h : σ = τ
  · subst τ
    simp only [↓reduceIte, map_div₀, map_natCast, div_mul_div_comm, ← Finset.sum_div,
      chi_orthog, Prod.mk.injEq, and_true]
    have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [← sq]
    split <;> simp [hn]
  · simp [h]


lemma ft_sub (t : Sq n) (i : Sq n × Fin 2) (a : Sq n) (τ) :
    ft n i (a-t,τ) = (chi i.2 t i.1 : ℂ) * ft n i (a,τ) := by
  simp only [ft_apply, show -(a-t) = t + -a by abel, add_chi, Units.val_mul]
  split
  · rw [mul_div_assoc]
  · simp


/-! ### Geometric shift laws -/

lemma ph_tile (σ) (g : SL(2,ℤ)) (z : Z) (b : Sq n) (u : V) :
    ph (sgn σ * br (zcast z) ((g:SL(2,ℝ)) • tile u b)) =
      chi σ (res n (g⁻¹ • z)) b * ph (sgn σ *
        br (zcast z) ((g:SL(2,ℝ)) • (n:ℝ)⁻¹ • u)) := by
  rw [tile_def, smul_add, smul_add, br_add, mul_add, ph_add]
  congr 1
  rw [br_move', br_smul, res_chi, zcast_smul, div_eq_inv_mul]
  congr 5
  simp


omit [NeZero n] in
lemma Deno.ph_br {v : V} (h : Deno n v) (z : Z) :
    ph (br (zcast (n • z)) v) = 1 := by
  obtain ⟨w,hw⟩ := h
  rw [zcast_nsmul, smul_br, ← br_smul, hw, ph_br_int]

omit [NeZero n] in
lemma Deno.ph_quarter {v : V} (h : Deno n v) (z : Z) :
    ph (br (zcast ((4*n) • z)) v / 4) = 1 := by
  rw [mul_smul, zcast_nsmul, smul_br]
  push_cast
  rw [mul_div_cancel_left₀ _ (by norm_num), h.ph_br]

omit [NeZero n] in
lemma Deno.add_zcast {v : V} (h : Deno n v) (z : Z) : Deno n (v + zcast z) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w + n • z,by rw [smul_add, hw, map_add, zcast_nsmul]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
