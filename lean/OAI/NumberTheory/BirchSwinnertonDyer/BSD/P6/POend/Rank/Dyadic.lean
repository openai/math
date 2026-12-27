module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Some dyadic linear algebra

Short vectors by pigeonhole; choosing generators by maximizing the
absolute value of the determinant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank

open Matrix Submodule

lemma slot_le {a : ℤ_[2]} (ha : a ≠ 0) (n : ℕ) :
    2 ^ n ∣ a ↔ n ≤ a.valuation := by
  simpa only [Nat.cast_ofNat, Ideal.mem_span_singleton] using
    PadicInt.mem_span_pow_iff_le_valuation a ha n

lemma slot_ge {a : ℤ_[2]} (ha : a ≠ 0) :
    a ∣ 2 ^ a.valuation := by
  exact ⟨↑(PadicInt.unitCoeff ha)⁻¹, by
    nth_rw 2 [PadicInt.unitCoeff_spec ha]
    rw [mul_comm _ ((↑(2:ℕ):ℤ_[2]) ^ _), Units.mul_inv_cancel_right, Nat.cast_ofNat]⟩

variable {ι : Type} [Fintype ι]

private lemma exact_multiple {a : ℤ_[2]} (ha : a ≠ 0) {b k : ℕ}
    (le : k + a.valuation ≤ b) (z : ℤ) (hz : |z| < 2 ^ k)
    (h : 2 ^ b ∣ (z : ℤ_[2]) * a) : z = 0 := by
  have h' : (2 : ℤ_[2]) ^ k ∣ z := by
    apply (mul_dvd_mul_iff_right ha).mp
    refine dvd_trans (mul_dvd_mul_left _ (slot_ge ha)) ?_
    exact dvd_trans (by rw [← pow_add]; exact pow_dvd_pow _ le) h
  have hz' : (2 : ℤ) ^ k ∣ z := by
    simpa using (PadicInt.pow_p_dvd_int_iff (p := 2) k z).mp (by simpa using h')
  by_contra hn
  exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr hn) (by simpa using hz'))

private lemma close {x y k : ℕ} (kpos : 0 < k) (h : x / k = y / k) :
    |(x : ℤ) - y| < k := by
  have := Nat.div_add_mod x k
  rw [h] at this
  have := Nat.div_add_mod y k
  have := Nat.mod_lt x kpos
  have := Nat.mod_lt y kpos
  rw [abs_lt]; omega

/-- Find a short integer vector congruent mod `2^b` to a multiple of `v`,
still detected by `ell`. If `b = d + c`, we save `c` bits of height as soon
as `c * dim + v₂(ell v) < b`. -/
lemma short_multiple (ell v : ι → ℤ_[2]) (ne : ell ⬝ᵥ v ≠ 0)
    (b d c : ℕ) (split : b = d + c)
    (room : c * Fintype.card ι + (ell ⬝ᵥ v).valuation < b) :
    ∃ x : ι → ℤ, (∀ i, |x i| ≤ 2 ^ d) ∧ ell ⬝ᵥ (fun i ↦ (x i : ℤ_[2])) ≠ 0 ∧
      ∀ f : ι → ℤ_[2], f ⬝ᵥ v = 0 → 2 ^ b ∣ f ⬝ᵥ (fun i ↦ (x i : ℤ_[2])) := by
  classical
  let k := c * Fintype.card ι + 1
  have kb : k + (ell ⬝ᵥ v).valuation ≤ b := by dsimp [k]; omega
  let r (p : ℕ) i := ((p : ℤ_[2]) * v i).appr b
  let box (p : Fin (2 ^ k)) (i : ι) : Fin (2 ^ c) :=
    ⟨r p i / 2 ^ d, by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm, ← split]
      exact PadicInt.appr_lt ..⟩
  obtain ⟨p,q,pq,e⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))
  let z : ℤ := (p.val : ℤ) - q.val
  have hz : |z| < 2 ^ k := by
    have aux (m : ℕ) (p q : Fin m) : |(p.val:ℤ)-q.val| < m := by rw [abs_lt]; omega
    simpa using aux _ p q
  let x i : ℤ := (r p i : ℤ) - r q i
  have dcoord (i : ι) : 2 ^ b ∣ (z : ℤ_[2]) * v i - x i := by
    have h (n : ℕ) : 2 ^ b ∣ (n : ℤ_[2]) * v i - r n i := by
      simpa only [Ideal.mem_span_singleton, Nat.cast_ofNat] using
        PadicInt.appr_spec b ((n : ℤ_[2]) * v i)
    dsimp [z,x]; push_cast
    rw [sub_mul, sub_sub_sub_comm]
    exact dvd_sub (h _) (h _)
  have deval (f : ι → ℤ_[2]) :
      2 ^ b ∣ (z : ℤ_[2]) * (f ⬝ᵥ v) - f ⬝ᵥ (fun i ↦ (x i : ℤ_[2])) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_sub]
    exact Finset.dvd_sum (fun i _ ↦ dvd_mul_of_dvd_right (dcoord i) (f i))
  refine ⟨x, fun i ↦ ?_, fun he ↦ ?_, fun f hf ↦ ?_⟩
  · have eb : r p i / 2 ^ d = r q i / 2 ^ d := congrArg Fin.val (congrFun e i)
    simpa using (close (by positivity) eb).le
  · have ez := exact_multiple ne kb z hz (by simpa [he] using deval ell)
    exact pq (Fin.ext (by dsimp [z] at ez; omega))
  · simpa [hf] using deval f

/-- The entrywise inclusion. -/
def up (x : ι → ℤ_[2]) : ι → ℚ_[2] := fun i ↦ x i

lemma cast_dot (x y : ι → ℤ_[2]) :
    ((x ⬝ᵥ y : ℤ_[2]) : ℚ_[2]) = up x ⬝ᵥ up y :=
  PadicInt.Coe.ringHom.map_dotProduct x y

lemma integralize (x : ι → ℚ_[2]) : ∃ c : ℚ_[2], c ≠ 0 ∧ ∃ v, up v = c • x := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ_[2]) x
  choose v hv using h
  refine ⟨algebraMap ℤ_[2] ℚ_[2] b.val, ?_, v, ?_⟩
  · exact PadicInt.coe_ne_zero.mpr (nonZeroDivisors.ne_zero b.property)
  · exact funext fun i ↦ (hv i).trans (Algebra.smul_def _ _)

lemma separate {W : Submodule ℚ_[2] (ι → ℚ_[2])} {x}
    (hx : x ∉ W) :
    ∃ ell, up ell ⬝ᵥ x ≠ 0 ∧ ∀ y ∈ W, up ell ⬝ᵥ y = 0 := by
  obtain ⟨f, fx, fw⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  let q i := f (Pi.basisFun ℚ_[2] ι i)
  obtain ⟨c, hc, ell, he⟩ := integralize q
  have eq (y) : up ell ⬝ᵥ y = c * f y := by
    have h := congrArg f ((Pi.basisFun ℚ_[2] ι).sum_repr y)
    rw [he, smul_dotProduct, dotProduct_comm, smul_eq_mul, ← h]
    simp [q, dotProduct]
  refine ⟨ell, by rw [eq]; exact mul_ne_zero hc fx, fun y hy ↦ ?_⟩
  have : f y ∈ W.map f := Submodule.mem_map_of_mem hy
  rw [fw, Submodule.mem_bot] at this
  rw [eq, this, mul_zero]

/-- In a family containing a nonzero element, take the minimum valuation.
We report both divisibility conclusions. -/
lemma shallowest {α : Type} (f : α → ℤ_[2]) (h : ∃ x, f x ≠ 0) :
    ∃ x t, f x ≠ 0 ∧ t = (f x).valuation ∧ (f x ∣ 2 ^ t) ∧ ∀ y, 2 ^ t ∣ f y := by
  classical
  have h' : ∃ t, ∃ x, f x ≠ 0 ∧ t = (f x).valuation := by
    obtain ⟨x,hx⟩ := h; exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,tx⟩ := Nat.find_spec h'
  refine ⟨x, _, hx, tx, by rw [tx]; exact slot_ge hx, fun y ↦ ?_⟩
  by_cases hy : f y = 0
  · rw [hy]; exact dvd_zero _
  · exact (slot_le hy _).mpr (Nat.find_min' h' ⟨y,hy,rfl⟩)

section Determinant
variable [DecidableEq ι] (S : Set (ι → ℤ_[2]))

private lemma found
    (seek : ∀ x : ι → ℤ_[2], x ≠ 0 → ∃ f ∈ S, f ⬝ᵥ x ≠ 0)
    (s : Finset ι) :
    ∃ A : Matrix ι ι ℤ_[2], A.det ≠ 0 ∧ ∀ i ∈ s, A i ∈ S := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨A,det,row⟩ := ih
    let x := Aᵀ.adjugate i
    have eval (f) : Aᵀ.cramer f i = f ⬝ᵥ x := by
      rw [cramer_eq_adjugate_mulVec, dotProduct_comm]; rfl
    have hx : x ≠ 0 := by
      intro eq
      have h := eval (A i)
      rw [cramer_transpose_row_self, Pi.single_eq_same, eq, dotProduct_zero] at h
      exact det h
    obtain ⟨f,hf,hfx⟩ := seek x hx
    refine ⟨A.updateRow i f, by rwa [← cramer_transpose_apply, eval], fun j hj ↦ ?_⟩
    by_cases e : j = i
    · rwa [e, updateRow_self]
    rw [updateRow_ne e]
    exact row _ ((Finset.mem_insert.mp hj).resolve_left e)

private lemma solve (A : Matrix ι ι ℤ_[2]) (hne : A.det ≠ 0) (v : ι → ℤ_[2])
    (hd : ∀ i, A.det ∣ Aᵀ.cramer v i) :
    v ∈ span ℤ_[2] (Set.range A.row) := by
  choose y hy using hd
  have e := Aᵀ.mulVec_cramer v
  rw [show Aᵀ.cramer v = A.det • y from funext hy, mulVec_transpose, det_transpose,
    smul_vecMul] at e
  rw [← range_vecMulLinear]
  exact ⟨y, funext fun i ↦ mul_left_cancel₀ hne (congrFun e i)⟩

end Determinant

/-- Given a family of rows detecting each nonzero column, extract `#ι`
generators of the lattice. It contains a fixed 2-power multiple of all rows. -/
lemma generators {α : Type} (f : α → ι → ℤ_[2])
    (seek : ∀ x : ι → ℤ_[2], x ≠ 0 → ∃ a, f a ⬝ᵥ x ≠ 0) :
    ∃ g : ι → α, span ℤ_[2] (Set.range (f ∘ g)) = span ℤ_[2] (Set.range f) ∧
      ∃ c : ℕ, ∀ x, (2 ^ c : ℤ_[2]) • x ∈ span ℤ_[2] (Set.range f) := by
  classical
  let M := {A : Matrix ι ι ℤ_[2] // ∀ i, A i ∈ Set.range f}
  have h : ∃ A : M, A.val.det ≠ 0 := by
    obtain ⟨A, ha, row⟩ := found (Set.range f) (fun x hx ↦ by
      obtain ⟨a,ha⟩ := seek x hx
      exact ⟨f a, ⟨a,rfl⟩, ha⟩) Finset.univ
    exact ⟨⟨A, fun i ↦ row i (Finset.mem_univ _)⟩, ha⟩
  obtain ⟨⟨A,row⟩, c, ne, _, dvd, all⟩ := shallowest _ h
  choose g hg using fun i ↦ row i
  have sub : span ℤ_[2] (Set.range A.row) ≤ span ℤ_[2] (Set.range f) :=
    span_mono (Set.range_subset_iff.mpr row)
  refine ⟨g, ?_, c, fun x ↦ sub ?_⟩
  · rw [show f ∘ g = A.row from funext hg]
    apply le_antisymm sub
    rw [span_le]
    rintro v hv
    refine solve A ne v fun i ↦ dvd.trans ?_
    rw [cramer_transpose_apply]
    refine all ⟨A.updateRow i v, fun j ↦ ?_⟩
    by_cases e : j = i
    · rwa [e, updateRow_self]
    rw [updateRow_ne e]
    exact row j
  · refine solve A ne _ fun i ↦ dvd.trans ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

/-- Fixed saturation defect `c` of a lattice, by Noetherianity. -/
lemma defect (Y : Submodule ℤ_[2] (ι → ℤ_[2])) :
    ∃ c : ℕ, ∀ (a b d : ℕ), b+c ≤ a+d → ∀ x ∈ Y, (∀ i, 2 ^ d ∣ x i) →
      ∃ z ∈ Y, (2 ^ a : ℤ_[2]) • x = (2 ^ b : ℤ_[2]) • z := by
  let colon (d : ℕ) := Y.comap (LinearMap.lsmul _ _ (2 ^ d))
  have mono : Monotone colon := by
    refine monotone_nat_of_le_succ fun d x h ↦ ?_
    change (2 ^ (d+1) : ℤ_[2]) • x ∈ Y
    rw [pow_succ', mul_smul]
    exact Y.smul_mem _ h
  have W : WellFounded (fun p q : Submodule ℤ_[2] (ι → ℤ_[2]) ↦ q < p) :=
    IsNoetherian.wf inferInstance
  obtain ⟨c,hc⟩ := W.min_mem (Set.range colon) (Set.range_nonempty colon)
  refine ⟨c, fun a b d le x hx hd ↦ ?_⟩
  have inc : colon d ≤ colon c := by
    rcases le_total d c with h|h
    · exact mono h
    by_contra hn
    exact W.not_lt_min _ (Set.mem_range_self d) (by rw [← hc]; exact lt_of_le_not_ge (mono h) hn)
  choose y hy using hd
  have e : x = (2 ^ d : ℤ_[2]) • y := funext hy
  rw [e] at hx ⊢
  have hyc : (2 ^ c : ℤ_[2]) • y ∈ Y := inc (show y ∈ colon d from hx)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
  refine ⟨_, Y.smul_mem (2 ^ k) hyc, ?_⟩
  simp only [← mul_smul, ← pow_add, hk, add_assoc, add_comm c k]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank
