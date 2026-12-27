module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilDefs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

/-!
# Homogeneous pencil coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

variable (P : Pencil)

/-- Homogeneous U-coordinate index for a single pencil. -/
def HMon (d : ℕ) := {m : P.Mon // P.weight m = d}

def power (a : ℚ) (k : ℕ) : ℕ := ⌊a * k / P.deg⌋₊

def taylor (p : P.Point) (d m : ℕ) :
    Matrix (Fin m) (P.HMon d) (AlgebraicClosure ℚ) :=
  .of fun i j => PowerSeries.coeff i (P.term p j.1)

/-- Index by generator and exponent of X. -/
def hMonEquiv (d : ℕ) : P.HMon d ≃ (Σ g : P.Gen, Fin (d + 1 - P.start g)) where
  toFun
    | ⟨⟨g,x,y⟩,h⟩ => ⟨g, x, by change P.start g + x + y = d at h; omega⟩
  invFun
    | ⟨g,x,h⟩ => ⟨⟨g,x,d-(P.start g+x)⟩, by change P.start g + x + (d - (P.start g + x)) = d; omega⟩
  left_inv := by
    rintro ⟨⟨g,x,y⟩, h⟩
    change P.start g + x + y = d at h
    apply Subtype.ext
    show PencilMon.mk _ _ _ = _
    simpa using show d - (P.start g + x) = y by omega
  right_inv := by rintro ⟨g,x,h⟩; rfl

instance hMonFintype (d : ℕ) : Fintype (P.HMon d) :=
  Fintype.ofEquiv _ (P.hMonEquiv d).symm

lemma card_hMon (d : ℕ) :
    Fintype.card (P.HMon d) = ∑ g, (d+1-P.start g) := by
  rw [Fintype.card_congr (P.hMonEquiv d)]
  simp

/-- Include a homogeneous array in the graded vector space. -/
def inflate (d : ℕ) {K : Type*} [Semiring K] :
    (P.HMon d → K) →ₗ[K] (P.Mon →₀ K) where
  toFun x := ∑ m, Finsupp.single m.1 (x m)
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, Finsupp.smul_single]

lemma inflate_hMon (d : ℕ) {K : Type*} [Semiring K]
    (x : P.HMon d → K) (m : P.HMon d) : P.inflate d x m.1 = x m := by
  classical
  simp [inflate, Finsupp.single_apply, ← show ∀ n : P.HMon d, n = m ↔ n.1 = m.1 from
    fun _ => ⟨by rintro rfl; rfl, Subtype.ext⟩]

lemma inflate_of_ne (d : ℕ) {K : Type*} [Semiring K]
    (x : P.HMon d → K) {m : P.Mon} (h : P.weight m ≠ d) : P.inflate d x m = 0 := by
  classical
  have : ∀ n : P.HMon d, n.1 ≠ m := by rintro n rfl; exact h n.2
  simp [inflate, this]

local notation "𝕂" => AlgebraicClosure ℚ

lemma pure_inflate (d : ℕ) (x : P.HMon d → 𝕂) : P.Pure (P.inflate d x) d :=
  fun _ h => by_contra fun hm => h (P.inflate_of_ne d x hm)


lemma inflate_injective (d : ℕ) {K : Type*} [Semiring K] :
    Function.Injective (P.inflate d (K := K)) := fun x _ h => by
  ext m
  rw [← P.inflate_hMon d x m, h, P.inflate_hMon]

lemma inflate_of_pure (d : ℕ) {s : P.Mon →₀ 𝕂} (hs : P.Pure s d) :
    P.inflate d (fun m => s m.1) = s := by
  ext m
  by_cases h : P.weight m = d
  · exact P.inflate_hMon d _ ⟨m,h⟩
  rw [P.inflate_of_ne d _ h]
  exact (not_not.mp (mt (hs m) h)).symm

lemma expansion_inflate (p : P.Point) (d : ℕ) (x : P.HMon d → 𝕂) :
    P.expansion p (P.inflate d x) = ∑ m, x m • P.term p m.1 := by
  simp [inflate, PencilData.expansion]

lemma taylor_mulVec (p : P.Point) (d m : ℕ) (x : P.HMon d → 𝕂) (j : Fin m) :
    (P.taylor p d m).mulVec x j =
    PowerSeries.coeff j (P.expansion p (P.inflate d x)) := by
  simp [expansion_inflate, Matrix.mulVec, taylor, dotProduct, mul_comm]

lemma taylor_mulVec_eq_zero_iff (p : P.Point) (d m : ℕ) (x : P.HMon d → 𝕂) :
    (P.taylor p d m).mulVec x = 0 ↔
      (m : ℕ∞) ≤ (P.expansion p (P.inflate d x)).order := by
  simp [funext_iff, taylor_mulVec, Fin.forall_iff]
  exact ⟨PowerSeries.nat_le_order _ _, fun h i hi =>
    PowerSeries.coeff_of_lt_order i (lt_of_lt_of_le (by exact_mod_cast hi) h)⟩

lemma card_hMon_upper (d : ℕ) :
    Fintype.card (P.HMon d) ≤ (d+1) * P.deg := by
  rw [card_hMon]
  apply le_trans (b := ∑ _g : P.Gen, (d+1))
  · exact Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
  · simp [PencilData.deg, mul_comm]

lemma card_hMon_lower (d : ℕ) :
    (d+1) * P.deg ≤ Fintype.card (P.HMon d) + ∑ g, P.start g := by
  rw [card_hMon, ← Finset.sum_add_distrib]
  apply le_trans (b := ∑ _g : P.Gen, (d+1))
  · simp [PencilData.deg, mul_comm]
  · apply Finset.sum_le_sum; intro g _; omega

instance hMonNonempty (d : ℕ) : Nonempty (P.HMon d) :=
  ⟨⟨⟨P.unit,d,0⟩, by simp [PencilData.weight, (P.good.start_eq_zero _).mpr rfl]⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
