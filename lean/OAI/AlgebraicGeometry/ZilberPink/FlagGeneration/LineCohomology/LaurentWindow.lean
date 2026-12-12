module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LaurentColumns

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Finite coordinate packets
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix
variable {n : Type}

abbrev Idx (n : Type) (d : ℕ) := Fin d × n

/-- Read a window of coefficients. -/
def window (b : ℤ) (d : ℕ) : Col n R →ₗ[R] (Idx n d → R) :=
  LinearMap.pi fun j => (cf (b+j.1.val)).comp (LinearMap.proj j.2)

lemma window_apply (b : ℤ) (d : ℕ) (x : Col n R) (j) :
    window b d x j = cf (b+j.1.val) (x j.2) := rfl

@[simp] lemma carry_window (φ : R →+* S) (b : ℤ) (d : ℕ) (x : Col n R) :
    carry φ (window b d x) = window b d (carry (lmap φ) x) := rfl

variable {d : ℕ} [DecidableEq n] [Fintype n]

/-- Pack a window of coefficients. -/
def pack (b : ℤ) : (Idx n d → R) →ₗ[R] Col n R where
  toFun v := ∑ j, v j • peg (b+j.1.val) j.2
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum]

lemma pack_eq (b : ℤ) (v : Idx n d → R) :
    pack b v = ∑ j, v j • peg (b+j.1.val) j.2 := rfl

omit [DecidableEq n] [Fintype n] in
lemma carry_lmap_smul (φ : R →+* S) (r : R) (x : Col n R) :
    carry (lmap φ) (r • x) = φ r • carry (lmap φ) x :=
  funext fun _ => lmap_smul ..

@[simp] lemma carry_pack (φ : R →+* S) (b : ℤ) (v : Idx n d → R) :
    carry (lmap φ) (pack b v) = pack b (carry φ v) := by
  simp only [pack_eq, map_sum, carry_lmap_smul, carry_peg, carry_apply]

@[simp] lemma pack_single (b : ℤ) (j : Idx n d) (r : R) :
    pack b (Pi.single j r) = r • peg (b+j.1.val) j.2 := by
  simp [pack_eq, Pi.single_apply, ite_smul]

lemma pack_lo (b : ℤ) (v : Idx n d → R) :
    From (pack b v) b :=
  Caps.sum fun j _ => (Caps.peg (by change b ≤ b+_; omega)).smul _

lemma pack_up (b : ℤ) (v : Idx n d → R) :
    UpTo (pack b v) (b+d-1) :=
  Caps.sum fun j _ => (Caps.peg (by change b+_ ≤ b+d-1; omega)).smul _

lemma cf_pack (b : ℤ) (v : Idx n d → R) (j : Fin d) (i : n) :
    cf (b+j.val) (pack b v i) = v (j,i) := by
  simp [pack_eq, Fintype.sum_prod_type, peg_apply, Finset.sum_apply, Fin.val_inj]

@[simp] lemma window_pack (b : ℤ) (v : Idx n d → R) :
    window b d (pack b v) = v :=
  funext fun j => cf_pack b v j.1 j.2

omit [DecidableEq n] [Fintype n] in
lemma window_eq_zero {b : ℤ} {x : Col n R} :
    window b d x = 0 ↔ ∀ i k, b ≤ k → k < b+d → cf k (x i) = 0 := by
  constructor
  · intro h i k hk hl
    have := congrFun h (⟨(k-b).toNat, by omega⟩, i)
    simpa [window_apply, Int.toNat_of_nonneg (sub_nonneg.mpr hk)] using this
  · intro h; funext j; exact h j.2 _ (by omega) (by omega)

lemma pack_window {b : ℤ} {x : Col n R}
    (hl : From x b) (hu : UpTo x (b+d-1)) :
    pack b (window b d x) = x := by
  funext i
  apply cf_ext; intro k
  rcases lt_or_ge k b with hk|hk
  · rw [pack_lo b _ i k hk, hl i k hk]
  rcases lt_or_ge k (b+d) with h|h
  · let j : Fin d := ⟨(k-b).toNat, by omega⟩
    rw [show k = b+j.val by dsimp [j]; omega, cf_pack, window_apply]
  · have h' : b+d-1 < k := by omega
    rw [pack_up b _ i k h', hu i k h']
