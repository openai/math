module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Patent
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant.Sound
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.SceneBounds

/-!
# A frame chip test by sparse coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant

open Pulse LatticeModifications Fr Digit Matrix.GeneralLinearGroup FieldSetup

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P : PlaceTower} {E : GField} {p : Nat.Primes} {v : AbovePrime E p}
  (l : P.Lens E v)

def loc (v : AbovePrime E p) : GL ι E →* GL ι v.val.Comp :=
  map (algebraMap _ _)

def flash : GL ι E →* Fr p.val ι :=
  (map l.fr.toRingHom).comp (loc v)

def rise (p : Nat.Primes) (n : ι → ℕ) : Fr p.val ι :=
  gdiag fun i => (Coil.beta p).z ^ n i

def chip (C : GL ι E) (n : ι → ℕ) : Fr p.val ι :=
  (flash l C)⁻¹ * rise p n

lemma rise_int (n : ι → ℕ) (d : ℝ) : IntM d (rise p n).val := by
  rw [rise, val_gdiag]
  intro i j
  by_cases e : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Units.val_pow_eq_pow_val]
    exact (isInt_algebraMap _).pow _
  · simp [e]



private lemma whole_iff (v : AbovePrime E p) (G : GL ι E) :
    Whole (loc v G) ↔ ∀ i j, v.val.toPlace.abv (G i j) ≤ 1 := by
  unfold Whole
  change (∀ i j, ‖algebraMap E v.val.toPlace.Comp (G i j)‖ ≤ 1) ↔ _
  simp only [Place.norm_algebraMap]

lemma same_iff (v : AbovePrime E p) (G : GL ι E) :
    Same (loc v G) 1 ↔ Sound v.val G := by
  rw [Same, inv_one, one_mul, mul_one, ← map_inv, whole_iff, whole_iff]
  exact ⟨fun h => ⟨h.2,h.1⟩, fun h => ⟨h.back,h.direct⟩⟩

lemma Sound.inv {G : GL ι E} (h : Sound v.val G) : Sound v.val G⁻¹ :=
  ⟨h.back, by rw [inv_inv]; exact h.direct⟩

lemma flash_int {G : GL ι E} (s : Sound v.val G) (d : ℝ) : IntM d (flash l G).val := by
  have h := l.subAt ((same_iff v G).mpr s).2 d
  rw [map_one, SubAt, inv_one, one_mul] at h
  exact h

lemma chip_le {C : GL ι E} (s : Sound v.val C) (n : ι → ℕ) (d : ℝ) :
    SubAt d (chip l C n) 1 := by
  rw [SubAt, inv_one, one_mul, chip, ← map_inv]
  exact (flash_int l s.inv d).mul (rise_int n d)

private lemma ratio (p : Nat.Primes) (d : ℝ) (a b : ℕ)
    (x : FrameC p.val) (h : IsInt d x) (le : a ≤ b) :
    IsInt d (((Coil.beta p).z ^ a)⁻¹.val * (x * ((Coil.beta p).z ^ b).val)) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [mul_left_comm, pow_add, Units.val_mul, ← mul_assoc ((Coil.beta p).z ^ a)⁻¹.val,
    Units.inv_mul, one_mul, Units.val_pow_eq_pow_val]
  exact h.mul ((isInt_algebraMap _).pow _)

lemma through {C D G : GL ι E} (eq : D = G * C) (s : Sound v.val G)
    (n : ι → ℕ) (h : ∀ i j, G i j ≠ 0 → n i ≤ n j) (d : ℝ) :
    SubAt d (chip l C n) (chip l D n) := by
  rw [SubAt, chip, chip, mul_inv_rev, inv_inv, eq, map_mul, mul_assoc, mul_assoc,
    mul_inv_cancel_left, rise, ← map_inv]
  intro i j
  rw [gdiag_mul, mul_gdiag, Pi.inv_apply]
  by_cases q : G i j = 0
  · have z : flash l G i j = 0 := by
      change l.fr.toRingHom (algebraMap _ _ (G i j)) = _
      rw [q, map_zero, map_zero]
    simp [z]
  · exact ratio p d _ _ _ (flash_int l s d i j) (h i j q)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant
