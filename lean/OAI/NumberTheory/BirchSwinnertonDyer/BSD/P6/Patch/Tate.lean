module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj

/-!
Tate rank-one frame for patching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common

variable {p : Primes}

theorem κ_continuous (p : Primes) : Continuous (κ p) :=
  Units.continuous_val.comp (cyc_continuous ℚ p)

theorem κ_quiet (p : Primes) : Quiet {p} (κ p) 1 := by
  intro q hq g hg
  change (cyc ℚ p g).val = 1
  rw [cyc_inertia (ratPlace q) (mt Finset.mem_singleton.mpr hq : q ≠ p) hg]; rfl

theorem κ_conj (p : Primes) : κ p qbarConj = -1 := by
  change (cyc ℚ p qbarConj).val = _
  rw [cyc_qbarConj]; rfl

/-- Rank-one Tate representation. -/
def tate (p : Primes) : RepMat Γ Unit ℤ_[p] :=
  (Matrix.scalar Unit).toMonoidHom.comp (κ p)

theorem tate_apply (g : Γ) : tate p g = Matrix.scalar Unit (κ p g) := rfl

theorem tate_entry (g : Γ) (i j : Unit) : tate p g i j = κ p g := rfl

theorem tate_ready (p : Primes) : Ready {p} (tate p) where
  continuous := continuous_matrix fun _ _ => κ_continuous p
  quiet q hq g hg := by rw [tate_apply, κ_quiet p q hq g hg, map_one]

theorem arithDual_tate (p : Primes) (g : Γ) : arithDual (tate p) g = 1 := by
  ext
  change κ p g * κ p g⁻¹ = 1
  rw [← map_mul, mul_inv_cancel, map_one]

variable {A : Type*} [CommRing A]

theorem wheel_tate (p q : Primes) (i : ℤ_[p] →+* A) (χ : Γ →* A) :
    wheel (tate p) q i χ = 1 - χ (ratPlace q).arithFrob := by
  rw [wheel, Matrix.det_unique, pushM_apply, arithDual_tate]; simp

theorem tate_spread (i : ℤ_[p] →+* A) (h : (-1 : A) ≠ 1) :
    Spread (tate p) 1 i where
  span := by
    apply top_unique
    intro x _
    have : x = x () () • pushM i (tate p) 1 := by ext; simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  arch := by
    rw [map_one, one_smul]
    intro e
    apply h
    have := congr($e () ())
    simpa [pushM_apply, tate_entry, κ_conj] using this

theorem tate_frame (p : Primes) :
    Frame {p} (tate p) (fun _ => 1) 1 where
  pos := by simp
  le := by simp
  mem := by simp
  ready := tate_ready p
  bright := by simp
  spread := tate_spread _ (by norm_num)

theorem tate_vertical (h : 3 ≤ p.val) :
    Vertical (tate p) 1 := by
  apply tate_spread
  intro e
  have eq : ((2:ℕ):ZMod p.val) = 0 := by
    rw [Nat.cast_ofNat, show (2:ZMod p.val) = 1 + 1 from one_add_one_eq_two.symm]
    exact neg_eq_iff_add_eq_zero.mp e
  have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff _ p.val _).mp eq)
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
