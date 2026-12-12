module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LaurentConnection

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Finite Laurent reduction

 Inverting the leading term, we iterate
a linear update with strictly falling weights. This gives
both a primitive for the polar part at infinity and, after
nonnegative truncation, reduction to low terms.
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

namespace LaurentComplex
variable (U : LaurentComplex R d n)
variable [Algebra ℚ R] [Algebra ℚ S]

/-- Inverse leading term, keeping selected powers. -/
def snap (s : Set ℤ) : Col n R →ₗ[R] Col n R :=
  LinearMap.pi fun i =>
    (trim s).comp ((alter fun j => algebraMap ℚ R ((factor (j-U.δ i))⁻¹)).comp
      ((T (-(d:ℤ)) : LP R) • LinearMap.proj i))

lemma snap_apply (s : Set ℤ) (a) (i) :
    U.snap s a i = trim s (alter (fun j => algebraMap ℚ R ((factor (j-U.δ i))⁻¹))
      (T (-(d:ℤ)) * a i)) := rfl

lemma cf_snap (s : Set ℤ) (a) (i j) [Decidable (j ∈ s)] :
    cf j (U.snap s a i) =
      if j ∈ s then algebraMap ℚ R ((factor (j-U.δ i))⁻¹) * cf (j+d) (a i) else 0 := by
  rw [snap_apply, cf_trim, cf_alter, cf_T_mul, sub_neg_eq_add]

@[simp] lemma carry_snap (φ : R →+* S) (s : Set ℤ) (a) :
    carry (lmap φ) (U.snap s a) = (U.map φ).snap s (carry (lmap φ) a) := by
  classical
  funext i; apply cf_ext; intro j
  simp only [carry_apply, cf_lmap, cf_snap, map_δ]
  have h : ∀ r, φ (algebraMap ℚ R r) = algebraMap ℚ S r :=
    RingHom.congr_fun (Subsingleton.elim (φ.comp _) _)
  split
  · rw [map_mul, h]
  · rw [map_zero]

variable {s : Set ℤ} {a : Col n R} {k : ℤ}

lemma cf_snap_zero {i j} (h : j ∈ s) :
    cf j (U.snap s a i) = 0 ↔ cf (j+d) (a i) = 0 := by
  classical
  rw [cf_snap, ite_eq_left h]
  exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero (factor_ne _))).map _).mul_right_eq_zero

lemma snap_wt (h : Wt U.δ a (k+d)) :
    Wt U.δ (U.snap s a) k := by
  intro i
  rw [snap_apply]
  exact ((((Bound.T _).mul (h i)).alter _).trim _).mono (by dsimp only; omega)

lemma snap_plus (a) : Plus (U.snap (Set.Ici 0) a) := by
  intro i
  rw [snap_apply]; exact Bound.cut fun _ h => h

lemma snap_down (r : U.Reg) (h : Wt U.δ (U.snap s a) k) :
    Wt U.δ (U.snap s (a - U.D (U.snap s a))) (k-1) := by
  classical
  rw [map_sub]
  refine (h.sub (U.snap_wt (r.D_wt h))).wt_down fun i => ?_
  rw [Pi.sub_apply, map_sub, sub_eq_zero, cf_snap U s (U.D _)]
  split
  · rw [r.D_top h, add_sub_cancel_right, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (factor_ne _), map_one, one_mul]
  · rw [cf_snap, ite_eq_right ‹_›]

/-- Iterate x ← x + snap(a-Dx). -/
def scan (s : Set ℤ) : ℕ → (Col n R →ₗ[R] Col n R) :=
  Nat.rec 0 fun _ F => F + (U.snap s).comp (LinearMap.id - U.D.comp F)

@[simp] lemma scan_zero (s : Set ℤ) (a) : U.scan s 0 a = 0 := rfl

lemma scan_succ (s : Set ℤ) (j : ℕ) (a) :
    U.scan s (j+1) a = U.scan s j a + U.snap s (a - U.D (U.scan s j a)) := rfl

@[simp] lemma carry_scan (φ : R →+* S) (s : Set ℤ) (j : ℕ) (a) :
    carry (lmap φ) (U.scan s j a) = (U.map φ).scan s j (carry (lmap φ) a) := by
  induction j with
  | zero => simp
  | succ j ih => simp only [scan_succ, map_add, carry_snap, map_sub, carry_D, ih]

lemma scan_wt (r : U.Reg) (h : Wt U.δ a (k+d)) (j : ℕ) :
    Wt U.δ (U.snap s (a - U.D (U.scan s j a))) (k-j) := by
  induction j with
  | zero =>
    rw [scan_zero, map_zero, sub_zero, Nat.cast_zero, sub_zero]
    exact U.snap_wt h
  | succ j ih =>
    rw [scan_succ, map_add, ← sub_sub, Nat.cast_succ, ← sub_sub]
    exact U.snap_down r ih

lemma scan_minus (r : U.Reg) {j : ℕ} (h : Wt U.δ a (j+d : ℤ)) :
    Wt U.δ (a - U.D (U.scan Set.univ j a)) d := by
  intro i m hm
  rw [← sub_add_cancel m (d:ℤ)]
  exact (U.cf_snap_zero (Set.mem_univ _)).mp (U.scan_wt r h j i _ (by dsimp only at *; omega))

lemma scan_plus (j : ℕ) (a) : Plus (U.scan (Set.Ici 0) j a) := by
  induction j with
  | zero => exact Caps.zero
  | succ j ih => exact ih.add (U.snap_plus _)

lemma scan_low (r : U.Reg) {j : ℕ} (h : Wt U.δ a j) :
    UpTo (a - U.D (U.scan (Set.Ici 0) (j + amp U.δ + 1) a)) (d-1) := by
  intro i m hm
  change (d:ℤ)-1 < m at hm
  rw [← sub_add_cancel m (d:ℤ)]
  have h' : Wt U.δ a (j+d : ℤ) := h.wt_mono (by omega)
  apply (U.cf_snap_zero (s := Set.Ici 0) (Set.mem_Ici.mpr (by omega))).mp
  apply U.scan_wt r h'
  dsimp only
  have := amp_bound U.δ i
  omega

/-- Solve the high coefficients by a Plus column. -/
def solve (a : Col n R) : Col n R :=
  U.scan (Set.Ici 0) (ceiling U.δ a + amp U.δ + 1) a

lemma solve_plus (a) : Plus (U.solve a) :=
  U.scan_plus _ _

lemma solve_low (r : U.Reg) (a) : UpTo (a - U.D (U.solve a)) (d-1) :=
  U.scan_low r (wt_ceiling U.δ a)

namespace Reg
variable {U} (r : U.Reg)
include r

lemma solve_eq {x} (hx : Plus x) (hl : UpTo (a - U.D x) (d-1)) :
    U.solve a = x := by
  apply sub_eq_zero.mp
  apply r.D_low ((U.solve_plus _).sub hx)
  rw [map_sub, ← sub_sub_sub_cancel_left _ _ a]
  exact hl.sub (U.solve_low r _)

lemma solve_low_zero (ha : UpTo a (d-1)) :
    U.solve a = 0 :=
  r.solve_eq Caps.zero (by rw [map_zero, sub_zero]; exact ha)

lemma solve_D {x} (hx : Plus x) :
    U.solve (U.D x) = x :=
  r.solve_eq hx (by rw [sub_self]; exact Caps.zero)

def solver : Col n R →ₗ[R] Col n R where
  toFun := U.solve
  map_add' a b := r.solve_eq ((U.solve_plus _).add (U.solve_plus _)) (by
    rw [map_add, add_sub_add_comm]
    exact (U.solve_low r _).add (U.solve_low r _))
  map_smul' c a := r.solve_eq ((U.solve_plus _).smul _) (by
    rw [RingHom.id_apply, map_smul, ← smul_sub]
    exact (U.solve_low r _).smul _)

lemma solver_apply (a) : r.solver a = U.solve a := rfl

end Reg

lemma carry_solve (φ : R →+* S) (r : (U.map φ).Reg) (a) :
    carry (lmap φ) (U.solve a) = (U.map φ).solve (carry (lmap φ) a) := by
  rw [solve, carry_scan]
  symm
  apply r.solve_eq ((U.map φ).scan_plus _ _)
  exact (U.map φ).scan_low r ((wt_ceiling U.δ a).carry φ)
