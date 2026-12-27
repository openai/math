module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Samples
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lot.Count
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Comparing lattices, I

The sample lattice and the ring of integers at finite stages.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lot
open BSDSpec.Mazur
open Nat (Primes)

variable {p : Primes} {u : ℕ}

/-- A factorization of the Frobenius polynomial. -/
structure Cut (p : Primes) (u : ℕ) where
  r : Z p
  s : Z p
  d : Z p
  linear : r + d * p.val = p.val + 1 - u
  quad : d * r - s = 1
  cubic : d * s = 0
  safe : IsUnit (p.val - r - s)

variable {a : ℤ} {α : Z p}

private theorem plus {x y : Z p} (hx : IsUnit x) (hy : ¬ IsUnit y) : IsUnit (x + y) :=
  (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    (show IsUnit (x + y + -y) by simpa using hx)).resolve_right (fun h => hy (by simpa using h.neg))

private theorem nonunit : ¬ IsUnit (p.val : Z p) :=
  PadicInt.irreducible_p.not_isUnit

open Polynomial in
theorem unitRoot_exists (ha : ¬ (p.val : ℤ) ∣ a) : ∃ α : Z p, UnitRoot a α := by
  have hv : IsUnit (a : Z p) := by
    by_contra hn
    exact ha ((PadicInt.norm_int_lt_one_iff_dvd a).mp (PadicInt.not_isUnit_iff.mp hn))
  let f : (Z p)[X] := X * (X - C (a : Z p)) + C (p.val : Z p)
  have hd : ‖aeval (a : Z p) (derivative f)‖ = 1 := by simpa [f] using PadicInt.isUnit_iff.mp hv
  obtain ⟨α,hα,hs,-⟩ := hensels_lemma (F := f) (a := (a : Z p)) (by
    rw [hd,one_pow]
    simpa [f] using PadicInt.not_isUnit_iff.mp (nonunit (p := p)))
  rw [hd] at hs
  refine ⟨α,by simpa using plus hv (PadicInt.not_isUnit_iff.mpr hs),?_⟩
  simp [f] at hα
  linear_combination hα

theorem ord_safe (hα : UnitRoot a α) : IsUnit (p.val - α) := by
  rw [sub_eq_add_neg, add_comm]; exact plus hα.1.neg nonunit

variable (hu : a = p.val + 1 - (u : ℤ))
include hu

private theorem cast_u : (a : Z p) = p.val + 1 - u := by rw [hu]; push_cast; rfl

def ord (hα : UnitRoot a α) : Cut p u where
  r := α
  s := 0
  d := hα.1.unit⁻¹.val
  linear := by
    let d := hα.1.unit⁻¹.val
    have hd : d * α = 1 := Units.inv_mul _
    rw [← cast_u hu]
    linear_combination d * hα.2 - (α - (a : Z p)) * hd
  quad := by rw [sub_zero]; exact Units.inv_mul _
  cubic := mul_zero _
  safe := by rw [sub_zero]; exact ord_safe hα

theorem supers_unit (ha : (p.val : ℤ) ∣ a) : IsUnit (u : Z p) := by
  have hn : ¬ IsUnit (-(a : Z p)) := by
    rw [PadicInt.not_isUnit_iff, norm_neg, PadicInt.norm_int_lt_one_iff_dvd]
    exact ha
  rw [show (u : Z p) = 1 + p.val + -a from by rw [cast_u hu]; ring]
  exact plus (plus isUnit_one nonunit) hn

def supers (ha : (p.val : ℤ) ∣ a) : Cut p u where
  r := a
  s := -1
  d := 0
  linear := by rw [zero_mul, add_zero, cast_u hu]
  quad := by simp
  cubic := zero_mul _
  safe := by
    convert supers_unit hu ha using 1
    rw [cast_u hu]; ring

omit hu

/-- The deep ball. -/
def deep (p : Primes) (n : ℕ) : Submodule (Z p) (Sky p) :=
  (ball p n).map (p.val^2 • LinearMap.id)

theorem mem_deep (n : ℕ) (x : Sky p) :
    x ∈ deep p n ↔ ∃ y ∈ ball p n, p.val^2 • y = x := Iff.rfl

theorem deep_le (p : Primes) (n : ℕ) : deep p n ≤ ball p n := by
  rintro _ ⟨y,hy,rfl⟩
  exact nsmul_mem hy _

private abbrev sub (p : Primes) (n : ℕ) : Submodule (Z p) (Sky p) :=
  (level p n).toSubmodule.restrictScalars _

private theorem ball_inf (p : Primes) (n : ℕ) : ball p (n+1) ⊓ sub p n = ball p n := by
  exact le_antisymm (fun _ h => ⟨h.2,h.1.2⟩) (fun _ h => ⟨ball_mono p (Nat.le_succ n) h,h.1⟩)

private theorem deep_inf (p : Primes) (n : ℕ) : deep p (n+1) ⊓ sub p n = deep p n := by
  refine le_antisymm ?_ (le_inf ?_ (fun _ h => (deep_le p n h).1))
  · rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
    refine ⟨x,⟨?_,hx.2⟩,rfl⟩
    let c : K p := (p.val^2 : ℕ)
    have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ p.property.ne_zero)
    apply ((level p n).toSubmodule.smul_mem_iff hc).mp
    rw [show c = (p.val^2 : ℕ) from rfl, Nat.cast_smul_eq_nsmul]
    exact hn
  · exact Submodule.map_mono (ball_mono p (Nat.le_succ n))

namespace Cut

variable (q : Cut p u)

def D (g : A p) (n : ℕ) : Sky p :=
  spin p g (raw (dial p) q.r q.s n)

theorem D_zero (g : A p) : q.D g 0 = q.D 1 0 := by rw [D,D,raw_base, AlgEquiv.commutes, AlgEquiv.commutes]

theorem D_base (g : A p) :
    (p.val - q.r - q.s) • q.D g 0 = p.val := by
  have h := (q.safe.map (algebraMap (Z p) (K p))).ne_zero
  rw [D, raw_base, AlgEquiv.commutes, ← IsScalarTower.algebraMap_smul (K p),
    Algebra.smul_def, ← map_mul]
  rw [map_sub, map_sub, map_natCast] at h ⊢
  erw [mul_div_cancel₀ _ h, map_natCast]

theorem D_zero_mem (g : A p) (U : Submodule (Z p) (Sky p)) :
    q.D g 0 ∈ U ↔ (p.val : Sky p) ∈ U := by
  rw [← q.D_base g]
  exact (U.smul_mem_iff_of_isUnit q.safe).symm

theorem D_rec (g : A p) (m : ℕ) :
    p.val • q.D g m - q.r • q.D g (m-1) - q.s • q.D g (m-2) =
      p.val • spin p g ((dial p).ζ m) := by
  cases m with
  | zero =>
    have h := q.D_base g
    rw [ζ_zero,map_one,nsmul_one]
    rwa [sub_smul, sub_smul, Nat.cast_smul_eq_nsmul] at h
  | succ m =>
    have hn : (p.val : Sky p) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
    rw [D,raw_step,map_add,map_div₀,map_add,auto_smul,auto_smul,map_natCast,smul_add,
      nsmul_eq_mul (a := _ / _),mul_div_cancel₀ _ hn,
      ← IsScalarTower.algebraMap_smul (K p) q.r, ← IsScalarTower.algebraMap_smul (K p) q.s]
    erw [sub_sub,add_sub_cancel_right]

def R (n : ℕ) : Submodule (Z p) (Sky p) :=
  Submodule.span _ {y | ∃ m ≤ n, ∃ g, q.D g m = y}

theorem D_mem (g : A p) {m n : ℕ} (h : m ≤ n) : q.D g m ∈ q.R n :=
  Submodule.subset_span ⟨m,h,g,rfl⟩

theorem R_le {n : ℕ} {U : Submodule (Z p) (Sky p)}
    (h : ∀ m ≤ n, ∀ g, q.D g m ∈ U) : q.R n ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,g,rfl⟩
  exact h m hm g

theorem R_pile (n : ℕ) : q.R n ≤ pile q.r q.s :=
  q.R_le (fun m _ g => Submodule.subset_span ⟨m,g,rfl⟩)

private theorem R_mono : Monotone q.R :=
  fun _ _ h => q.R_le (fun _ le g => q.D_mem g (le.trans h))

private theorem R_base (n : ℕ) : (p.val : Sky p) ∈ q.R n :=
  (q.D_zero_mem 1 _).mp (q.D_mem _ (Nat.zero_le _))

private theorem R_level (n : ℕ) : q.R n ≤ sub p n :=
  q.R_le (fun m hm g => level_mono p hm (spin_mem g (raw_mem _ _ m)))

private theorem deep_R_aux (n : ℕ) :
    ball p n ≤ (q.R n).comap (p.val • LinearMap.id) := by
  induction n with
  | zero =>
    rw [ball_zero,Submodule.span_singleton_le_iff_mem]
    change p.val • (1 : Sky p) ∈ q.R _
    rw [nsmul_one]
    exact q.R_base 0
  | succ n ih =>
    refine ball_step n _ (ih.trans (Submodule.comap_mono (q.R_mono (Nat.le_succ _)))) (fun b => ?_)
    let g := up (n+1) b
    change p.val • spin p g _ ∈ q.R _
    rw [← q.D_rec]
    exact sub_mem (sub_mem (nsmul_mem (q.D_mem g le_rfl) _) ((q.R _).smul_mem _ (q.D_mem g (Nat.sub_le ..))))
      ((q.R _).smul_mem _ (q.D_mem g (Nat.sub_le ..)))

theorem deep_R (n : ℕ) : deep p n ≤ q.R n := by
  rintro _ ⟨x,hx,rfl⟩
  change p.val^2 • x ∈ _
  rw [pow_two, mul_smul]
  exact nsmul_mem (q.deep_R_aux n hx) _

private theorem diff (n : ℕ) (g : A p) :
    q.D g (n+1) - spin p g ((dial p).ζ (n+1)) ∈ sub p n := by
  rw [D, ← map_sub]
  exact spin_mem g (raw_sub_mem _ _ n)

private theorem same (n : ℕ) :
    ball p (n+1) ⊔ sub p n = q.R (n+1) ⊔ sub p n := by
  apply le_antisymm <;> apply sup_le _ le_sup_right
  · refine ball_step n _ (fun _ h => Submodule.mem_sup_right h.1) (fun b => ?_)
    rw [dial_seat]
    let g := up (n+1) b
    have h := q.diff n g
    rw [← sub_sub_self (q.D g (n+1)) (spin p _ _)]
    exact sub_mem (Submodule.mem_sup_left (q.D_mem g le_rfl)) (Submodule.mem_sup_right h)
  · refine q.R_le (fun m hm g => ?_)
    obtain lt|rfl := lt_or_eq_of_le hm
    · exact Submodule.mem_sup_right (q.R_level n (q.D_mem g (Nat.lt_succ_iff.mp lt)))
    rw [← sub_add_cancel (q.D g _) (spin p g ((dial p).ζ (n+1)))]
    apply add_mem (Submodule.mem_sup_right (q.diff n g))
    rw [← seat_reduce g (ζ_mem p (n+1))]
    exact Submodule.mem_sup_left (seat_mem_ball _ _)

/-- R is thick: its index above the deep ball is comparable with the index for the full ball. -/
theorem thick (n : ℕ) :
    co (ball p n) (deep p n) ∣ p.val * co (q.R n) (deep p n) := by
  induction n with
  | zero =>
    apply (co_mono (show ball p 0 ≤ ball p 0 ⊔ q.R 0 from le_sup_left) _).trans
    rw [← co_mul (q.deep_R 0) le_sup_right, co_sup,mul_comm]
    refine mul_dvd_mul_right (cyclic _ _ 1 _ p.property.ne_zero ?_ ?_) _
    · rw [nsmul_one]; exact q.R_base 0
    · rw [ball_zero]; exact le_sup_right
  | succ n ih =>
    apply step _ _ _ _ (deep_le ..) (q.deep_R _) (q.same n)
    rw [ball_inf, deep_inf]
    exact ih.trans (mul_dvd_mul_left _ (co_mono (le_inf (q.R_mono (Nat.le_succ n)) (q.R_level n)) _))

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lot
