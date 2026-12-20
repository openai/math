module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Curve

variable (E : Curve)

namespace Lattes

variable {R S : Type*} [CommRing R] [CommRing S]

@[expose] section

/-- Duplication quartic. -/
def num (x u : R) : R := (x ^ 2 - E.a * u ^ 2) ^ 2 - 8 * E.b * x * u ^ 3

/-- Duplication quartic. -/
def den (x u : R) : R := 4 * u * (x ^ 3 + E.a * x * u ^ 2 + E.b * u ^ 3)

/-- The quadratic form obtained by cancelling top terms in `x den(x,1)-4 num(x,1)`. -/
def quad (x u : R) : R :=
  4 * (3 * E.a * x ^ 2 + 9 * E.b * x * u - (E.a : R) ^ 2 * u ^ 2)

/-- Base-four leading form (i = block index < 4). -/
def pre (d i : ℕ) (x u : R) : R :=
  if i ≤ d % 4 then x ^ i * u ^ (d % 4 - i)
  else x ^ (i-1) * u ^ (d % 4 + 3 - i) * quad E x u

def step (d i : ℕ) := (d - i) / 4

end

lemma step_lt {d i : ℕ} (h : d ≠ 0) : step d i < d := by unfold step; omega

lemma block_le_step {j d : ℕ} (h : j ≤ d) : j / 4 ≤ step d (j % 4) := by unfold step; omega

/-- Degree-d Kummer list, for `j ≤ d`. -/
def row (d j : ℕ) (x u : R) : R :=
  if _ : d = 0 then 1
  else pre E d (j%4) x u * row (step d (j%4)) (j/4) (num E x u) (den E x u)
termination_by d
decreasing_by exact step_lt ‹_›

@[simp] lemma row_zero (j : ℕ) (x u : R) : row E 0 j x u = 1 := by rw [row, dite_eq_left rfl]

lemma row_rec {d : ℕ} (hd : d ≠ 0) (j : ℕ) (x u : R) :
    row E d j x u =
      pre E d (j%4) x u * row E (step d (j%4)) (j/4) (num E x u) (den E x u) := by
  rw [row, dite_eq_right hd]

lemma map_row {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (d j : ℕ) (x u : R) :
    f (row E d j x u) = row E d j (f x) (f u) := by
  induction d using Nat.strong_induction_on generalizing j x u with
  | h d ih =>
    by_cases hd : d = 0
    · simp [hd]
    rw [row_rec E hd, row_rec E hd j (f x), map_mul, ih _ (step_lt hd)]
    simp only [num, den, pre, quad, apply_ite f, map_pow, map_mul, map_add, map_sub, map_intCast,
      map_ofNat]

/-- The degree of the prefactor `pre`. -/
@[expose] def weight (d i : ℕ) := if i ≤ d%4 then d%4 else d%4 + 4

lemma weight_add {d i : ℕ} (hi : i < 4) (hid : i ≤ d) :
    weight d i + 4 * step d i = d := by unfold weight step; split <;> omega

lemma num_scale (x u a : R) : num E (a * x) (a * u) = a ^ 4 * num E x u := by
  unfold num; ring

lemma den_scale (x u a : R) : den E (a * x) (a * u) = a ^ 4 * den E x u := by
  unfold den; ring

lemma quad_scale (x u a : R) : quad E (a * x) (a * u) = a ^ 2 * quad E x u := by
  unfold quad; ring

lemma pre_scale (d : ℕ) {i : ℕ} (hi : i < 4) (x u a : R) :
    pre E d i (a * x) (a * u) = a ^ weight d i * pre E d i x u := by
  unfold pre weight
  split
  · rw [show a ^ (d%4) = a ^ (i + (d%4 - i)) by congr 1; omega]
    ring
  · rw [quad_scale, show d%4 + 4 = i - 1 + (d%4 + 3 - i) + 2 by omega]
    ring

lemma row_scale {d j : ℕ} (hj : j ≤ d) (x u a : R) :
    row E d j (a * x) (a * u) = a ^ d * row E d j x u := by
  induction d using Nat.strong_induction_on generalizing j x u a with
  | h d ih =>
    by_cases hd : d = 0
    · simp [hd]
    have hi := Nat.mod_lt j (by decide : 0 < 4)
    rw [row_rec E hd, row_rec E hd j x, pre_scale E _ hi, num_scale, den_scale,
      ih _ (step_lt hd) (block_le_step hj), mul_mul_mul_comm, ← pow_mul, ← pow_add,
      weight_add hi ((Nat.mod_le ..).trans hj)]

/-- Form with z-factor for odd degree, to give even functions on the affine chart. -/
@[expose] def half (n j : ℕ) (x z : R) : R :=
  z ^ (n%2) * row E (n/2) j x (z^2)

lemma half_scale {n j : ℕ} (hj : j ≤ n/2) (x z a : R) :
    half E n j (a^2 * x) (a * z) = a ^ n * half E n j x z := by
  rw [half, half, mul_pow a z 2, row_scale E hj, mul_pow, mul_mul_mul_comm, ← pow_mul, ← pow_add,
    Nat.mod_add_div]

/-- Full list: even part followed by y times even part. -/
@[expose] def form (n j : ℕ) (x y z : R) : R :=
  if j ≤ n/2 then half E n j x z
  else y * half E (n-3) (j - (n/2+1)) x z

lemma form_scale {n j : ℕ} (hj : j < n) (x y z a : R) :
    form E n j (a^2 * x) (a^3 * y) (a * z) = a ^ n * form E n j x y z := by
  unfold form
  split
  · exact half_scale E ‹_› ..
  rw [half_scale E (by omega), mul_mul_mul_comm, ← pow_add, show 3 + (n-3) = n by omega]

lemma map_form {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (n j : ℕ) (x y z : R) :
    f (form E n j x y z) = form E n j (f x) (f y) (f z) := by
  simp only [form, half, apply_ite f, map_mul, map_pow, map_row]

end Lattes

open AG AG.Space

variable (A : Type) [CommRing A] {B : Type} [CommRing B] (n : ℕ)

/-- Our recursive basis of sections of `n` times the theta line (for positive `n`). -/
def band (j : Fin n) : (E.X A).Fn :=
  Lattes.form E n j (E.sx A) (E.sy A) (E.sz A)

lemma band_apply (j : Fin n) {R : LR A} (P : E.X A R) :
    E.band A n j P = Lattes.form E n j P.x P.y P.z :=
  Lattes.map_form E (Fn.eval P) _ _ _ _ _

lemma extend_band (φ : A →+* B) (j : Fin n) :
    (E.X A).extend φ (E.band A n j) = E.band B n j :=
  Lattes.map_form E ((E.X A).extend φ) _ _ _ _ _

lemma band_mem (j : Fin n) : E.band A n j ∈ (n • E.theta A).sects := by
  intro S t
  rw [band, Lattes.map_form, Lattes.map_form, E.sx_mem A t, E.sy_mem A t, E.sz_mem A t]
  rw [Line.nsmul_act, Line.nsmul_act, Line.nsmul_act,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact Lattes.form_scale E j.isLt ..

/-- Sections in recursive coordinates. -/
@[expose] def bandSec : (Fin n → A) →ₗ[A] (E.X A).Fn where
  toFun c := ∑ j, c j • E.band A n j
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum]

lemma bandSec_eq_sum (c : Fin n → A) : E.bandSec A n c = ∑ j, c j • E.band A n j := rfl

@[simp]
lemma bandSec_single (j : Fin n) (a : A) :
    E.bandSec A n (Pi.single j a) = a • E.band A n j := by
  simp [bandSec_eq_sum, Pi.single_apply]

lemma bandSec_mem (c : Fin n → A) : E.bandSec A n c ∈ (n • E.theta A).sects := by
  rw [bandSec_eq_sum]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_of_tower_mem _ _ (E.band_mem A n j))

lemma extend_bandSec (φ : A →+* B) (c : Fin n → A) :
    (E.X A).extend φ (E.bandSec A n c) = E.bandSec B n (φ ∘ c) := by
  simp only [bandSec_eq_sum, map_sum, extend_smul, extend_band, Function.comp_apply]

end Curve

class BandBasis : Prop where
  injective (E : Curve) (A : Type) [CommRing A] [E.Smooth A] (n : ℕ) :
    Function.Injective (E.bandSec A n)
  surj (E : Curve) (A : Type) [CommRing A] [E.Smooth A] {n : ℕ} (hn : 0 < n)
      {s : (E.X A).Fn} (hs : s ∈ (n • E.theta A).sects) :
    ∃ c, E.bandSec A n c = s

namespace Curve

variable (E : Curve) (A : Type) [CommRing A]

/-- Synthesis restricted to actual bundle of sections. -/
@[expose] def bandBundle (n : ℕ) : (Fin n → A) →ₗ[A] (n • E.theta A).sects :=
  LinearMap.codRestrict ((n • E.theta A).sects.restrictScalars A)
    (E.bandSec A n) (E.bandSec_mem A n)

@[simp] lemma coe_bandBundle (n : ℕ) (c : Fin n → A) :
    (E.bandBundle A n c : (E.X A).Fn) = E.bandSec A n c := rfl

variable [BandBasis] [E.Smooth A] {n : ℕ}

def bandEquiv (hn : 0 < n) : (Fin n → A) ≃ₗ[A] (n • E.theta A).sects :=
  LinearEquiv.ofBijective (E.bandBundle A n) (by
    constructor
    · intro c c' h
      exact BandBasis.injective E A n (congrArg Subtype.val h)
    · intro s
      obtain ⟨c,h⟩ := BandBasis.surj E A hn s.property
      exact ⟨c, Subtype.ext h⟩)

lemma bandEquiv_apply (hn : 0 < n) (c : Fin n → A) :
    E.bandEquiv A hn c = E.bandBundle A n c := by rfl

end Curve
end OAI.NumberTheory.BSD.RADCOM
