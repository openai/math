module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Arithmetic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# FP matrix operations and exact Gaussian values

For exact arithmetic in ℤ, ℚ and Gaussian rationals.
Unbundled functions on natural indices; outside the matrix
range we return zero.

`FC`, `FR`: exact FP computations of complex (real) values
via Gaussian rationals (rationals).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.FP

def matN {K : Type} (n : ℕ) (a : ℕ → ℕ → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => a i j

@[simp] theorem matN_apply {K : Type} (n : ℕ) (a : ℕ → ℕ → K) (i j : Fin n) :
    matN n a i j = a i j := rfl

def entryN {K : Type} [Zero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i j : ℕ) : K :=
  if hi : i < n then if hj : j < n then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

@[simp] theorem entryN_fin {K : Type} [Zero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) : entryN A i j = A i j := by
  simp [entryN]

variable {α K L : Type} [CommRing K] [CommRing L]

def charN (n : ℕ) (a : ℕ → ℕ → K) (k : ℕ) : K :=
  (matN n a).charpoly.coeff k

def detN (n : ℕ) (a : ℕ → ℕ → K) : K := (matN n a).det

def adjN (n : ℕ) (a : ℕ → ℕ → K) (i j : ℕ) : K := entryN (matN n a).adjugate i j

def invN (n : ℕ) (a : ℕ → ℕ → K) (i j : ℕ) : K := entryN ((matN n a)⁻¹) i j

theorem map_charN (h : K →+* L) (n : ℕ) (a : ℕ → ℕ → K) (k : ℕ) :
    h (charN n a k) = charN n (fun i j => h (a i j)) k := by
  rw [charN, ← Polynomial.coeff_map, ← Matrix.charpoly_map]; rfl

theorem detN_eq (n : ℕ) (a : ℕ → ℕ → K) :
    detN n a = (-1) ^ n * charN n a 0 := by
  rw [detN, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]; rfl

theorem adjN_eq (n : ℕ) (a : ℕ → ℕ → K) (i j : ℕ) :
    adjN n a i j =
      if i < n ∧ j < n then
        detN n (fun k l => if k = j then if l = i then 1 else 0 else a k l)
      else 0 := by
  by_cases hi : i < n
  · by_cases hj : j < n
    · simp only [adjN, entryN, _root_.dite_eq_left hi, _root_.dite_eq_left hj, _root_.ite_eq_left (And.intro hi hj),
        Matrix.adjugate_apply, detN]
      congr 1
      ext k l
      simp [Matrix.updateRow_apply, Fin.ext_iff, Pi.single_apply]
    · simp [hj, adjN, entryN]
  · simp [hi, adjN, entryN]

theorem invN_eq (n : ℕ) (a : ℕ → ℕ → K) (i j : ℕ) :
    invN n a i j = Ring.inverse (detN n a) * adjN n a i j := by
  rw [invN, Matrix.inv_def]
  unfold adjN entryN
  split_ifs <;> simp [detN]

@[simp] theorem matN_adjN (n : ℕ) (a : ℕ → ℕ → K) :
    matN n (adjN n a) = (matN n a).adjugate := by ext; simp [adjN]

@[simp] theorem matN_invN (n : ℕ) (a : ℕ → ℕ → K) :
    matN n (invN n a) = (matN n a)⁻¹ := by ext; simp [invN]

class CharCoeffs (K : Type) [Code K] [CommRing K] : Prop where
  f {α : Type} [Code α] {n : α → ℕ} {a : α → ℕ → ℕ → K} {k : α → ℕ} :
    F n → F (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2) → F k →
      F (fun x => charN (n x) (a x) (k x))

instance : CharCoeffs Gauss where
  f hn ha hk := (ha.characteristic).comp (F.ident.pair (hn.pair hk))

attribute [fun_prop] CharCoeffs.f

variable [Code α] [Code K] [Code L]

theorem CharCoeffs.of_hom [CharCoeffs L] (ι : K →+* L) (r : L → K)
    (hi : F ι) (hr : F r) (h : ∀ x, r (ι x) = x) :
    CharCoeffs K where
  f {α} _ {n a k} hn ha hk := by
    have hι : F (fun x => charN (n x) (fun i j => ι (a x i j)) (k x)) :=
      CharCoeffs.f hn (hi.comp ha) hk
    exact (hr.comp hι).congr (by intro; rw [← map_charN, h])

instance : CharCoeffs ℚ :=
  .of_hom (algebraMap ℚ Gauss) QuadraticAlgebra.re F.ident.ratCast_gauss
    F.ident.re (fun _ => rfl)

instance : CharCoeffs ℤ :=
  .of_hom (Int.castRingHom ℚ) Int.floor F.castZ F.floorQ Int.floor_intCast

class Inverses (K : Type) [Code K] [CommRing K] : Prop where
  f : F (fun x : K => Ring.inverse x)

instance : Inverses ℚ where f := by simp_rw [Ring.inverse_eq_inv]; fun_prop
instance : Inverses Gauss where f := by simp_rw [Ring.inverse_eq_inv]; fun_prop

instance : Inverses ℤ where
  f := by
    apply F.congr (f := fun x => if x = 1 ∨ x = -1 then x else 0)
    · fun_prop
    · intro x; split
      · next h =>
          rcases h with rfl | rfl
          · exact (Ring.inverse_unit (1 : ℤˣ)).symm
          · exact (Ring.inverse_unit (-1 : ℤˣ)).symm
      · next h => exact (Ring.inverse_non_unit x (mt Int.isUnit_iff.mp h)).symm

@[fun_prop] theorem F.inverse [Inverses K] {f : α → K} (hf : F f) :
    F (fun x => Ring.inverse (f x)) := Inverses.f.comp hf

variable [Products K] [CharCoeffs K] {n : α → ℕ} {a : α → ℕ → ℕ → K} {i j : α → ℕ}

@[fun_prop] theorem F.det (hn : F n) (ha : F (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2)) :
    F (fun x => detN (n x) (a x)) := by
  simp_rw [detN_eq]
  fun_prop

@[fun_prop] theorem F.adj (hn : F n) (ha : F (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hi : F i) (hj : F j) : F (fun x => adjN (n x) (a x) (i x) (j x)) := by
  simp_rw [adjN_eq]
  fun_prop

@[fun_prop] theorem F.invN' [Inverses K] (hn : F n)
    (ha : F (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hi : F i) (hj : F j) : F (fun x => invN (n x) (a x) (i x) (j x)) := by
  simp_rw [invN_eq]
  fun_prop

end BSDSpec.FP

namespace BSDSpec.FP

variable {K L α β : Type} [Code K] [Code α] [Code β] [Field K] [Field L]

/-- FP with values represented in another field. -/
@[fun_prop]
def FE (ι : K →+* L) (f : α → L) : Prop :=
  ∃ g : α → K, F g ∧ ∀ x, ι (g x) = f x

scoped notation "FC" => FE embed

scoped notation "FR" => FE (Rat.castHom ℝ)

namespace FE

variable {ι : K →+* L} {f g : α → L}

@[fun_prop] theorem comp {g : β → α} (hf : FE ι f) (hg : F g) :
    FE ι (fun x => f (g x)) := by
  rcases hf with ⟨_, hf, h⟩
  exact ⟨_, hf.comp hg, fun x => h (g x)⟩

@[fun_prop] theorem zero : FE ι (fun _ : α => 0) := ⟨_, .const 0, by simp⟩

@[fun_prop] theorem one : FE ι (fun _ : α => 1) := ⟨_, .const 1, by simp⟩

@[fun_prop] theorem ofNat (n : ℕ) [n.AtLeastTwo] :
    FE ι (fun _ : α => ofNat(n)) := ⟨_, .const ofNat(n), fun _ => map_ofNat _ _⟩

theorem congr (hf : FE ι f) (h : ∀ x, f x = g x) : FE ι g := funext h ▸ hf

@[fun_prop] theorem ite {p : α → Prop} [d : DecidablePred p] (hp : F p) (hf : FE ι f) (hg : FE ι g) :
    FE ι (fun x => @_root_.ite _ (p x) (d x) (f x) (g x)) := by
  rcases hf with ⟨f, hf, ef⟩
  rcases hg with ⟨g, hg, eg⟩
  exact ⟨_, hp.ite hf hg, by simp [apply_ite ι, ef, eg]⟩

@[fun_prop] theorem add [Sums K] (hf : FE ι f) (hg : FE ι g) :
    FE ι (fun x => f x + g x) := by
  rcases hf with ⟨_, hf, ef⟩
  rcases hg with ⟨_, hg, eg⟩
  exact ⟨_, hf.add hg, by simp [ef, eg]⟩

@[fun_prop] theorem neg [Products K] (hf : FE ι f) : FE ι (fun x => -f x) := by
  rcases hf with ⟨_, hf, ef⟩
  exact ⟨_, hf.neg, by simp [ef]⟩

@[fun_prop] theorem sub [Sums K] [Products K] (hf : FE ι f) (hg : FE ι g) :
    FE ι (fun x => f x - g x) := by simp_rw [sub_eq_add_neg]; fun_prop

@[fun_prop] theorem mul [Products K] (hf : FE ι f) (hg : FE ι g) :
    FE ι (fun x => f x * g x) := by
  rcases hf with ⟨_, hf, ef⟩
  rcases hg with ⟨_, hg, eg⟩
  exact ⟨_, hf.mul hg, by simp [ef, eg]⟩

@[fun_prop] theorem inv [Inverses K] (hf : FE ι f) : FE ι (fun x => (f x)⁻¹) := by
  rcases hf with ⟨_, hf, ef⟩
  exact ⟨_, hf.inverse, by simp [ef, Ring.inverse_eq_inv]⟩

@[fun_prop] theorem div [Products K] [Inverses K] (hf : FE ι f) (hg : FE ι g) :
    FE ι (fun x => f x / g x) := by simp_rw [div_eq_mul_inv]; fun_prop

@[fun_prop] theorem pow [Products K] {n : α → ℕ} (hf : FE ι f) (hn : F n) :
    FE ι (fun x => f x ^ (n x)) := by
  rcases hf with ⟨_, hf, ef⟩
  exact ⟨_, hf.pow hn, by simp [ef]⟩

@[fun_prop] theorem sum_range [Sums K] {n : α → ℕ} {f : α → ℕ → L}
    (hn : F n) (hf : FE ι (fun x : α × ℕ => f x.1 x.2)) :
    FE ι (fun x => ∑ j ∈ Finset.range (n x), f x j) := by
  rcases hf with ⟨f, hf, ef⟩
  exact ⟨_, hn.sum_range (f := fun x i => f (x,i)) hf, by simp [ef]⟩

@[fun_prop] theorem prod_range [Products K] {n : α → ℕ} {f : α → ℕ → L}
    (hn : F n) (hf : FE ι (fun x : α × ℕ => f x.1 x.2)) :
    FE ι (fun x => ∏ j ∈ Finset.range (n x), f x j) := by
  rcases hf with ⟨f, hf, ef⟩
  exact ⟨_, hn.prod_range (f := fun x i => f (x,i)) hf, by simp [ef]⟩

@[fun_prop] theorem natCast [Sums K] {n : α → ℕ} (hn : F n) :
    FE ι (fun x => (n x : L)) := ⟨_, hn.natCast, by simp⟩

variable {n : α → ℕ} {a : α → ℕ → ℕ → L} {i j : α → ℕ}

@[fun_prop] theorem charN' [CharCoeffs K] (hn : F n)
    (ha : FE ι (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2)) (hi : F i) :
    FE ι (fun x => charN (n x) (a x) (i x)) := by
  rcases ha with ⟨b, hb, eb⟩
  exact ⟨_, CharCoeffs.f (a := fun x i j => b (x,i,j)) hn hb hi, by simp [map_charN, eb]⟩

section Matrix
variable [Products K] [CharCoeffs K]

@[fun_prop] theorem det (hn : F n) (ha : FE ι (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2)) :
    FE ι (fun x => detN (n x) (a x)) := by simp_rw [detN_eq]; fun_prop

@[fun_prop] theorem adj (hn : F n) (ha : FE ι (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hi : F i) (hj : F j) : FE ι (fun x => adjN (n x) (a x) (i x) (j x)) := by
  simp_rw [adjN_eq]
  fun_prop

@[fun_prop] theorem invN' [Inverses K] (hn : F n)
    (ha : FE ι (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hi : F i) (hj : F j) : FE ι (fun x => invN (n x) (a x) (i x) (j x)) := by
  simp_rw [invN_eq, Ring.inverse_eq_inv]
  fun_prop

end Matrix

theorem eq (hf : FE ι f) (hg : FE ι g) : F (fun x => f x = g x) := by
  rcases hf with ⟨_, hf, ef⟩
  rcases hg with ⟨_, hg, eg⟩
  exact (hf.eq hg).congr (by simp [← ef, ← eg, ι.injective.eq_iff])

end FE

@[simp] theorem embed_re (z : Gauss) : (embed z).re = (z.re : ℝ) := by
  change (z.re • 1 + z.im • Complex.I).re = _
  simp [Rat.smul_def]

@[simp] theorem embed_im (z : Gauss) : (embed z).im = (z.im : ℝ) := by
  change (z.re • 1 + z.im • Complex.I).im = _
  simp [Rat.smul_def]

@[fun_prop] theorem F.embedC {f : α → Gauss} (hf : F f) : FC (fun x => embed (f x)) :=
  ⟨_, hf, fun _ => rfl⟩

@[fun_prop] theorem F.ratCastC {f : α → ℚ} (hf : F f) : FC (fun x => (f x : ℂ)) :=
  ⟨_, hf.ratCast_gauss, by simp⟩

@[fun_prop] theorem F.intCastC {f : α → ℤ} (hf : F f) : FC (fun x => (f x : ℂ)) :=
  ⟨_, hf.intCast_gauss, by simp⟩

@[fun_prop] theorem F.ratCastR {f : α → ℚ} (hf : F f) : FR (fun x => (f x : ℝ)) :=
  ⟨_, hf, fun _ => rfl⟩

@[fun_prop] theorem F.intCastR {f : α → ℤ} (hf : F f) : FR (fun x => (f x : ℝ)) :=
  ⟨_, hf.intCast_rat, by simp⟩

namespace FE

@[fun_prop] theorem const_I : FC (fun _ : α => Complex.I) :=
  ⟨_, F.const ⟨0,1⟩, by intro; apply Complex.ext <;> simp⟩

@[fun_prop] theorem ofReal {f : α → ℝ} (hf : FR f) : FC (fun x => (f x : ℂ)) := by
  rcases hf with ⟨_, hf, ef⟩
  exact hf.ratCastC.congr (by simp [← ef])

section Complex
variable {f g : α → ℂ}

@[fun_prop] theorem re (hf : FC f) : FR (fun x => (f x).re) := by
  rcases hf with ⟨_, hf, ef⟩
  exact ⟨_, hf.re, by simp [← ef]⟩

@[fun_prop] theorem im (hf : FC f) : FR (fun x => (f x).im) := by
  rcases hf with ⟨_, hf, ef⟩
  exact ⟨_, hf.im, by simp [← ef]⟩

@[fun_prop] theorem mk {f g : α → ℝ} (hf : FR f) (hg : FR g) : FC (fun x => ⟨f x, g x⟩) :=
  (hf.ofReal.add (hg.ofReal.mul const_I)).congr (by intro; apply Complex.ext <;> simp)

@[fun_prop] theorem eqC (hf : FC f) (hg : FC g) : F (fun x => f x = g x) := eq hf hg

@[fun_prop] theorem neC (hf : FC f) (hg : FC g) : F (fun x => f x ≠ g x) := (hf.eqC hg).not

@[fun_prop] theorem normSq (hf : FC f) : FR (fun x => Complex.normSq (f x)) := by
  simp_rw [Complex.normSq_apply]
  fun_prop

open scoped ComplexConjugate

@[fun_prop] theorem conjC (hf : FC f) : FC (fun x => conj (f x)) :=
  hf.re.mk hf.im.neg

@[fun_prop] theorem starC (hf : FC f) : FC (fun x => star (f x)) := hf.conjC

end Complex

variable {f g : α → ℝ}

@[fun_prop] theorem eqR (hf : FR f) (hg : FR g) : F (fun x => f x = g x) := eq hf hg
@[fun_prop] theorem neR (hf : FR f) (hg : FR g) : F (fun x => f x ≠ g x) := (hf.eqR hg).not

@[fun_prop] theorem le (hf : FR f) (hg : FR g) : F (fun x => f x ≤ g x) := by
  rcases hf with ⟨_, hf, ef⟩
  rcases hg with ⟨_, hg, eg⟩
  exact (hf.le hg).congr (by simp [← ef, ← eg])

@[fun_prop] theorem lt (hf : FR f) (hg : FR g) : F (fun x => f x < g x) :=
  (hg.le hf).not.congr (by simp)

@[fun_prop] theorem ge (hf : FR f) (hg : FR g) : F (fun x => f x ≥ g x) := hg.le hf
@[fun_prop] theorem gt (hf : FR f) (hg : FR g) : F (fun x => f x > g x) := hg.lt hf

@[fun_prop] theorem minR (hf : FR f) (hg : FR g) : FR (fun x => min (f x) (g x)) := by
  simp_rw [min_def]
  fun_prop

@[fun_prop] theorem maxR (hf : FR f) (hg : FR g) : FR (fun x => max (f x) (g x)) := by
  simp_rw [max_def]
  fun_prop

@[fun_prop] theorem absR (hf : FR f) : FR (fun x => |f x|) := hf.maxR hf.neg

@[fun_prop] theorem floor (hf : FR f) : F (fun x => ⌊f x⌋) := by
  rcases hf with ⟨_, hf, ef⟩
  exact hf.floor.congr (by simp [← ef])

@[fun_prop] theorem ceil (hf : FR f) : F (fun x => ⌈f x⌉) := by
  rcases hf with ⟨_, hf, ef⟩
  exact hf.ceil_rat.congr (by simp [← ef])

@[fun_prop] theorem roundR (hf : FR f) : F (fun x => round (f x)) := by
  simp_rw [round_eq]
  fun_prop

end FE

end BSDSpec.FP

end OAI.NumberTheory.BirchSwinnertonDyer
