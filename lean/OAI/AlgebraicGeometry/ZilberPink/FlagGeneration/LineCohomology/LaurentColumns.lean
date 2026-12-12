module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LaurentBounds
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Columns at both ends
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix

abbrev Col (n R : Type) [CommRing R] := n → LP R
variable {n m : Type}

/-- Map column entries by a ring homomorphism. -/
def carry (φ : R →+* S) : (n → R) →+* (n → S) :=
  RingHom.pi fun i => φ.comp (Pi.evalRingHom _ i)

section
variable (φ : R →+* S)

@[simp] lemma carry_apply (x : n → R) (i) : carry φ x i = φ (x i) := rfl

lemma carry_smul (r : R) (x : n → R) :
    carry φ (r • x) = φ r • carry φ x :=
  funext fun _ => map_mul φ ..

lemma carry_mulVec [Fintype n] (A : Matrix m n R) (x : n → R) :
    carry φ (A *ᵥ x) = A.map φ *ᵥ carry φ x :=
  funext (φ.map_mulVec A x)

end

/-- Monomial column z^k at i. -/
def peg [DecidableEq n] (k : ℤ) (i : n) : Col n R :=
  Pi.single i (T k)

lemma peg_apply [DecidableEq n] (k : ℤ) (i j : n) :
    peg (R := R) k i j = if j = i then T k else 0 := Pi.single_apply ..

@[simp] lemma carry_peg [DecidableEq n] (φ : R →+* S) (k : ℤ) (i : n) :
    carry (lmap φ) (peg k i) = peg k i := by
  funext j; simp [peg_apply, apply_ite (lmap φ)]

/-- Trim a column. -/
def cut (s : Set ℤ) : Col n R →ₗ[R] Col n R :=
  LinearMap.pi fun i => (trim s).comp (LinearMap.proj i)

@[simp] lemma cut_apply (s : Set ℤ) (x : Col n R) (i) :
    cut s x i = trim s (x i) := rfl

lemma cut_compl (s : Set ℤ) (x : Col n R) :
    cut sᶜ x = x - cut s x :=
  funext fun _ => trim_compl ..

@[simp] lemma carry_cut (φ : R →+* S) (s : Set ℤ) (x : Col n R) :
    carry (lmap φ) (cut s x) = cut s (carry (lmap φ) x) := by
  funext; simp

def dzCol : Col n R →ₗ[R] Col n R :=
  LinearMap.pi fun i => dz.comp (LinearMap.proj i)

@[simp] lemma dzCol_apply (x : Col n R) (i) :
    dzCol x i = dz (x i) := rfl

@[simp] lemma carry_dzCol (φ : R →+* S) (x : Col n R) :
    carry (lmap φ) (dzCol x) = dzCol (carry (lmap φ) x) := by
  funext; simp

/-- Support endpoint for each component. -/
def Caps (d : Dir) (x : Col n R) (a : n → ℤ) : Prop :=
  ∀ i, Bound d (x i) (a i)

abbrev UpTo (x : Col n R) (a : ℤ) := Caps .hi x (fun _ => a)
abbrev From (x : Col n R) (a : ℤ) := Caps .lo x (fun _ => a)

abbrev Plus (x : Col n R) := From x 0

/-- The infinity weight, with twists δ (split degrees). -/
abbrev Wt (δ : n → ℤ) (x : Col n R) (k : ℤ) :=
  Caps .hi x (fun i => k + δ i)

namespace Caps

variable {d : Dir} {x y : Col n R} {a b : n → ℤ}

lemma mono (hx : Caps d x a) (h : ∀ i, d.le (a i) (b i)) :
    Caps d x b :=
  fun i => (hx i).mono (h i)

lemma zero : Caps d (0 : Col n R) a := fun _ => Bound.zero

lemma add (hx : Caps d x a) (hy : Caps d y a) : Caps d (x+y) a :=
  fun i => (hx i).add (hy i)

lemma neg (hx : Caps d x a) : Caps d (-x) a :=
  fun i => (hx i).neg

lemma sub (hx : Caps d x a) (hy : Caps d y a) : Caps d (x-y) a :=
  fun i => (hx i).sub (hy i)

lemma smul (hx : Caps d x a) (r : R) : Caps d (r • x) a :=
  fun i => (hx i).smul r

lemma scale (hx : Caps d x a) {p : LP R} {k : ℤ} (hp : Bound d p k) :
    Caps d (p • x) (fun i => k + a i) :=
  fun i => hp.mul (hx i)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Col n R} (h : ∀ i ∈ s, Caps d (f i) a) :
    Caps d (∑ i ∈ s, f i) a := by
  intro j; rw [Finset.sum_apply]; exact Bound.sum fun i hi => h i hi j

lemma peg [DecidableEq n] {i : n} {k : ℤ} (h : d.le k (a i)) :
    Caps d (peg k i : Col n R) a := by
  intro j; rw [peg_apply]; split
  · subst j; exact (Bound.T _).mono h
  · exact Bound.zero

lemma carry (hx : Caps d x a) (φ : R →+* S) :
    Caps d (carry (lmap φ) x) a :=
  fun i => (hx i).lmap φ

lemma cut (hx : Caps d x a) (s : Set ℤ) : Caps d (cut s x) a :=
  fun i => (hx i).trim s

lemma cut_le {s : Set ℤ} (h : ∀ i k, k ∈ s → d.le k (a i)) :
    Caps d (LineCohomology.cut s x) a :=
  fun i => Bound.cut (h i)

lemma dz (hx : Caps d x a) : Caps d (dzCol x) (fun i => a i - 1) :=
  fun i => (hx i).dz

lemma dz_plus (hx : Plus x) : Plus (dzCol x) :=
  fun i => (hx i).dz_lo

lemma mulVec [Fintype n] (hx : Caps d x a) {A : Matrix m n (LP R)} {b : m → ℤ}
    (h : ∀ i j, Bound d (A i j) (b i - a j)) :
    Caps d (A *ᵥ x) b :=
  fun i => Bound.sum fun j _ => sub_add_cancel (b i) (a j) ▸ (h i j).mul (hx j)

lemma mulVec_plus [Fintype n] (hx : Plus x) {A : Matrix m n (LP R)}
    (h : ∀ i j, Lo (A i j) 0) :
    Plus (A *ᵥ x) := hx.mulVec h

lemma eq_zero (lo : Caps .lo x a) (up : Caps .hi x b) (h : ∀ i, b i < a i) :
    x = 0 := funext fun i => (lo i).eq_zero (up i) (h i)

variable {δ : n → ℤ} {k l : ℤ}

lemma wt_mono (hx : Wt δ x k) (h : k ≤ l) : Wt δ x l :=
  hx.mono (by intro; omega)

lemma wt_scale (hx : Wt δ x k) {p : LP R} (hp : Up p l) : Wt δ (p • x) (k+l) :=
  (hx.scale hp).mono (by intro; omega)

lemma wt_down (hx : Wt δ x k) (h : ∀ i, cf (k+δ i) (x i) = 0) : Wt δ x (k-1) :=
  fun i => ((hx i).down (h i)).mono (by dsimp only; omega)

end Caps

section
variable [Fintype n]

def amp (δ : n → ℤ) : ℕ := Finset.univ.sup fun i => (δ i).natAbs

lemma amp_bound (δ : n → ℤ) (i : n) :
    -(amp δ : ℤ) ≤ δ i ∧ δ i ≤ amp δ := by
  have : (δ i).natAbs ≤ amp δ :=
    Finset.le_sup (f := fun j => (δ j).natAbs) (Finset.mem_univ i)
  omega

def radius (x : Col n R) : ℕ := Finset.univ.sup fun i => width (x i)

lemma radius_cap (x : Col n R) :
    From x (-(radius x : ℤ)) ∧ UpTo x (radius x) := by
  have h (i) : width (x i) ≤ radius x :=
    Finset.le_sup (f := fun j => width (x j)) (Finset.mem_univ i)
  exact ⟨fun i => (width_le.mp (h i)).1, fun i => (width_le.mp (h i)).2⟩

def ceiling (δ : n → ℤ) (x : Col n R) : ℕ := radius x + amp δ

lemma wt_ceiling (δ : n → ℤ) (x : Col n R) :
    Wt δ x (ceiling δ x) :=
  (radius_cap x).2.mono fun i => by unfold ceiling; have := amp_bound δ i; omega

lemma wt_reflect {δ : n → ℤ} {x : Col n R} {k : ℤ}
    (h : ∀ l, k < l → Wt δ x l → Wt δ x (l-1)) :
    Wt δ x k := by
  have step (j : ℕ) (l : ℤ) (hl : k ≤ l) (hj : ceiling δ x ≤ l + j) : Wt δ x l := by
    induction j generalizing l with
    | zero => exact (wt_ceiling δ x).wt_mono (by omega)
    | succ j ih =>
      simpa using h (l+1) (by omega) (ih (l+1) (by omega) (by omega))
  exact step ((ceiling δ x : ℤ)-k).toNat k le_rfl (by omega)

end

lemma eq_zero_of_wt {δ : n → ℤ} {x : Col n R} (h : ∀ k, Wt δ x k) : x = 0 :=
  funext fun i => cf_ext fun j => (h (j-δ i-1) i j (by dsimp only; omega)).trans (map_zero _).symm
