module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Laurent
import OAI.NumberTheory.Langlands.AG.Hartogs
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.AG.QC.Line.Polynomial

/-!
# Functions on a punctured affine space

A weight-`n` function for scaling is given by a homogeneous polynomial
(for negative weight, assume at least two variables and get zero).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]

/-- Natural rule defined on tuples with a unit coordinate, homogeneous
for scaling. -/
structure ConeFunction (R : CommAlgCat.{0} k) (ι : Type) (n : ℤ) where
  eval {A : CommAlgCat.{0} k} (φ : R ⟶ A) (v : ι → A) (hv : ∃ i, IsUnit (v i)) : A
  nat {A B : CommAlgCat.{0} k} (φ : R ⟶ A) (ψ : A ⟶ B)
      (v : ι → A) (hv : ∃ i, IsUnit (v i)) (h) :
    ψ (eval φ v hv) = eval (φ ≫ ψ) (fun i => ψ (v i)) h
  scale {A : CommAlgCat.{0} k} (φ : R ⟶ A) (v : ι → A)
      (hv : ∃ i, IsUnit (v i)) (a : Aˣ) (h) :
    eval φ (fun i => ↑a * v i) h = ↑(a ^ n) * eval φ v hv

namespace ConeFunction

open MvPolynomial

variable {R A : CommAlgCat.{0} k} {ι : Type} {n : ℤ}
  (f : ConeFunction R ι n)

def Represents (p : MvPolynomial ι R) : Prop :=
  ∀ ⦃B⦄ (φ : R ⟶ B) v hv, aevalTower φ.hom v p = f.eval φ v hv

open AffSpace in
lemma poly_ext [Nonempty ι] {p q : MvPolynomial ι R}
    (h : ∀ ⦃B⦄ (φ : R ⟶ B) (v : ι → B), (∃ i, IsUnit (v i)) →
      aevalTower φ.hom v p = aevalTower φ.hom v q) :
    p = q := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let x : Poly R ι := X i
  let ψ := toAway x
  let φ := polyMap R ι ≫ ψ
  let v (i : ι) := ψ (X i)
  have e : aevalTower φ.hom v = ψ.hom := by
    apply algHom_ext'
    · exact aevalTower_comp_toAlgHom _ _
    · exact aevalTower_X _ _
  have t := h φ v ⟨i, isUnit_toAway x⟩
  rw [e] at t
  exact Hartogs.injective_toAway x isRegular_X t

lemma eval_congr {φ ψ : R ⟶ A} {v w : ι → A} {hv hw} (h : φ = ψ) (e : v = w) :
    f.eval φ v hv = f.eval ψ w hw := by subst h e; rfl

open AffSpace in
lemma exists_represents [Nontrivial ι] : ∃ p, f.Represents p := by
  obtain ⟨i, j, h⟩ := exists_pair_ne ι
  let s : ι → Poly R ι := X
  obtain ⟨p, hp⟩ := Hartogs.extends_of_pair s
    (fun φ hv => f.eval (polyMap R ι ≫ φ) (fun a => φ (X a)) hv)
    (fun φ ψ hv h' => f.nat _ ψ _ hv h')
    (fun _ => isRegular_X)
    i j (Hartogs.pair_X h)
  refine ⟨p, ?_⟩
  intro B φ v hv
  let ψ : Poly R ι ⟶ B := CommAlgCat.ofHom (aevalTower φ.hom v)
  have e : (fun a => ψ (s a)) = v := funext (aevalTower_X _ _)
  have h' : Hartogs.Open s ψ := by
    change ∃ a, IsUnit ((fun b => ψ (s b)) a)
    rw [e]
    exact hv
  exact (hp ψ h').trans (f.eval_congr (CommAlgCat.hom_ext
    (aevalTower_comp_toAlgHom _ _)) e)

lemma weight_identity (p : MvPolynomial ι R) (hp : f.Represents p)
    (φ : R ⟶ A) (v : ι → A) (hv)
    {B} (ψ : A ⟶ B) (a : Bˣ) :
    (∑ i ∈ Finset.range (p.totalDegree + 1),
      (a : B) ^ i * ψ (aevalTower φ.hom v (homogeneousComponent i p))) =
    ↑(a ^ n) * ψ (f.eval φ v hv) := by
  let w i := ψ (v i)
  have hw : ∃ i, IsUnit (w i) :=
    let ⟨i, hi⟩ := hv
    ⟨i, hi.map ψ.hom⟩
  have haw : ∃ i, IsUnit ((a : B) * w i) :=
    let ⟨i, hi⟩ := hw
    ⟨i, a.isUnit.mul hi⟩
  calc
    _ = ∑ i ∈ Finset.range (p.totalDegree + 1),
        aevalTower (φ ≫ ψ).hom (fun j => ↑a * w j) (homogeneousComponent i p) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← QC.Line.eval_tower_map]
      exact (QC.Line.eval_scale _ (homogeneousComponent_isHomogeneous i p)
        (φ ≫ ψ).hom.toRingHom w a).symm
    _ = _ := by
      rw [← map_sum, sum_homogeneousComponent, hp _ _ haw,
        f.scale _ _ hw, f.nat φ ψ v hv hw]

open LaurentPolynomial

private lemma coeff_identity (s : Finset ℕ) (g : ℕ → A) (b : A)
    (h : ∀ {B} (ψ : A ⟶ B) (a : Bˣ),
      (∑ i ∈ s, (a : B) ^ i * ψ (g i)) = ↑(a ^ n) * ψ b) :
    (∑ i ∈ s, if (i : ℤ) = n then g i else (0 : A)) = b := by
  let B := CommAlgCat.of k (LaurentPolynomial A)
  let ψ : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (LaurentPolynomial A))
  let a : (LaurentPolynomial A)ˣ := (isUnit_T 1).unit
  have ha : (a : LaurentPolynomial A) = T 1 := rfl
  have hz (m : ℤ) : ((a ^ m : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) = T m := by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [zpow_add_one, Units.val_mul, ih, ha, T_add]
    | pred m ih =>
      apply a.isUnit.mul_right_cancel
      rw [← Units.val_mul, ← zpow_add_one, ha, ← T_add, sub_add_cancel, ih]
  have t := h ψ a
  change (∑ i ∈ s, (a : LaurentPolynomial A) ^ i * LaurentPolynomial.C (g i)) =
    ↑(a ^ n) * LaurentPolynomial.C b at t
  simp_rw [hz, ha, T_pow, mul_one, T_mul _ (LaurentPolynomial.C _),
    ← single_eq_C_mul_T] at t
  have e := congrArg (fun p : LaurentPolynomial A => p.coeff n) t
  simpa only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_true] using e

lemma homogeneous_represents {d : ℕ} (g : ConeFunction R ι d)
    (p : MvPolynomial ι R) (hp : g.Represents p) :
    g.Represents (homogeneousComponent d p) := by
  intro B φ v hv
  have e := coeff_identity (n := d) _ (fun i =>
    aevalTower φ.hom v (homogeneousComponent i p)) _ (g.weight_identity p hp φ v hv)
  simp only [Int.ofNat_inj, Finset.sum_ite_eq', Finset.mem_range] at e
  rw [← e]
  split
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

lemma eval_eq_zero_of_neg [Nontrivial ι] (hn : n < 0)
    (φ : R ⟶ A) (v : ι → A) (hv) :
    f.eval φ v hv = 0 := by
  obtain ⟨p, hp⟩ := f.exists_represents
  have e := coeff_identity (n := n) _ (fun i =>
    aevalTower φ.hom v (homogeneousComponent i p)) _ (f.weight_identity p hp φ v hv)
  rw [← e]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

lemma exists_poly [Nonempty ι] {d : ℕ} (g : ConeFunction R ι d) :
    ∃ p : homogeneousSubmodule ι R d, g.Represents p := by
  suffices ∃ p, g.Represents p from
    let ⟨p, hp⟩ := this
    ⟨⟨_, homogeneousComponent_mem d p⟩, homogeneous_represents g p hp⟩
  cases subsingleton_or_nontrivial ι with
  | inr => exact g.exists_represents
  | inl =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hor (B : CommAlgCat.{0} k) : ∃ _ : ι, IsUnit (1 : B) := ⟨i, isUnit_one⟩
    let c := g.eval (𝟙 R) (fun _ => 1) (hor R)
    refine ⟨X i ^ d * MvPolynomial.C c, ?_⟩
    intro B φ v hv
    have hc : φ c = g.eval φ (fun _ => 1) (hor B) := by
      have h : ∃ _ : ι, IsUnit (φ 1) := by simp
      exact (g.nat _ φ _ (hor R) h).trans (g.eval_congr (Category.id_comp _) (by simp))
    have hu : IsUnit (v i) := by
      obtain ⟨j, hj⟩ := hv
      rwa [Subsingleton.elim i j]
    let a := hu.unit
    have ha : (fun _ : ι => (a : B) * 1) = v := by
      funext j
      rw [Subsingleton.elim j i, mul_one]
      rfl
    have hw : ∃ j : ι, IsUnit ((fun _ : ι => (a : B) * 1) j) := by rwa [ha]
    rw [map_mul, map_pow, aevalTower_X, aevalTower_C,
      ← g.eval_congr (hv := hw) rfl ha, g.scale φ _ (hor B) a,
      zpow_natCast, Units.val_pow_eq_pow_val, ← hc]
    rfl

end ConeFunction

end OAI.NumberTheory.Langlands.AG
