module

public import OAI.ArithmeticGeometry.Langlands.Pack.Tokens
public import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Rational-function poles

Basic estimates at infinity and denominator tokens.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.FF
open Polynomial

variable {k : Type} [Field k]

abbrev poly : k[X] →+* RatFunc k := algebraMap _ _

theorem poly_ne {P : k[X]} (h : P ≠ 0) : poly P ≠ 0 :=
  (map_ne_zero_iff poly (RatFunc.algebraMap_injective k)).mpr h

/-- Pole order at infinity, truncated below by zero. -/
def pole (x : RatFunc k) := x.intDegree.toNat

@[simp] theorem pole_zero : pole (0 : RatFunc k) = 0 := by simp [pole]

@[simp] theorem pole_one : pole (1 : RatFunc k) = 0 := by simp [pole]

@[simp] theorem pole_const (c : k) : pole (algebraMap k (RatFunc k) c) = 0 := by
  change pole (RatFunc.C c) = 0
  simp [pole]

@[simp] theorem pole_poly (P : k[X]) : pole (poly P) = P.natDegree := by
  simp [pole,poly]

theorem pole_mul (x y : RatFunc k) : pole (x*y) ≤ pole x + pole y := by
  rcases eq_or_ne x 0 with rfl|nx
  · simp
  rcases eq_or_ne y 0 with rfl|ny
  · simp
  rw [pole,pole,pole,RatFunc.intDegree_mul nx ny]
  omega

theorem pole_mul_poly {x : RatFunc k} {P : k[X]} (hx : 0 < pole x) (hp : P ≠ 0) :
    pole (x * poly P) = pole x + P.natDegree := by
  have nx : x ≠ 0 := by rintro rfl; simp at hx
  unfold pole at *
  rw [RatFunc.intDegree_mul nx (poly_ne hp), RatFunc.intDegree_polynomial]
  omega

theorem pole_add (x y : RatFunc k) : pole (x+y) ≤ max (pole x) (pole y) := by
  rcases eq_or_ne y 0 with rfl|ny
  · simp
  rcases eq_or_ne (x+y) 0 with z|ns
  · simp [z]
  have := RatFunc.intDegree_add_le ny ns
  unfold pole
  omega

/-- The infinity filtration. -/
def flats (k : Type) [Field k] (n : ℕ) : Submodule k (RatFunc k) where
  carrier := {x | pole x ≤ n}
  zero_mem' := show pole _ ≤ n from by simp
  add_mem' hx hy := (pole_add ..).trans (max_le hx hy)
  smul_mem' c x hx := by
    change pole _ ≤ n
    rw [Algebra.smul_def]
    exact (pole_mul ..).trans (by rw [pole_const,zero_add]; exact hx)

theorem pole_sum {ι : Type} {s : Finset ι} {f : ι → RatFunc k} {n : ℕ}
    (h : ∀ i ∈ s, pole (f i) ≤ n) :
    pole (∑ i ∈ s, f i) ≤ n :=
  (flats k n).sum_mem h

/-- Coordinate height. -/
def ht (x : RatFunc k) := max x.denom.natDegree (pole x)

theorem ht_gap {x : RatFunc k} {P Q : k[X]} {n : ℕ} (hp : P.natDegree < n)
    (hq : Q.natDegree < n) (eq : x * poly P = poly Q) (nz : P ≠ 0) :
    ht x < n := by
  refine max_lt ?_ ?_
  · have d : x.denom ∣ P :=
      (RatFunc.denom_dvd nz).mpr ⟨Q,(eq_div_iff (poly_ne nz)).mpr eq⟩
    exact lt_of_le_of_lt (natDegree_le_of_dvd d nz) hp
  · by_contra! high
    have e := pole_mul_poly (x := x) (by omega) nz
    rw [eq,pole_poly] at e
    omega

/-- Alphabet of finite denominator letters. -/
abbrev Letter (k : Type) [Field k] := {P : k[X] // P.Monic ∧ Irreducible P}

abbrev root (i : Letter k) : k[X] := i.val

theorem root_deg (i : Letter k) : 0 < (root i).natDegree :=
  natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible i.property.2)

/-- Degree tariff. -/
def tariff (k : Type) [Field k] : Tariff (Letter k) where
  rate i := (root i).natDegree
  floor i := le_trans (by norm_num : (1:ℝ)/2 ≤ 1) (by exact_mod_cast root_deg i)

/-- Polynomial represented by a token list. -/
abbrev form (d : Tokens (Letter k)) := coin root d

theorem form_monic (d : Tokens (Letter k)) : (form d).Monic :=
  monic_prod_of_monic _ _ (fun x _ ↦ x.property.1.pow _)

theorem form_ne (d : Tokens (Letter k)) : form d ≠ 0 := (form_monic d).ne_zero

theorem cost_eq (d : Tokens (Letter k)) : (tariff k).cost d = (form d).natDegree := by
  rw [Tariff.cost_eq,form,coin,Finsupp.prod,natDegree_prod_of_monic]
  · simp only [natDegree_pow,Nat.cast_sum,Nat.cast_mul]
    rfl
  · exact fun x _ ↦ x.property.1.pow _

theorem form_rel {d e : Tokens (Letter k)} (h : Disjoint d.support e.support) :
    IsCoprime (form d) (form e) := by
  refine (coin_rel root ?_ h).isCoprime
  intro x y ne
  apply x.property.2.isRelPrime_iff_not_dvd.mpr
  intro dvd
  exact ne (Subtype.ext (eq_of_monic_of_associated x.property.1 y.property.1
    (x.property.2.associated_of_dvd y.property.2 dvd)))

theorem exists_form {P : k[X]} (h : P.Monic) :
    ∃ d, form d = P := by
  induction n : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases one : P = 1
    · exact ⟨0,by rw [one]; exact coin_zero _⟩
    by_cases irr : Irreducible P
    · exact ⟨Finsupp.single ⟨P,h,irr⟩ 1,by rw [form,coin_single,pow_one]⟩
    rw [h.irreducible_iff_natDegree,and_iff_right one] at irr
    push Not at irr
    obtain ⟨f,g,hf,hg,rfl,fd,gd⟩ := irr
    have := natDegree_mul hf.ne_zero hg.ne_zero
    obtain ⟨d,hd⟩ := ih f.natDegree (by omega) hf rfl
    obtain ⟨e,he⟩ := ih g.natDegree (by omega) hg rfl
    exact ⟨d+e,by rw [← hd,← he]; exact coin_add ..⟩

/-- Denominator tokens of a rational function. -/
def den (x : RatFunc k) : Tokens (Letter k) :=
  (exists_form x.monic_denom).choose

theorem form_den (x : RatFunc k) : form (den x) = x.denom :=
  (exists_form x.monic_denom).choose_spec

theorem cost_den (x : RatFunc k) : (tariff k).cost (den x) = x.denom.natDegree := by
  rw [cost_eq,form_den]

/-- Subspace of polynomials. -/
def integral (k : Type) [Field k] : Submodule k (RatFunc k) where
  carrier := Set.range poly
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩
    exact ⟨_,map_add ..⟩
  smul_mem' := by
    rintro c _ ⟨P,rfl⟩
    exact ⟨C c * P,by rw [map_mul,RatFunc.algebraMap_C,Algebra.smul_def]; rfl⟩

/-- Denominator cleared. -/
def Clears (P : k[X]) (x : RatFunc k) : Prop := x * poly P ∈ integral k

namespace Clears

variable {x y : RatFunc k} {P Q : k[X]}

theorem iff : Clears P x ↔ x.denom ∣ P := by
  rcases eq_or_ne P 0 with rfl|nz
  · simp [Clears]
  rw [RatFunc.denom_dvd nz]
  exact exists_congr (fun _ ↦ (eq_comm.trans (eq_div_iff (poly_ne nz)).symm))

theorem of_tokens {d : Tokens (Letter k)} (h : den x ≤ d) : Clears (form d) x := by
  rw [iff,← form_den]
  exact coin_dvd root h

theorem polynomial (P Q : k[X]) : Clears P (poly Q) := ⟨_,map_mul ..⟩

theorem mul (hx : Clears P x) (hy : Clears Q y) : Clears (P*Q) (x*y) := by
  obtain ⟨U,hu⟩ := hx
  obtain ⟨V,hv⟩ := hy
  exact ⟨U*V,by rw [map_mul,hu,hv,map_mul]; ring⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → RatFunc k}
    (h : ∀ i ∈ s, Clears P (f i)) : Clears P (∑ i ∈ s, f i) := by
  rw [Clears,Finset.sum_mul]
  exact Submodule.sum_mem _ h

end Clears

/-- Local regularity, allowing composite test polynomial. -/
def localRing (Q : k[X]) : Submodule k (RatFunc k) where
  carrier := {x | IsCoprime Q x.denom}
  zero_mem' := show IsCoprime _ _ from by simp; exact ⟨0,1,by ring⟩
  add_mem' := by
    intro x y hx hy
    exact (IsCoprime.mul_right hx hy).of_isCoprime_of_dvd_right (RatFunc.denom_add_dvd x y)
  smul_mem' := by
    intro c x hx
    rw [Algebra.smul_def]
    change IsCoprime Q (RatFunc.C c * x).denom
    refine IsCoprime.of_isCoprime_of_dvd_right ?_ (RatFunc.denom_mul_dvd ..)
    rw [RatFunc.denom_C,one_mul]
    exact hx

/-- Clear enough primary parts of the denominator, on tested letters. -/
theorem regular {d a : Tokens (Letter k)} {x : RatFunc k} {P : k[X]}
    (cover : ∀ i ∈ d.support, den x i ≤ a i) (dvd : form a ∣ P) :
    x * poly P ∈ localRing (form d) := by
  refine (form_rel (outside_disjoint d (den x))).of_isCoprime_of_dvd_right ?_
  rw [← Clears.iff,Clears,mul_assoc,mul_comm (poly _),← map_mul,← Clears,Clears.iff,← form_den]
  apply dvd_trans (coin_dvd root (localize_tokens le_rfl cover))
  rw [coin_add]
  exact mul_dvd_mul_left _ dvd

/-- Revealer: local regularity forces divisibility. -/
theorem reveal {d a : Tokens (Letter k)} {x : RatFunc k} {P : k[X]}
    (denom : a+d ≤ den x) (clean : x * poly (form a * P) ∈ localRing (form d)) :
    form d ∣ P := by
  let y := x * poly (form a * P)
  have rel : IsCoprime (form d) y.denom := clean
  apply rel.dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (form_ne a)).mp
  rw [← coin_add]
  apply dvd_trans (coin_dvd root denom)
  rw [mul_comm y.denom,← mul_assoc,← form,form_den,← Clears.iff,Clears,map_mul,← mul_assoc]
  exact (Clears.iff (x := y)).mpr dvd_rfl

end OAI.ArithmeticGeometry.Langlands.Pack.FF
