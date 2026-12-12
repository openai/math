module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Laurent

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Bounds at zero and infinity

Laurent polynomial support intervals, phrased for convenient use
with both patches at once. Work directly with coefficients.
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]

/-- Upper or lower endpoints. -/
inductive Dir | hi | lo

abbrev Dir.lt (d : Dir) (a b : ℤ) : Prop :=
  match d with
  | .hi => a < b
  | .lo => b < a
abbrev Dir.le (d : Dir) (a b : ℤ) : Prop :=
  match d with
  | .hi => a ≤ b
  | .lo => b ≤ a

def Bound (d : Dir) (p : LP R) (a : ℤ) : Prop :=
  ∀ k, d.lt a k → cf k p = 0

abbrev Up := Bound (R := R) .hi
abbrev Lo := Bound (R := R) .lo

namespace Bound
variable {d : Dir} {p q : LP R} {a b : ℤ}

lemma of_ne (h : Bound d p a) {k : ℤ} (hk : cf k p ≠ 0) : d.le k a := by
  have : ¬ d.lt a k := fun l => hk (h k l)
  cases d <;> omega

lemma mono (h : Bound d p a) (hab : d.le a b) : Bound d p b :=
  fun _ hk => h _ (by cases d <;> omega)

lemma by_coeff (h : Bound d p a) {q : LP S}
    (f : ∀ k, cf k p = 0 → cf k q = 0) : Bound d q a :=
  fun k hk => f k (h k hk)

@[simp] lemma zero : Bound d (0 : LP R) a := fun _ _ => map_zero _

lemma add (hp : Bound d p a) (hq : Bound d q a) : Bound d (p+q) a :=
  fun k hk => by rw [map_add, hp k hk, hq k hk, add_zero]

lemma neg (hp : Bound d p a) : Bound d (-p) a :=
  hp.by_coeff fun k hk => by rw [map_neg, hk, neg_zero]

lemma sub (hp : Bound d p a) (hq : Bound d q a) : Bound d (p-q) a := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

lemma smul (hp : Bound d p a) (r : R) : Bound d (r • p) a :=
  hp.by_coeff fun k hk => by rw [map_smul, hk, smul_zero]

lemma sum {ι : Type*} {s : Finset ι} {f : ι → LP R} (h : ∀ i ∈ s, Bound d (f i) a) :
    Bound d (∑ i ∈ s, f i) a :=
  fun _ hk => by rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi _ hk

lemma alter (hp : Bound d p a) (f : ℤ → R) : Bound d (alter f p) a :=
  hp.by_coeff fun k hk => by rw [cf_alter, hk, mul_zero]

lemma trim (hp : Bound d p a) (s : Set ℤ) : Bound d (trim s p) a := hp.alter _

lemma cut {s : Set ℤ} (h : ∀ k ∈ s, d.le k a) : Bound d (LineCohomology.trim s p) a :=
  fun k hk => cf_trim_notMem (fun l => by have := h k l; cases d <;> omega) _

lemma lmap (hp : Bound d p a) (φ : R →+* S) : Bound d (lmap φ p) a :=
  hp.by_coeff fun k hk => by rw [cf_lmap, hk, map_zero]

lemma single (r : R) : Bound d (.single a r) a :=
  fun k hk => (cf_single ..).trans (ite_eq_right (by cases d <;> omega))

lemma T (a : ℤ) : Bound d (T a : LP R) a := single _
lemma C (r : R) : Bound d (C r) 0 := single _
lemma one : Bound d (1 : LP R) 0 := C _

lemma mul (hp : Bound d p a) (hq : Bound d q b) : Bound d (p*q) (a+b) := by
  intro k hk
  rw [cf_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := hp.of_ne (mem_sup.mp hi)
  rw [hq _ (by cases d <;> omega), mul_zero]

lemma top_mul (hp : Bound d p a) (hq : Bound d q b) :
    cf (a+b) (p*q) = cf a p * cf b q := by
  rw [cf_mul, Finset.sum_eq_single a]
  · rw [add_sub_cancel_left]
  · intro i hi hne
    have := hp.of_ne (mem_sup.mp hi)
    rw [hq _ (by cases d <;> omega), mul_zero]
  · intro he
    rw [mem_sup, not_not] at he
    rw [he, zero_mul]

lemma pow (hp : Bound d p a) (n : ℕ) : Bound d (p^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hp

lemma dz (hp : Bound d p a) : Bound d (dz p) (a-1) :=
  fun _ hk => by rw [cf_dz, hp _ (by cases d <;> omega), mul_zero]

end Bound

namespace Bound

variable {p : LP R} {a b : ℤ}

lemma down (hp : Up p a) (h : cf a p = 0) : Up p (a-1) := by
  intro i hi
  by_cases he : i = a
  · exact he ▸ h
  · exact hp i (by omega)

lemma up (hp : Lo p a) (h : cf a p = 0) : Lo p (a+1) := by
  intro i hi
  by_cases he : i = a
  · exact he ▸ h
  · exact hp i (by omega)

lemma invert_lo (hp : Up p a) : Lo (invert p) (-a) :=
  fun _ hk => (cf_invert ..).trans (hp _ (by omega))

lemma invert_up (hp : Lo p a) : Up (invert p) (-a) :=
  fun _ hk => (cf_invert ..).trans (hp _ (by omega))

lemma eq_zero (lo : Lo p a) (up : Up p b) (h : b < a) : p = 0 := by
  apply cf_ext
  intro i
  rw [map_zero]
  rcases lt_or_ge i a with hi|hi
  · exact lo i hi
  · exact up i (by omega)

lemma toLaurent (p : R[X]) : Lo p.toLaurent 0 :=
  fun _ h => cf_toLaurent_neg h _

lemma from_trunc (hp : Lo p 0) : (LaurentPolynomial.trunc p).toLaurent = p := by
  apply cf_ext; intro i
  rw [cf_toLaurent']
  split
  · rw [coeff_truncLP, Int.toNat_of_nonneg ‹_›]
  · exact (hp i (by omega)).symm

lemma dz_lo (hp : Lo p 0) : Lo (LineCohomology.dz p) 0 :=
  hp.dz.up (by rw [cf_dz]; simp)

end Bound

def width (p : LP R) : ℕ := p.coeff.support.sup Int.natAbs

lemma width_le {p : LP R} {N : ℕ} :
    width p ≤ N ↔ Lo p (-(N:ℤ)) ∧ Up p N := by
  rw [width, Finset.sup_le_iff]
  constructor
  · intro h
    constructor <;> intro i hi <;> by_contra hn <;> have := h i (mem_sup.mpr hn) <;> omega
  · rintro ⟨l,u⟩ i hi
    have hl := l.of_ne (mem_sup.mp hi)
    have hu := u.of_ne (mem_sup.mp hi)
    omega

lemma lo_width (p : LP R) : Lo p (-(width p : ℤ)) := (width_le.mp le_rfl).1

lemma up_width (p : LP R) : Up p (width p) := (width_le.mp le_rfl).2
