module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Weight
import Mathlib.RingTheory.PowerSeries.Ideal

/-!
# Zariski density and inversion
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open Brand PowerSeries
open scoped PowerSeries.WithPiTopology

variable {p : Nat.Primes}

private lemma raise {P : Λ p → Prop} (h : IsClosed {x | P x})
    (c : ∀ a, P (C a)) (add : ∀ x y, P x → P y → P (x+y)) (step : ∀ x, P x → P (x*X)) (z) :
    P z := by
  refine (WithPiTopology.denseRange_toPowerSeries _).induction_on z h ?_
  intro a
  induction a using Polynomial.induction_on with
  | C a => rw [Polynomial.coe_C]; exact c _
  | add x y i j => rw [Polynomial.coe_add]; exact add _ _ i j
  | monomial n a i =>
    rw [pow_succ, ←mul_assoc, Polynomial.coe_mul, Polynomial.coe_X]
    exact step _ i

private lemma dvd (n : ℤ) (x : Λ p) :
    X-C (weight p n X) ∣ x-C (weight p n x) := by
  refine raise (P := fun x => X-C (weight p n X) ∣ x-C (weight p n x)) ?_ ?_ ?_ ?_ x
  · have := compact p
    let a := X-C (weight p n X)
    have cl : IsClosed {x | a ∣ x} := by
      simpa only [Set.range, Pi.mul_apply, a, eq_comm, dvd_def] using
        (isCompact_range (continuous_const.mul continuous_id : Continuous (a * ·))).isClosed
    exact cl.preimage (continuous_id.sub (WithPiTopology.continuous_C.comp (continuous_weight ..)))
  · intro y; simp
  · intro x y i j
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add i j
  · intro x i
    rw [map_mul, map_mul]
    convert dvd_add (dvd_mul_of_dvd_left i X)
      (dvd_mul_of_dvd_right dvd_rfl (C (weight p n x))) using 1
    ring

private lemma vanish (b : Branch p) (x : Λ p) (m : ℤ)
    (h : ∀ n, On b n → m < n → weight p n x = 0) : x = 0 := by
  revert m
  apply wellFounded_dvdNotUnit.induction x
  clear x
  · intro x ih m h
    obtain ⟨n, hn, lt⟩ := exists_on b m
    have d := dvd n x
    rw [h n hn lt, map_zero, sub_zero] at d
    obtain ⟨y, rfl⟩ := d
    by_cases z : y = 0
    · rw [z, mul_zero]
    exfalso
    refine z (ih y ⟨z, _, ?_, mul_comm _ y⟩ n ?_)
    · intro u
      simpa using u.map (weight p n)
    · intro k hk g
      have e := h k hk (lt.trans g)
      rw [map_mul, map_sub, weight_C] at e
      refine (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ?_)
      rw [weight_X, weight_X, ←principal_int, ←principal_int]
      intro eq
      exact g.ne' (Int.cast_injective
        (Multiplicative.ofAdd.injective (principal_inj p (Units.ext (sub_left_inj.mp eq)))))

lemma ev_dense (b : Branch p) {x y : Λ p}
    (h : ∀ n, On b n → 2 ≤ n → ev p n x = ev p n y) : x = y := by
  apply sub_eq_zero.mp
  refine vanish b _ 1 (fun n hn t => ?_)
  rw [map_sub]
  exact sub_eq_zero.mpr (Subtype.ext (h n hn t))

private lemma ext_weight {x y : Λ p} (h : ∀ n, weight p n x = weight p n y) : x = y :=
  ev_dense 0 (fun n _ _ => congrArg Subtype.val (h n))

open Multiplicative

private lemma graph (x : Λ p) : ∃ y, ∀ n, weight p n y = weight p (-n) x := by
  refine raise (P := fun x => ∃ y, ∀ n, weight p n y = weight p (-n) x) ?_ ?_ ?_ ?_ x
  · have := compact p
    simpa only [Set.preimage, Set.mem_range, funext_iff] using
      (isCompact_range (continuous_pi (continuous_weight p))).isClosed.preimage
      (continuous_pi fun n => continuous_weight p (-n))
  · intro a; exact ⟨C a, by simp⟩
  · rintro x y ⟨z, h⟩ ⟨w, g⟩
    exact ⟨z+w, by intro n; rw [map_add, map_add, h, g]⟩
  · rintro x ⟨z, h⟩
    refine ⟨z*((groupLike p (ofAdd (-1))).val-1), fun n => ?_⟩
    rw [map_mul, map_sub, map_one, h, weight_groupLike, map_mul, weight_X,
      ofAdd_neg, map_inv, principal_one, inv_zpow, zpow_neg]

variable (p)

/-- Invert the group variable. -/
noncomputable def reverse : Λ p →+* Λ p where
  toFun x := (graph x).choose
  map_add' x y := ext_weight fun n => by
    rw [map_add, (graph _).choose_spec, (graph _).choose_spec, (graph _).choose_spec, map_add]
  map_mul' x y := ext_weight fun n => by
    rw [map_mul, (graph _).choose_spec, (graph _).choose_spec, (graph _).choose_spec, map_mul]
  map_one' := ext_weight fun n => by rw [(graph _).choose_spec, map_one, map_one]
  map_zero' := ext_weight fun n => by rw [(graph _).choose_spec, map_zero, map_zero]

lemma weight_reverse (n x) : weight p n (reverse p x) = weight p (-n) x :=
  (graph _).choose_spec _

lemma continuous_reverse : Continuous (reverse p) := by
  have := compact p
  have e := (continuous_pi (continuous_weight p)).isClosedEmbedding
    (fun _ _ h => ext_weight (congrFun h))
  refine e.continuous_iff.mpr (continuous_pi fun n => ?_)
  change Continuous (fun x => weight p n (reverse p x))
  simpa only [weight_reverse] using continuous_weight p (-n)

lemma ev_reverse (n x) : ev p n (reverse p x) = ev p (-n) x :=
  congrArg Subtype.val (weight_reverse ..)

lemma const_reverse (x) : constantCoeff (reverse p x) = constantCoeff x := by
  rw [←weight_zero, weight_reverse, neg_zero]

@[simp] lemma reverse_reverse (x) : reverse p (reverse p x) = x :=
  ext_weight fun n => by rw [weight_reverse, weight_reverse, neg_neg]

@[simp] lemma reverse_C (a) : reverse p (C a) = C a :=
  ext_weight fun n => by rw [weight_reverse, weight_C, weight_C]

lemma reverse_X : reverse p X = (groupLike p (ofAdd (-1))).val - 1 :=
  ext_weight fun n => by
    rw [weight_reverse, weight_X, map_sub, map_one, weight_groupLike,
      ofAdd_neg, map_inv, principal_one, inv_zpow, zpow_neg]

lemma reverse_char {p : Nat.Primes} (b : Branch p) (x) :
    reverse p (char (-b) x).val * (char b x).val = 1 := by
  refine ev_dense b (fun n hn _ => ?_)
  apply congrArg Subtype.val
  rw [map_mul, weight_reverse, show -b = ↑(-n) by rw [Int.cast_neg]; exact congrArg Neg.neg (Eq.symm hn),
    weight_char, ← show (↑n : Branch p) = b from hn, weight_char, zpow_neg, Units.inv_mul, map_one]

lemma reverse_mul : (1 + reverse p X) * (1 + X) = 1 := by
  simpa using reverse_char (p := p) 0 (γ p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
