module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Bad prime, Frobenius, discriminant
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor

open IntermediateField
open Nat (Primes)

open NumberField BSD BSD.Common

attribute [local instance_reducible] Primes

namespace Character

variable {q : Primes} {n : ℕ} (χ : Character q n)

theorem abs_arch (v : IPlace ℚ) (g : GalAbs v.Completion) :
    χ.abs (v.loc g) = 1 := by
  by_cases hg : g = 1
  · rw [hg, map_one, map_one]
  rw [abs_apply, cycMod_loc_arch v _ hg, χ.even]

private theorem ndvd {p : Primes} (hp : p ≠ q) : ¬ p.val ∣ q.val :=
  fun h => hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp h))

theorem abs_inertia (v : FPlace ℚ) (h : v.p ≠ q) {g} (hg : g ∈ v.inertia) :
    χ.abs g = 1 := by
  rw [abs_apply, cycMod_inertia v (ndvd h) hg, map_one]

theorem abs_frob (v : FPlace ℚ) (h : v.p ≠ q) (u : (ZMod q.val)ˣ)
    (hu : u.val = v.p.val) :
    χ.abs v.arithFrob = χ.hom u := by
  rw [abs_apply]
  congr 1
  ext1
  rw [cycMod_arithFrob v (ndvd h), hu]
  rfl

theorem abs_inertia_onto (x : Multiplicative (ZMod n)) :
    ∃ g ∈ (ratPlace q).inertia, χ.abs g = x := by
  obtain ⟨u, rfl⟩ := χ.onto x
  have t : (ratPlace q).inertia.map (cycMod ℚ q.val) = ⊤ := by
    suffices ∀ d : ℕ, q.val^1 = d → ∀ [NeZero d],
        (ratPlace q).inertia.map (cycMod ℚ d) = ⊤ from this _ (pow_one _)
    rintro d rfl _
    exact inertia_cycMod_prime_pow (ratPlace q) 1
  obtain ⟨g, hg, rfl⟩ : u ∈ (ratPlace q).inertia.map (cycMod ℚ q.val) := t.symm ▸ trivial
  exact ⟨g, hg, χ.abs_apply g⟩

theorem κ_quotient (i : K q n →ₐ[ℚ] AlgebraicClosure ℚ) (g : GalAbs ℚ) :
    χ.κ (GalAbs.quotient i g) = χ.abs g :=
  χ.κ_eq_abs i g _ (GalAbs.quotient_apply i g)

section
variable [Places (K q n)]

include χ

theorem unramified (w : FPlace (K q n)) (h : w.p ≠ q) :
    w.ramificationIdx ℚ = 1 := by
  let v := ratPlace w.p
  obtain ⟨i, hi⟩ := v.exists_over w.below_rat
  rw [← hi, ← FPlace.card_inertiaOver, ← v.map_inertia]
  have : v.inertia.map (GalAbs.quotient i).toMonoidHom = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨g, hg, rfl⟩
    change GalAbs.quotient i g = 1
    apply χ.κ.injective
    rw [κ_quotient, abs_inertia χ v h hg, map_one]
  rw [this, Subgroup.card_bot]

theorem κ_frob (w : FPlace (K q n)) (h : w.p ≠ q)
    (u : (ZMod q.val)ˣ) (hu : u.val = w.p.val) :
    χ.κ (w.frobOver ℚ) = χ.hom u := by
  let v := ratPlace w.p
  obtain ⟨i, hi⟩ := v.exists_over w.below_rat
  rw [← hi, ← v.quotient_arithFrob_of_unramified i, κ_quotient]
  · exact χ.abs_frob v h u hu
  · rw [hi, χ.unramified w h]

theorem ramified (w : FPlace (K q n)) (h : w.p = q) :
    w.ramificationIdx ℚ = n := by
  obtain ⟨i, hi⟩ := (ratPlace q).exists_over (w := w) (by rw [w.below_rat, h])
  rw [← hi, ← FPlace.card_inertiaOver, ← FPlace.map_inertia]
  have : (ratPlace q).inertia.map (GalAbs.quotient i).toMonoidHom = ⊤ := by
    apply top_le_iff.mp
    intro f _
    obtain ⟨g, hg, t⟩ := χ.abs_inertia_onto (χ.κ f)
    exact ⟨g, hg, χ.κ.injective ((χ.κ_quotient i g).trans t)⟩
  rw [this, Subgroup.card_top, IsGalois.card_aut_eq_finrank, χ.K_finrank]

theorem inertia_degree (w : FPlace (K q n)) (h : w.p = q) :
    w.inertiaDeg ℚ = 1 := by
  have t : n * w.inertiaDeg ℚ ≤ n :=
    calc
      _ = w.ramificationIdx ℚ * w.inertiaDeg ℚ := by rw [χ.ramified w h]
      _ ≤ _ := by
        conv_rhs => rw [← χ.K_finrank, ← (w.below ℚ).sum_ramification_inertia (K q n)]
        exact Finset.single_le_sum
          (f := fun x : {v : FPlace (K q n) // v.below ℚ = w.below ℚ} =>
            x.val.ramificationIdx ℚ * x.val.inertiaDeg ℚ)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨w, rfl⟩)
  exact le_antisymm ((Nat.mul_le_mul_left_iff χ.pos).mp (by simpa)) (w.inertiaDeg_pos ℚ)

theorem unique_place : ∃! w : FPlace (K q n), w.p = q := by
  let S := { w : FPlace (K q n) // w.below ℚ = ratPlace q }
  have hv (w : S) : w.val.p = q := w.val.below_rat.symm.trans w.prop
  have hc := (ratPlace q).sum_ramification_inertia (K q n)
  rw [χ.K_finrank, Finset.sum_const_nat (m := n), Finset.card_univ] at hc
  · obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.mp
      (show Fintype.card S = 1 from mul_right_cancel₀ χ.pos.ne' (hc.trans (one_mul _).symm))
    exact ⟨w, hv w, fun v h => congrArg Subtype.val
      (hw ⟨v, v.below_rat.trans (congrArg ratPlace h)⟩)⟩
  · intro v _
    rw [χ.ramified v (hv v), χ.inertia_degree v (hv v), mul_one]

end

private theorem discr_lower_aux {E : Type} [Field E] [NumberField E] [Places E]
    (w : FPlace E) :
    w.q ^ (w.ramificationIdx ℚ - 1) ∣ (discr E).natAbs := by
  have hp := Ideal.under_ne_bot ℤ w.toPrime.ne_bot
  have d : w.asIdeal ^ w.ramificationIdx ℚ ∣
      (w.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 E)) := by
    rw [Ideal.dvd_iff_le, ← w.ramificationIdx_int,
      ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp]
    exact Ideal.le_pow_ramificationIdx'
  have h := pow_sub_one_dvd_differentIdeal ℤ _ _ hp d
  rw [w.q_eq, ← map_pow Ideal.absNorm, ← absNorm_differentIdeal E (𝓞 E)]
  exact map_dvd _ h

private theorem pow_discr_dvd (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [Algebra E F] :
    (discr E).natAbs ^ Module.finrank E F ∣ (discr F).natAbs := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) F (𝓞 F)]
  exact dvd_mul_left ..

include χ in
/-- Absolute discriminant. Lower bound from the (total) ramification;
upper bound by the discriminant tower formula applied under the full
cyclotomic field. -/
theorem discr_natAbs : (discr (K q n)).natAbs = q.val ^ (n-1) := by
  let := (inclusion (K_le_full q n)).toRingHom.toAlgebra
  let d := Module.finrank (K q n) (fullField q)
  have hd : 0 < d := Module.finrank_pos
  have t : n * d = q.val - 1 := by
    simpa only [χ.K_finrank,
      IsCyclotomicExtension.finrank (fullField q)
        (Polynomial.cyclotomic.irreducible_rat q.prop.pos),
      Nat.totient_prime q.prop] using Module.finrank_mul_finrank ℚ (K q n) (fullField q)
  have up : (discr (K q n)).natAbs ^ d ∣ q.val ^ (q.val - 2) := by
    simpa [IsCyclotomicExtension.Rat.discr_prime q.val (fullField q),
      Int.natAbs_mul, Int.natAbs_pow]
      using pow_discr_dvd (K q n) (fullField q)
  obtain ⟨k, -, e⟩ := (Nat.dvd_prime_pow q.prop).mp ((dvd_pow_self _ hd.ne').trans up)
  obtain ⟨w, hw⟩ := χ.unique_place.exists
  have lo := discr_lower_aux w
  rw [w.q_eq_p_pow, hw, χ.inertia_degree w hw, pow_one, χ.ramified w hw, e,
    Nat.pow_dvd_pow_iff_le_right q.prop.one_lt] at lo
  rw [e, ← pow_mul, Nat.pow_dvd_pow_iff_le_right q.prop.one_lt] at up
  have : k < n := Nat.lt_of_mul_lt_mul_right (up.trans_lt
    (show _ < n * d by have := q.prop.one_lt; omega))
  rw [e, show k = n-1 by omega]

end Character

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor
