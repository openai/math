module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.Algebra.Field.ZMod

/-!
# Unlimited residue center supply

JC beams need interpolation centers with independent residues simultaneously at all places over p, in arbitrarily large additive grids.
We build the grids recursively: the ring of algebraic integers has a simple polynomial way of avoiding finitely many centers.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

open Polynomial

local notation "A" => (integralClosure ℤ (AlgClosure ℚ) : Type)

theorem monic_root {f : A[X]} (hm : f.Monic) (hp : 0 < f.degree) :
    ∃ x : A, aeval x f = 0 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgClosure ℚ) f hp.ne'
  let x : A := ⟨a, isIntegral_trans a (show IsIntegral A a from ⟨f,hm,ha⟩)⟩
  refine ⟨x, Subtype.ext ?_⟩
  change algebraMap A (AlgClosure ℚ) _ = 0
  rw [← aeval_algebraMap_apply]
  exact ha

theorem raise_center {n : ℕ} (hn : 0 < n) (a : A) : ∃ x : A, x ^ n = a := by
  obtain ⟨x, hx⟩ := monic_root (monic_X_pow_sub_C a hn.ne') (by
    rw [degree_X_pow_sub_C hn]; exact_mod_cast hn)
  exact ⟨x, by simpa [sub_eq_zero] using hx⟩

theorem avoid_centers {ι : Type} [Finite ι] (c : ι → A) : ∃ x : A, ∀ i, IsUnit (x - c i) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim⟩
  rename_i hi
  let := Fintype.ofFinite ι
  let f := ∏ i, (X - C (c i))
  have m : f.Monic := monic_prod_X_sub_C ..
  have d (i : ι) : X - C (c i) ∣ f := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have h := degree_le_of_dvd (d hi.some) m.ne_zero
  rw [degree_X_sub_C] at h
  have hp : 0 < f.degree := lt_of_lt_of_le zero_lt_one h
  have hp' : (1 : A[X]).degree < f.degree := by rwa [degree_one]
  obtain ⟨x, hx⟩ := monic_root (m.add_of_left hp') (by
    rwa [degree_add_eq_left_of_degree_lt hp'])
  rw [map_add, map_one, ← eq_neg_iff_add_eq_zero] at hx
  refine ⟨x, fun i => ?_⟩
  have hd := map_dvd (aeval x) (d i)
  rw [map_sub, aeval_X, aeval_C, hx] at hd
  exact isUnit_of_dvd_unit hd isUnit_one.neg

theorem center_sum (x : A) : ∃ y z : A, IsUnit y ∧ IsUnit z ∧ x = y + z := by
  obtain ⟨y,hy⟩ := avoid_centers (fun b : Bool => if b then x else 0)
  exact ⟨y, x - y, by simpa using hy false, by simpa using (hy true).neg, (add_sub_cancel y x).symm⟩

private theorem grid_aux (B K : Type) [CommRing B] [Field K] [Finite K]
    (L : K →+* B)
    (avoid : ∀ {ι : Type} [Finite ι] (c : ι → B), ∃ x, ∀ i, IsUnit (x - c i))
    (n : ℕ) :
    ∃ f : (Fin n → K) →+ B, ∀ v ≠ 0, IsUnit (f v) := by
  induction n with
  | zero =>
    refine ⟨0, fun _ hv => (hv ?_).elim⟩
    exact Subsingleton.elim ..
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨x,hx⟩ := avoid (fun v : Fin (n+1) → K => -(L ((v 0)⁻¹) * f (v ∘ Fin.succ)))
    let g : (Fin (n+1) → K) →+ B := {
      toFun v := L (v 0) * x + f (v ∘ Fin.succ)
      map_zero' := by
        change L 0 * x + f 0 = _
        simp
      map_add' v w := by
        change L (_+_) * x + f ((v ∘ Fin.succ) + (w ∘ Fin.succ)) = _
        rw [map_add, map_add, add_mul, add_add_add_comm]
    }
    refine ⟨g, fun v hv => ?_⟩
    change IsUnit (L (v 0) * x + f (v ∘ Fin.succ))
    by_cases h : v 0 = 0
    · rw [h, map_zero, zero_mul, zero_add]
      exact hf _ fun e => hv (funext (Fin.cases h (congrFun e)))
    · have u := ((isUnit_iff_ne_zero.mpr h).map L).mul (hx v)
      rw [sub_neg_eq_add, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h,
        map_one, one_mul] at u
      exact u

/-- Arbitrarily high-dimensional additive grids with unit differences simultaneously
at all places over p. -/
theorem center_grid (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ c : (Fin k → ZMod p) → A,
      c 0 = 0 ∧
      (∀ i j, (p:A) ∣ c i - c j - c (i-j)) ∧
      (∀ i j, i ≠ j → ∃ y, (p:A) ∣ 1 - (c i - c j)*y) := by
  let I := Ideal.span {(p:A)}
  let R := A ⧸ I
  let r : A →+* R := Ideal.Quotient.mk I
  have h (x : A) : r x = 0 ↔ (p:A) ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let L : ZMod p →+* R := ZMod.castHom (ringChar.dvd (by
    rw [← map_natCast r p]
    exact (h _).mpr dvd_rfl)) _
  have surj : Function.Surjective r := Ideal.Quotient.mk_surjective
  obtain ⟨f,hf⟩ := grid_aux R _ L (by
    intro ι _ b
    choose c hc using fun i => surj (b i)
    obtain ⟨x,hx⟩ := avoid_centers c
    refine ⟨r x, fun i => ?_⟩
    rw [← hc, ← map_sub]
    exact (hx i).map r) k
  choose a ha using fun i => surj (f i)
  let c i := a i - a 0
  have hc i : r (c i) = f i := by simp [c, ha]
  refine ⟨c, sub_self _, ?_, ?_⟩
  · intro i j
    rw [← h, map_sub, map_sub, hc, hc, hc, map_sub, sub_self]
  · intro i j hij
    have u := hf _ (sub_ne_zero.mpr hij)
    obtain ⟨y,hy⟩ := surj (↑(u.unit⁻¹))
    refine ⟨y, ?_⟩
    rw [← h, map_sub, map_one, map_mul, map_sub, hc, hc, ← map_sub, hy, sub_eq_zero]
    exact (Units.mul_inv u.unit).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
