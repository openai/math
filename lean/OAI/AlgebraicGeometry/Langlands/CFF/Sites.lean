module

public import OAI.AlgebraicGeometry.Langlands.CFF.Affine

/-! # Prime ideals and stalks on the affine curve -/

@[expose] public section

noncomputable section
open Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Set (Place k F)} {w : Place k F}

/-- Evaluation at a closed point in the affine open. -/
def site (hw : w ∉ S) : affine S →ₐ[k] k :=
  w.residue.comp (Subalgebra.inclusion (affine_le hw))

def ideal (hw : w ∉ S) : Ideal (affine S) := RingHom.ker (site hw)

instance (hw : w ∉ S) : (ideal hw).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨_, (site hw).commutes c⟩

theorem mem_ideal (hw : w ∉ S) (x) : x ∈ ideal hw ↔ w.Has (x : F) 1 :=
  w.residue_zero _

theorem not_mem_ideal (hw : w ∉ S) (x) :
    x ∉ ideal hw ↔ (x : F) ≠ 0 ∧ w.ord x = 0 := by
  have := w.ord_nonneg (affine_le hw x.property)
  rw [mem_ideal, Place.Has, not_or]
  exact and_congr Iff.rfl (by omega)

theorem exists_site {I : Ideal (affine S)} (hp : I.IsPrime) (hne : I ≠ ⊥) :
    ∃ (w : Place k F) (hw : w ∉ S), I = ideal hw := by
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hne : (x : F) ≠ 0 := fun e => hne (Subtype.ext e)
  let T := {w : Place k F | 0 < w.ord x} \ S
  let := ((finite_zeros (k := k) (x : F)).sdiff : T.Finite).fintype
  suffices H : Finset.univ.inf (fun w : T => ideal w.property.2) ≤ I by
    obtain ⟨w, _, hw⟩ := hp.inf_le'.mp H
    exact ⟨w, w.property.2, (Ideal.IsMaximal.eq_of_le (by infer_instance) hp.ne_top hw).symm⟩
  intro y hy
  by_cases hzero : (y : F) = 0
  · rw [show y = 0 from Subtype.ext hzero]
    exact I.zero_mem
  let n := Finset.univ.sup (fun w : T => (w.val.ord x).toNat) + 1
  have hm : (y : F) ^ n / x ∈ affine S := by
    refine mem_affine.mpr fun w hw => w.mem.mpr ?_
    rw [w.ord_div (pow_ne_zero _ hzero) hne, w.ord_pow, sub_nonneg]
    by_cases hpos : 0 < w.ord x
    · let v : T := ⟨w, hpos, hw⟩
      have hm : y ∈ ideal hw := (Finset.inf_le (f := fun w : T => ideal w.property.2)
        (Finset.mem_univ v)) hy
      have hle : (w.ord x).toNat ≤ n :=
        (Finset.le_sup (f := fun w : T => (w.val.ord x).toNat) (Finset.mem_univ v)).trans
          (Nat.le_succ _)
      exact le_trans (by omega) (le_mul_of_one_le_right (Int.natCast_nonneg _)
        (((mem_ideal _ _).mp hm).le hzero))
    · exact (not_lt.mp hpos).trans (mul_nonneg (Int.natCast_nonneg _)
        (w.ord_nonneg (affine_le hw y.property)))
  apply (hp.pow_mem_iff_mem n (Nat.succ_pos _)).mp
  rw [show y ^ n = ⟨_, hm⟩ * x from Subtype.ext (div_mul_cancel₀ _ hne).symm]
  exact I.mul_mem_left _ hx

/-- The affine coordinate algebra localizes at the closed point onto the valuation ring. -/
theorem fraction_regular (hs : S.Nonempty) (hw : w ∉ S) {x : F} (hx : x ∈ w.ring) :
    ∃ b : affine S, b ∉ ideal hw ∧ x * b ∈ affine S := by
  have := fraction_affine hs
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective (affine S) x
  have hne : (b : F) ≠ 0 := fun e => nonZeroDivisors.ne_zero hb (Subtype.ext e)
  have hxb : x * b = a := by
    rw [← he]
    exact div_mul_cancel₀ _ hne
  obtain ⟨t, ht⟩ := single_pole w
  have hn := (ht w).mpr rfl
  have ht' : t ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -w.ord t = (m : ℤ) + 1 := ⟨(-w.ord t - 1).toNat, by omega⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (w.ord_nonneg (affine_le hw b.property))
  let c := (b : F) ^ (m + 1) * t ^ n
  have hord : w.ord c = 0 := by
    rw [w.ord_mul (pow_ne_zero _ hne) (pow_ne_zero _ ht'),
      w.ord_pow, w.ord_pow, hn, Int.natCast_add, Int.natCast_one, ← hm]
    ring
  have hc : c ∈ w.ring := w.mem.mpr hord.ge
  have haway (v) (hne : v ≠ w) : t ∈ v.ring := v.mem.mpr
    (not_lt.mp fun h => hne ((ht v).mp h))
  have hcmem : c ∈ affine S := mem_affine.mpr fun v hv => by
    obtain rfl | h := eq_or_ne v w
    · exact hc
    exact mul_mem (pow_mem (affine_le hv b.property) _) (pow_mem (haway v h) _)
  refine ⟨⟨c, hcmem⟩, (not_mem_ideal _ _).mpr
    ⟨mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ ht'), hord⟩,
    mem_affine.mpr fun v hv => ?_⟩
  obtain rfl | h := eq_or_ne v w
  · exact mul_mem hx hc
  change x * (_ ^ (m + 1) * _) ∈ _
  rw [pow_succ', ← mul_assoc, ← mul_assoc, hxb]
  exact mul_mem (mul_mem (affine_le hv a.property) (pow_mem (affine_le hv b.property) _))
    (pow_mem (haway v h) _)

private theorem ideal_ring_le (hs : S.Nonempty) {v : Place k F}
    {hw : w ∉ S} {hv : v ∉ S} (h : ideal hw = ideal hv) : w.ring ≤ v.ring := by
  intro x hx
  obtain ⟨b, hb, hm⟩ := fraction_regular hs hw hx
  rw [h, not_mem_ideal] at hb
  rw [← mul_inv_cancel_right₀ hb.1 x]
  exact mul_mem (affine_le hv hm) (by simp [v.mem, hb.2])

theorem eq_of_ideal (hs : S.Nonempty) {v : Place k F} {hw : w ∉ S} {hv : v ∉ S}
    (h : ideal hw = ideal hv) : w = v :=
  Place.ext (le_antisymm (ideal_ring_le hs h) (ideal_ring_le hs h.symm))

theorem ideal_ne_bot (hs : S.Nonempty) (hw : w ∉ S) : ideal hw ≠ ⊥ := by
  obtain ⟨v, hv⟩ := hs
  obtain ⟨t, ht⟩ := single_pole v
  let a : affine S := ⟨t, mem_affine.mpr fun i hi => i.mem.mpr
    (not_lt.mp fun h => hi (((ht i).mp h).symm ▸ hv))⟩
  let r := site hw a
  have hm : a - algebraMap k _ r ∈ ideal hw :=
    RingHom.mem_ker.mpr (by simp [r])
  intro h
  rw [h, Ideal.mem_bot, sub_eq_zero] at hm
  have ht' : t = algebraMap k F r := congrArg Subtype.val hm
  simpa [ht'] using (ht v).mpr rfl

/-- A non-generic point factors through a closed point. -/
theorem exists_site_of_not_injective {K : Type*} [Field K] [Algebra k K]
    (f : affine S →ₐ[k] K) (hf : ¬ Function.Injective f) :
    ∃ (w : Place k F) (hw : w ∉ S), ∀ x, f x = algebraMap k K (site hw x) := by
  obtain ⟨w, hw, h⟩ := exists_site (RingHom.ker_isPrime f)
    (mt (RingHom.injective_iff_ker_eq_bot f).mpr hf)
  refine ⟨w, hw, fun x => ?_⟩
  rw [← f.commutes, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, h]
  exact RingHom.mem_ker.mpr (by simp)

end OAI.AlgebraicGeometry.Langlands.CFF
