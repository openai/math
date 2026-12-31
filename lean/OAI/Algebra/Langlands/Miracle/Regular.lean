module

public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Regular sequences and depth

In a Noetherian local ring, generators of an ideal whose radical contains a regular
sequence of the same length form a regular sequence. We exchange one element at a time.
-/

public section

namespace OAI.Algebra.Langlands.Miracle

open IsLocalRing RingTheory.Sequence

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

variable {M : Type*} [AddCommGroup M] [Module R M]

omit [IsLocalRing R] in
private lemma regular_iff {x : R} :
    IsSMulRegular M x ↔ ∀ p ∈ associatedPrimes R M, x ∉ p := by
  have hf : x ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) ↔ ∃ y : M, y ≠ 0 ∧ x • y = 0 :=
    by rw [biUnion_associatedPrimes_eq_zero_divisors]; rfl
  replace hf := not_congr hf
  simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists] at hf
  rw [hf, isSMulRegular_iff_right_eq_zero_of_smul]
  exact forall_congr' fun _ => by tauto

open Filter in
private lemma avoid [Module.Finite R M] {x y : R} {I : Ideal R}
    (hi : I ≤ maximalIdeal R) (hyr : IsSMulRegular M y)
    (hy : y ∈ (Ideal.span {x} ⊔ I).radical) :
    ∃ z ∈ I, IsSMulRegular M (x + z) := by
  obtain ⟨t, ht⟩ := hy
  obtain ⟨_, ha, b, hb, e⟩ := Submodule.mem_sup.mp ht
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have he : ∀ᶠ m : ℕ in atTop, IsSMulRegular M (x + b ^ (m + 1)) := by
    simp_rw [regular_iff]
    rw [eventually_all_finite (associatedPrimes.finite ..)]
    intro p hp
    by_cases h : ∃ n : ℕ, x + b ^ (n + 1) ∈ p
    · obtain ⟨n, hn⟩ := h
      filter_upwards [eventually_gt_atTop n] with m hm he
      have hp' : p.IsPrime := hp.1
      have hu : IsUnit (1 - b ^ (m - n)) := by
        rw [← notMem_maximalIdeal]
        intro hu
        have huv := (maximalIdeal R).add_mem hu
          (Ideal.pow_mem_of_mem _ (hi hb) (m - n) (by omega))
        rw [sub_add_cancel] at huv
        exact Ideal.IsPrime.one_notMem inferInstance huv
      have hd : (1 - b ^ (m - n)) * b ^ (n + 1) ∈ p := by
        have u := p.sub_mem hn he
        rw [sub_mul, one_mul, ← pow_add, show m-n+(n + 1)=m + 1 by omega]
        rwa [add_sub_add_left_eq_sub] at u
      have bp := (p.unit_mul_mem_iff_mem hu).mp hd
      have xp := p.sub_mem hn bp
      rw [add_sub_cancel_right] at xp
      apply regular_iff.mp hyr p hp
      apply hp'.mem_of_pow_mem t
      rw [← e]
      exact p.add_mem (p.mul_mem_left _ xp) (hp'.mem_of_pow_mem _ bp)
    · exact Eventually.of_forall fun n hn => h ⟨n, hn⟩
  obtain ⟨m, hm⟩ := he.exists
  exact ⟨_, by rw [pow_succ]; exact I.mul_mem_left _ hb, hm⟩

variable [Module.Finite R M]

private theorem exchange (I : Ideal R) (him : I ≤ maximalIdeal R)
    (xs ys zs : List R) (he : Ideal.ofList (xs ++ zs) = I)
    (hy : ∀ y ∈ ys, y ∈ I.radical)
    (hr : IsWeaklyRegular M (ys ++ zs))
    (hl : xs.length ≤ ys.length) :
    IsWeaklyRegular M (xs ++ zs) := by
  have hyr : I.radical ≤ maximalIdeal R :=
    (Ideal.radical_mono him).trans (Ideal.IsPrime.radical inferInstance).le
  induction xs generalizing ys zs with
  | nil =>
      have hm : ∀ t ∈ ys ++ zs, t ∈ maximalIdeal R := by
        intro t ht
        rcases List.mem_append.mp ht with h | h
        · exact hyr (hy t h)
        · exact him (he ▸ Ideal.subset_span h)
      have h := isWeaklyRegular_of_perm_of_subset_maximalIdeal hr List.perm_append_comm hm
      exact ((isWeaklyRegular_append_iff ..).mp h).1
  | cons x xs ih =>
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        have hm : ∀ t ∈ (y :: ys) ++ zs, t ∈ maximalIdeal R := by
          intro t ht
          rcases List.mem_append.mp ht with h | h
          · exact hyr (hy t h)
          · apply him
            rw [← he]
            exact Ideal.subset_span (List.mem_append_right _ h)
        have hrlast : IsWeaklyRegular M ((ys ++ zs) ++ [y]) :=
          isWeaklyRegular_of_perm_of_subset_maximalIdeal hr
            (List.perm_append_comm (l₁ := [y]) (l₂ := ys ++ zs)) hm
        rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at hrlast
        rw [List.cons_append, Ideal.ofList_cons] at he
        have hxi : x ∈ I := (Ideal.span_singleton_le_iff_mem I).mp (le_sup_left.trans he.le)
        have hi : Ideal.ofList (xs ++ zs) ≤ I := le_sup_right.trans he.le
        obtain ⟨c, hc, hreg⟩ := avoid (x := x) (hi.trans him) hrlast.2
          (by rw [he]; exact hy _ List.mem_cons_self)
        have he' : Ideal.ofList (xs ++ (zs ++ [x + c])) = I := by
          rw [← List.append_assoc, Ideal.ofList_append, Ideal.ofList_singleton]
          refine le_antisymm (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr
            (I.add_mem hxi (hi hc)))) (he.ge.trans (sup_le ?_ le_sup_left))
          let J := Ideal.ofList (xs ++ zs) ⊔ Ideal.span {x + c}
          have hv : x + c ∈ J := (Ideal.span_singleton_le_iff_mem _).mp le_sup_right
          rw [Ideal.span_singleton_le_iff_mem]
          exact (J.add_mem_iff_left (show c ∈ J from Submodule.mem_sup_left hc)).mp hv
        have h := ih ys (zs ++ [x + c]) he' (fun z hz => hy _ (List.mem_cons_of_mem _ hz))
          (by
            rw [← List.append_assoc, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
            exact ⟨hrlast.1, hreg⟩)
          (by simpa using hl)
        rw [← List.append_assoc, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h
        apply isWeaklyRegular_of_perm_of_subset_maximalIdeal _
          (List.perm_append_comm (l₁ := xs ++ zs) (l₂ := [x]))
        · intro t ht
          apply him
          rcases List.mem_append.mp ht with h | h
          · exact hi (Ideal.subset_span h)
          · simpa [List.mem_singleton.mp h] using hxi
        rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff,
          isSMulRegular_iff_right_eq_zero_of_smul]
        refine ⟨h.1, fun z hz => h.2.right_eq_zero_of_smul ?_⟩
        rw [add_smul, hz, zero_add]
        induction z using Submodule.Quotient.induction_on with
        | _ z =>
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul hc Submodule.mem_top

/-- If the radical of a proper ideal generated by `xs` contains a regular sequence
of at least that length, `xs` itself is a regular sequence. -/
theorem weaklyRegular_of_subset_radical {xs ys : List R}
    (him : ∀ x ∈ xs, x ∈ maximalIdeal R)
    (hy : ∀ y ∈ ys, y ∈ (Ideal.ofList xs).radical)
    (hr : IsWeaklyRegular M ys) (hl : xs.length ≤ ys.length) :
    IsWeaklyRegular M xs := by
  have him' : Ideal.ofList xs ≤ maximalIdeal R :=
    Ideal.span_le.mpr fun _ hx => him _ hx
  simpa only [List.append_nil] using
    exchange _ him' xs ys [] (by simp) hy (by simpa) hl

end OAI.Algebra.Langlands.Miracle
