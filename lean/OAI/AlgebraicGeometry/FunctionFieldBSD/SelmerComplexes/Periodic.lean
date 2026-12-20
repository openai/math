module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Defs

/-!
# Coinvariants of periodic elements

Suppose `1 - φ^d` is surjective for every positive `d`. On passing
to the subgroup of periodic elements this may fail, but each cokernel
becomes uniquely divisible.
-/

@[expose] public noncomputable section

open Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

theorem coinv {X M : Type*} [AddCommGroup X] [AddCommGroup M]
    (f : X →+ X) (φ : M →+ M)
    (i : X →+ M) (hi : Injective i)
    (hr : ∀ y, La.Returns φ y ↔ ∃ x, i x = y)
    (he : Semiconj i f φ)
    (lang : ∀ d : ℕ, 0 < d → Surjective fun y => y - φ^[d] y)
    (n : ℕ) (hn : 0 < n) :
    Bijective fun x : X ⧸ (AddMonoidHom.id X - f).range => n • x := by
  let q := QuotientAddGroup.mk' (AddMonoidHom.id X - f).range
  have per (x : X) := (hr _).mpr ⟨x, rfl⟩
  have ker (x : X) : q x = 0 ↔ ∃ y, y - f y = x := QuotientAddGroup.eq_zero_iff x
  have surj : Surjective q := QuotientAddGroup.mk'_surjective _
  have tel (z : M) (d : ℕ) :
      ∑ j ∈ Finset.range n, φ^[j*d] (z - φ^[d] z) = z - φ^[n*d] z := by
    simpa only [Nat.add_mul, one_mul, iterate_add_apply, zero_mul, iterate_zero_apply,
      iterate_map_sub] using Finset.sum_range_sub' (fun j => φ^[j*d] z) n
  constructor
  · apply (injective_iff_map_eq_zero (n • AddMonoidHom.id _)).mpr
    intro a
    obtain ⟨x,rfl⟩ := surj a
    change n • q x = 0 → q x = 0
    rw [← map_nsmul, ker, ker]
    rintro ⟨y,hy⟩
    obtain ⟨d,hd,hx,hy'⟩ := (per x).both (per y)
    obtain ⟨z,hz : z - φ z = i x⟩ := lang 1 one_pos (i x)
    have a : φ (n • z - i y) = n • z - i y := by
      rw [map_sub, map_nsmul, sub_eq_sub_iff_sub_eq_sub, ← smul_sub, ← he,
        ← map_sub, ← neg_sub (z) (φ z), hz, smul_neg, ← map_nsmul, ← hy,
        ← map_neg, neg_sub]
    have b := iterate_fixed a d
    rw [iterate_map_sub, iterate_map_nsmul, hy', sub_left_inj] at b
    have c : φ (z - φ^[d] z) = z - φ^[d] z := by
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← iterate_succ_apply' φ, iterate_succ_apply,
        ← iterate_map_sub, ← neg_sub z (φ z), hz, iterate_map_neg, hx]
    have h := tel z d
    simp_rw [iterate_fixed c, Finset.sum_const, Finset.card_range, smul_sub, b, sub_self] at h
    obtain ⟨w,rfl⟩ := (hr z).mp ⟨n*d, by positivity, (sub_eq_zero.mp h.symm).symm⟩
    exact ⟨w, hi (by rwa [map_sub, he])⟩
  · intro a
    obtain ⟨x,rfl⟩ := surj a
    obtain ⟨d,hd,hx⟩ := per x
    obtain ⟨z,hz : z - φ^[n*d] z = i x⟩ := lang (n*d) (by positivity) (i x)
    have e : φ^[n*d] (z - φ^[d] z) = z - φ^[d] z := by
      rw [iterate_map_sub, sub_eq_sub_iff_sub_eq_sub, ← iterate_add_apply, add_comm (n*d),
        iterate_add_apply, ← iterate_map_sub, ← neg_sub z (φ^[n*d] z), hz, iterate_map_neg, hx]
    obtain ⟨y, hy⟩ := (hr _).mp ⟨n*d, by positivity, e⟩
    have val : ∑ j ∈ Finset.range n, f^[j*d] y = x := by
      apply hi
      simp_rw [map_sum, fun k => he.iterate_right k y, hy, tel, hz]
    have fix (k : ℕ) : q (f^[k] y) = q y := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [iterate_succ_apply', ← ih, eq_comm, ← sub_eq_zero, ← map_sub, ker]
        exact ⟨_,rfl⟩
    exact ⟨q y, by simp_rw [← val, map_sum, fix, Finset.sum_const, Finset.card_range]⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
