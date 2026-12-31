module

public import OAI.AlgebraicGeometry.Langlands.CFF.Twist
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Int.Interval

/-! # Finite orbit divisors -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]

/-- Transport of places by a field automorphism preserving constants. -/
theorem pull_places (σ : F ≃+* F)
    (h : ∀ a : k, ∃ b : k, σ (algebraMap k F a) = algebraMap k F b) :
    ∃ φ : Place k F → Place k F, ∀ w x, w.ord (σ x) = (φ w).ord x := by
  suffices ∀ w : Place k F, ∃ v : Place k F, ∀ x, w.ord (σ x) = v.ord x from
    Classical.skolem.mp this
  intro w
  let R : Subalgebra k F :=
    { w.ring.toSubring.comap σ.toRingHom with
      algebraMap_mem' := by
        intro a
        change σ _ ∈ w.ring
        obtain ⟨b, hb⟩ := h a
        rw [hb]; exact w.ring.algebraMap_mem b }
  let v : Place k F :=
    { ring := R
      proper := by
        intro hr
        apply w.proper
        apply top_unique
        intro x _
        obtain ⟨x, rfl⟩ := σ.surjective x
        change x ∈ R
        rw [hr]; trivial
      valuation := by
        intro x
        change σ x ∈ w.ring ∨ σ x⁻¹ ∈ w.ring
        rw [map_inv₀]
        exact w.valuation _ }
  let e := w.ord (σ v.param)
  have he : 0 ≤ e := w.ord_nonneg v.param.property
  have prop (x) : w.ord (σ x) = v.ord x * e := by
    obtain rfl | hx := eq_or_ne x 0
    · simp
    let u := x / (v.param : F) ^ v.ord x
    have hv : v.ord u = 0 := by simp [u, v.ord_div hx (zpow_ne_zero _ v.coe_param_ne_zero)]
    have hw : w.ord (σ u) = 0 := by
      have h : 0 ≤ w.ord (σ u) := w.ord_nonneg (v.mem.mpr hv.ge)
      have h' : 0 ≤ w.ord (σ u⁻¹) := w.ord_nonneg (v.mem.mpr (by simp [hv]))
      rw [map_inv₀, w.ord_inv] at h'; omega
    have hp := (map_ne_zero σ).mpr v.coe_param_ne_zero
    unfold u at hw
    rw [map_div₀, map_zpow₀, w.ord_div ((map_ne_zero σ).mpr hx) (zpow_ne_zero _ hp),
      w.ord_zpow] at hw
    exact sub_eq_zero.mp hw
  obtain ⟨x, hx⟩ := σ.surjective w.param
  have hp := prop x
  rw [hx, w.ord_param] at hp
  have hu : IsUnit e := isUnit_iff_exists_inv'.mpr ⟨_, hp.symm⟩
  have he' : e = 1 := by rcases Int.isUnit_iff.mp hu with _|_ <;> omega
  exact ⟨v, fun y ↦ by rw [prop y, he', mul_one]⟩

open Polynomial in
/-- For an action semilinear over a Frobenius power on a separating piece (in fact
any rational subfield suffices), there are finitely many places of each period. -/
theorem finite_periodic
    {q : ℕ} (hq : 1 < q) {t : F} (ht : ∀ a, t ≠ algebraMap k F a)
    (φ : Place k F → Place k F)
    (h : ∀ (w : Place k F) a, w.ord (t - algebraMap k F (a ^ q)) = (φ w).ord (t - algebraMap k F a))
    (n : ℕ) (hn : 0 < n) :
    {w | φ^[n] w = w}.Finite := by
  have e (m : ℕ) (w : Place k F) (a) :
      w.ord (t - algebraMap k F (a ^ q ^ m)) = (φ^[m] w).ord (t - algebraMap k F a) := by
    induction m generalizing w with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, h, ih, Function.iterate_succ_apply]
  let p : k[X] := X ^ (q ^ n) - X
  have hp : p ≠ 0 := by
    intro h'
    have hh := congrArg natDegree (sub_eq_zero.mp h')
    simp at hh
    omega
  apply ((finite_zeros k t⁻¹).union
    ((p.rootSet_finite k).biUnion fun a _ ↦ finite_zeros k (t - algebraMap k F a))).subset
  intro w (hw : φ^[n] w = w)
  rcases lt_or_ge (w.ord t) 0 with htw | htw
  · left; simpa
  right
  let T : w.ring := ⟨t, w.mem.mpr htw⟩
  let a := w.residue T
  have ha : 1 ≤ w.ord (t - algebraMap k F a) :=
    ((w.residue_eq T a).mp rfl).le (sub_ne_zero.mpr (ht _))
  have he : a = a ^ q ^ n := (w.residue_eq T _).mpr (.inr (by change 1 ≤ w.ord (t - _); rwa [e, hw]))
  have hr : a ∈ p.rootSet k := by
    rw [mem_rootSet_of_ne hp]
    simp [p, ← he]
  exact mem_biUnion hr (by show 0 < w.ord _; omega)

omit [Curve k F] [IsAlgClosed k] in
theorem finite_invariant
    {φ : Place k F → Place k F}
    (hi : Function.Injective φ)
    (hf : ∀ n, 0 < n → {w | φ^[n] w = w}.Finite)
    (M : ℕ) :
    {D : Divisor k F | 0 ≤ D ∧ deg D ≤ M ∧ ∀ w, D (φ w) = D w}.Finite := by
  classical
  let s := ⋃ n ∈ Icc 1 M, {w | φ^[n] w = w}
  have hs : s.Finite := (finite_Icc ..).biUnion (fun n hn ↦ hf n hn.1)
  let B := ∑ w ∈ hs.toFinset, Finsupp.single w (M : ℤ)
  apply (finite_Icc 0 B).subset
  rintro D ⟨hD, hd, he⟩
  have hcard : D.support.card ≤ M := by
    have : (D.support.card : ℤ) ≤ deg D := calc
      _ = ∑ _ ∈ D.support, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun w hw ↦ by
        change 1 ≤ D w
        exact (show 0 ≤ D w from hD w).lt_of_ne (Finsupp.mem_support_iff.mp hw).symm
    omega
  refine ⟨hD, fun w ↦ ?_⟩
  have hB : B w = if w ∈ s then (M : ℤ) else (0 : ℤ) := by
    simp [B, Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hz : D w = 0
  · rw [hz, hB]; split <;> omega
  have hem (n) : D (φ^[n] w) = D w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', he, ih]
  have hs' : w ∈ s := by
    suffices ∃ i j, i < j ∧ j ≤ M ∧ φ^[i] w = φ^[j] w by
      obtain ⟨i, j, hl, hj, e⟩ := this
      rw [show j = i + (j - i) by omega, Function.iterate_add_apply] at e
      exact mem_biUnion (show j - i ∈ Icc 1 M from ⟨by omega, by omega⟩)
        ((hi.iterate i) e.symm)
    have map : MapsTo (fun i ↦ φ^[i] w) (Finset.range (M + 1)) D.support :=
      fun i _ ↦ Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by rwa [hem]))
    obtain ⟨i, hi', j, hj, hn, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by rw [Finset.card_range]; omega) map
    rw [Finset.mem_range] at hi' hj
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨i, j, h, by omega, e⟩
    · exact ⟨j, i, h, by omega, e.symm⟩
  rw [hB, ite_eq_left hs']
  exact (le_deg hD w).trans hd

end OAI.AlgebraicGeometry.Langlands.CFF
