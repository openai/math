module

public import OAI.AlgebraicGeometry.Langlands.CFF.Place

/-! # Cutoff functions for a finite set of places -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]

namespace Place

variable {w : Place k F} {x y : F} {n : ℤ}

theorem has_sum {ι : Type*} (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, w.Has (f i) n) :
    w.Has (∑ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .inl rfl
  | @insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (hf _ (Finset.mem_insert_self ..)).add (ih fun j hj ↦ hf _ (Finset.mem_insert_of_mem hj))

theorem Has.smul (h : w.Has x n) (c : k) : w.Has (c • x) n := by
  simpa [Algebra.smul_def] using (w.has_ord (algebraMap k F c)).mul h

theorem coeff_eq_zero {c : k} (hx : x ≠ 0) (h : w.Has (c • x) (w.ord x + 1)) : c = 0 := by
  by_contra hc
  rw [Algebra.smul_def] at h
  have hc' := (map_ne_zero (algebraMap k F)).mpr hc
  have := h.le (mul_ne_zero hc' hx)
  rw [w.ord_mul hc' hx, w.ord_algebraMap] at this
  omega

theorem add_ne_stable (hx : x ≠ 0) (hy : w.Has y (w.ord x + 1)) :
    x + y ≠ 0 ∧ w.ord (x + y) = w.ord x := by
  have h : ¬w.Has (x + y) (w.ord x + 1) := by
    intro h
    have := (show w.Has x (w.ord x + 1) by simpa using h.sub hy).le hx
    omega
  have hlo := (w.has_ord x).add (hy.mono (show w.ord x ≤ _ by omega))
  rw [Has] at h hlo
  have hne : x + y ≠ 0 := fun e ↦ h (.inl e)
  have := hlo.resolve_left hne
  exact ⟨hne, by by_contra hn; exact h (.inr (by omega))⟩

theorem incomparable {v : Place k F} (h : w ≠ v) : ¬w.ring ≤ v.ring := by
  intro hle
  have hv : 0 < v.ord v.param := by simp
  have prop (f : F) (hf : f ≠ 0) : v.ord f = w.ord f * v.ord w.param := by
    let g := f / (w.param : F) ^ w.ord f
    have ww : w.ord g = 0 := by
      simp [g, w.ord_div hf (zpow_ne_zero _ w.coe_param_ne_zero)]
    have vv : v.ord g = 0 := by
      apply le_antisymm _ (v.ord_nonneg (hle (w.mem.mpr ww.ge)))
      have hh : g⁻¹ ∈ w.ring := by simp [w.mem, ww]
      simpa using v.ord_nonneg (hle hh)
    rw [show g = _ from rfl, v.ord_div hf (zpow_ne_zero _ w.coe_param_ne_zero), v.ord_zpow,
      sub_eq_zero] at vv
    exact vv
  have vp : 0 < v.ord w.param :=
    (v.ord_nonneg (hle w.param.property)).lt_of_ne (fun he ↦ by
      rw [prop _ v.coe_param_ne_zero, ← he, mul_zero] at hv
      exact hv.false)
  refine h (Place.ext (hle.antisymm ?_))
  intro f hf
  obtain rfl | hne := eq_or_ne f 0
  · exact zero_mem _
  exact w.mem.mpr (nonneg_of_mul_nonneg_left ((prop _ hne) ▸ v.ord_nonneg hf) vp)

end Place

open Place Filter

variable {S : Set (Place k F)} {w : Place k F} {t : F}

/-- Improve one place, preserve all previous bounds. -/
private theorem cut (hs : S.Finite) (ht : ∀ u ∈ S, 0 < u.ord t)
    (hw : w ∈ S) {v} (hv : v ∈ S) (hne : w ≠ v) (target : ℤ) :
    ∃ e : F, e ≠ 0 ∧ w.ord e = 0 ∧ target ≤ v.ord e ∧ ∀ u ∈ S, 0 ≤ u.ord e := by
  by_cases ht' : t = 0
  · have := ht w hw; simp [ht'] at this
  have hnot := incomparable hne
  change ¬ ∀ ⦃x : F⦄, _ at hnot
  push Not at hnot
  obtain ⟨x, hx, hx'⟩ := hnot
  rw [w.mem] at hx
  rw [v.mem, not_le] at hx'
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx'
  obtain ⟨C, hC⟩ := (hs.image (fun u ↦ u.ord t)).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max target 0 + C)
  let y := t * x ^ N
  let a := 1 + y
  have hy (u : Place k F) : u.ord y = u.ord t + N * u.ord x := by
    rw [show y = _ from rfl, u.ord_mul ht' (pow_ne_zero _ hx0), u.ord_pow]
  have good (u) (hu : u ∈ S) (h : 0 ≤ u.ord x) : a ≠ 0 ∧ u.ord a = 0 := by
    have : 0 < u.ord y := (hy u).symm ▸ add_pos_of_pos_of_nonneg (ht _ hu) (by positivity)
    simpa using (add_ne_stable (w := u) (y := y) one_ne_zero (.inr (by rw [u.ord_one]; omega)))
  have bad (u) (hu : u ∈ S) (h : u.ord x < 0) : max target 0 < -u.ord a := by
    have hh := hC (mem_image_of_mem _ hu)
    have hi : (N : ℤ) * u.ord x ≤ N * (-1) := by gcongr; omega
    have lo : max target 0 < - u.ord y := by rw [hy]; omega
    rw [show a = y + 1 from add_comm .., (add_ne_stable (w := u) (x := y)
      (mul_ne_zero ht' (pow_ne_zero _ hx0)) (y := 1) (.inr (by rw [u.ord_one]; omega))).2]
    exact lo
  refine ⟨a⁻¹, inv_ne_zero (good w hw hx).1, by simp [(good w hw hx).2],
    by rw [v.ord_inv]; have := bad v hv hx'; omega, ?_⟩
  intro u hu
  rcases lt_or_ge (u.ord x) 0 with h | h
  · rw [u.ord_inv]; have := bad u hu h; omega
  · simp [(good u hu h).2]

theorem interpolate (hs : S.Finite) (ht : ∀ u ∈ S, 0 < u.ord t)
    (hw : w ∈ S) (n : ℤ) :
    ∃ x : F, x ≠ 0 ∧ w.ord x = n ∧ ∀ v ∈ S, w ≠ v → v.ord t ≤ v.ord x := by
  suffices ∀ T ⊆ S, w ∉ T →
      ∃ x : F, x ≠ 0 ∧ w.ord x = n ∧ ∀ v ∈ T, v.ord t ≤ v.ord x by
    obtain ⟨x, hx, he, h⟩ := this (S \ {w}) sdiff_subset (by simp)
    exact ⟨x, hx, he, fun v hv hn ↦ h v ⟨hv, Ne.symm hn⟩⟩
  intro T hT hw'
  induction T, hs.subset hT using Finite.induction_on with
  | empty =>
    exact ⟨w.param ^ n, zpow_ne_zero _ w.coe_param_ne_zero, by simp, by simp⟩
  | @insert v T _ _ ih =>
    rw [insert_subset_iff] at hT
    simp only [mem_insert_iff, not_or] at hw'
    obtain ⟨x, hx, he, h⟩ := ih hT.2 hw'.2
    obtain ⟨e, he', hw, hv, hg⟩ := cut hs ht hw hT.1 hw'.1 (v.ord t - v.ord x)
    exact ⟨x * e, mul_ne_zero hx he', by rw [w.ord_mul hx he']; omega,
      by rintro u (rfl | hu) <;> rw [ord_mul _ hx he']; · omega
         exact le_add_of_le_of_nonneg (h _ hu) (hg _ (hT.2 hu))⟩

theorem fiber_bound (S : Finset (Place k F)) (ht : Transcendental k t)
    (hs : ∀ w ∈ S, 0 < w.ord t) :
    ∑ w ∈ S, (w.ord t).toNat ≤ Module.finrank k⟮t⟯ F := by
  classical
  let R := ⨅ w ∈ S, w.ring
  have mt {x : F} : x ∈ R ↔ ∀ w ∈ S, 0 ≤ w.ord x := by simp [R, Algebra.mem_iInf, Place.mem]
  let T : R := ⟨t, mt.mpr fun _ hw ↦ (hs _ hw).le⟩
  let ι := Σ w : S, Fin (w.val.ord t).toNat
  choose x hx he ho using fun i : ι ↦ interpolate S.finite_toSet hs i.1.property i.2
  have mx (i : ι) : x i ∈ R := mt.mpr (by
    intro v hv
    obtain rfl | h := eq_or_ne i.1.val v
    · rw [he]; omega
    · exact (hs v hv).le.trans (ho i v hv h))
  have li : LinearIndependent k⟮t⟯ x := by
    apply width R T (show t ≠ 0 by rintro rfl; exact ht isAlgebraic_zero) (fun i ↦ ⟨x i, mx i⟩)
    intro s c hc
    obtain ⟨d, hd⟩ := hc
    have hd' : ∑ i ∈ s, c i • x i = t * d := by simpa [T] using congrArg R.val hd
    suffices ∀ (w : S) (n : Fin (w.val.ord t).toNat), ⟨w, n⟩ ∈ s → c ⟨w, n⟩ = 0 by
      rintro ⟨w, n⟩; exact this w n
    intro w n
    induction n using WellFoundedLT.induction with
    | ind n ih =>
      intro hin
      rw [← Finset.add_sum_erase _ _ hin] at hd'
      apply coeff_eq_zero (w := w.val) (hx ⟨w, n⟩)
      rw [he ⟨w, n⟩, eq_sub_of_add_eq hd']
      apply Has.sub
      · apply Has.mono ((w.val.has_ord t).mul (.inr (mt.mp d.property w w.property)))
        change (n.val : ℤ) + 1 ≤ _
        omega
      · apply has_sum
        rintro ⟨v, m⟩ hm
        obtain rfl | hne := eq_or_ne w v
        · obtain hne := (Finset.mem_erase.mp hm).1
          rcases lt_trichotomy m n with h | rfl | h
          · rw [ih m h (Finset.mem_erase.mp hm).2, zero_smul]
            exact .inl rfl
          · contradiction
          · exact Has.smul (.inr (by rw [he ⟨w, m⟩]; exact_mod_cast (show n.val + 1 ≤ m.val from h))) _
        · exact Has.smul (.inr (le_trans (by change (n.val : ℤ) + 1 ≤ _; omega)
            (ho ⟨v, m⟩ w w.property (fun h ↦ hne (Subtype.ext h.symm))))) _
  have := finite_gen ht
  rw [← Finset.sum_attach]
  simpa [ι, Fintype.card_sigma] using li.fintype_card_le_finrank

end OAI.AlgebraicGeometry.Langlands.CFF
