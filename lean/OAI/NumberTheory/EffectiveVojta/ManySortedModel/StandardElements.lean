module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Arithmetic
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Translation

/-!
# Standard elements of a generic model

Every limited internal integer is standard. Every real number is the
standard part of a limited internal real number.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

variable (C : Type u)

/-- Integer version of `exists_natCast_of_limited`. -/
def exists_intCast_of_limited : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] {x : M.Z}, Limited (M.ofInt x : M.R) → ∃ z : ℤ, x = z := by
  at_generic M =>
    intro _ x hx
    have h : ∃ y : M.N, x = M.ofNat y ∨ x = -M.ofNat y := by
      transfer
      exact fun _ x => ⟨_, Int.natAbs_eq x⟩
    obtain ⟨y, e⟩ := h
    have hy : Limited (M.ofNat y : M.R) := by
      rcases e with rfl | rfl
      · rwa [ofInt_ofNat] at hx
      · rw [ofInt_neg, ofInt_ofNat] at hx
        exact neg_neg (M.ofNat y : M.R) ▸ hx.neg
    obtain ⟨n, rfl⟩ := M.exists_natCast_of_limited hy
    rw [ofNat_natCast] at e
    rcases e with h | h
    · exact ⟨n, by rwa [Int.cast_natCast]⟩
    · exact ⟨-n, by rwa [Int.cast_neg, Int.cast_natCast]⟩

/-- Realizing the cut defined by each real number. -/
def exists_st : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] (r : ℝ), ∃ x : M.R, Limited x ∧ st x = r := by
  at_generic M =>
    have := here% (saturated C)
    have internal : ∀ a b : M.R, M.Internal fun x => a ≤ x ∧ x ≤ b := by
      transfer
      exact fun _ a b => ⟨fun x => a ≤ x ∧ x ≤ b, fun _ => Iff.rfl⟩
    intro _ r
    let ι := {p : ℚ × ℚ // (p.1 : ℝ) ≤ r ∧ r ≤ p.2}
    let mem (i : ι) (x : M.R) := i.val.1 ≤ x ∧ x ≤ i.val.2
    have fin (s : Finset ι) : ∃ x, ∀ i ∈ s, mem i x := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨0, by simp⟩
      obtain ⟨t, _, ht⟩ := s.exists_max_image (fun i => i.val.1) hs
      exact ⟨_, fun i hi => ⟨Rat.cast_le.mpr (ht i hi),
        Rat.cast_le.mpr (Rat.cast_le.mp (t.property.1.trans i.property.2))⟩⟩
    obtain ⟨x, hx⟩ := M.saturate mem (fun i => internal _ _) fin
    obtain ⟨a, ha⟩ := exists_rat_lt r
    obtain ⟨b, hb⟩ := exists_rat_gt r
    obtain ⟨hax, hxb⟩ := hx ⟨(a, b), ha.le, hb.le⟩
    have h : Limited x := Limited.of_le_of_le (.ratCast a) (.ratCast b) hax hxb
    refine ⟨x, h, ?_⟩
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
      have hxq : x ≤ q := (hx ⟨(a, q), ha.le, hq.le⟩).2
      exact hxq.not_gt ((Limited.ratCast q).lt h (by rwa [st_ratCast]))
    · by_contra! hlt
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
      have hqx : (q : M.R) ≤ x := (hx ⟨(q, b), hq'.le, hb.le⟩).1
      exact hqx.not_gt (h.lt (.ratCast q) (by rwa [st_ratCast]))

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
