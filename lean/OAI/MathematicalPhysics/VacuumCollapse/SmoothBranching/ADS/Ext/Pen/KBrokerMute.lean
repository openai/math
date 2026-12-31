module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KBrokerCore

/-!
# Minimal degrees and muted pens

`billHead` pictures solo markers as one marker spent with the two solo waves,
even if muted. As a lower bound this is true, but such a bill wouldn't
actually settle in a muted batch: both markers are needed.

`singleHead` includes both in the muted case. It is still irreducible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

@[expose] public section

noncomputable section

variable {k : ℕ} {σ : Type*} (stamp : Coin k → σ)

/-- A solo head with both markers. -/
def muteHead (b : Fin k) : MI σ :=
  soloHead stamp b false + MI.basis (stamp (.drive b true))

/-- A leading degree to probe for a signed marker. -/
def singleHead (b : Bool × Fin k) (neg : Bool) : MI σ :=
  match b with
  | (false, i) => txnHead stamp i neg
  | (true, i) => if muted (true, i) then muteHead stamp i else soloHead stamp i neg

theorem muteHead_off (b : Fin k) {x} (h : x ∉ Set.range stamp) :
    muteHead stamp b x = 0 := by
  have h' (c) : x ≠ stamp c := fun he => h ⟨c, he.symm⟩
  simp [muteHead, soloHead_off _ _ _ h, MI.basis_ne (h' _)]

theorem singleHead_off (b : Bool × Fin k) (neg : Bool) {x} (h : x ∉ Set.range stamp) :
    singleHead stamp b neg x = 0 := by
  rcases b with ⟨_ | _, b⟩
  · exact txnHead_off _ _ _ h
  · rw [singleHead]
    split
    · exact muteHead_off _ _ h
    · exact soloHead_off _ _ _ h

theorem weight_muteHead [Finite σ] {R : Type*} [AddCommMonoid R] (w : σ → R) (b : Fin k) :
    MI.weight w (muteHead stamp b) =
    w (stamp (.solo b false)) + w (stamp (.solo b true)) + w (stamp (.drive b false)) +
      w (stamp (.drive b true)) := by
  simp [muteHead, weight_soloHead]

theorem size_muteHead [Finite σ] (b : Fin k) : MI.size (muteHead stamp b) = 4 := by
  simp [muteHead, size_soloHead]

theorem singleHead_same {b : Bool × Fin k} {neg s : Bool}
    (h : neg = s ∨ muted b = true) : singleHead stamp b neg = singleHead stamp b s := by
  rcases h with (rfl | h)
  · rfl
  rcases b with ⟨_ | _, b⟩
  · cases h
  · simp [singleHead, h]

variable {stamp}

section
variable (hs : Function.Injective stamp)
include hs

theorem muteHead_stamp (b : Fin k) (c : Coin k) :
    muteHead stamp b (stamp c) = if c.batch = (true, b) then 1 else 0 := by
  rw [muteHead, Pi.add_apply, soloHead_stamp hs]
  cases c with
  | drive j neg => cases neg <;> simp [Coin.batch, Coin.neg, Coin.Wave, MI.basis, hs.eq_iff]
  | _ => simp [Coin.batch, MI.basis, hs.eq_iff, Coin.Wave]

theorem muteHead_settled (b : Fin k) : Settled (muteHead stamp b ∘ stamp) where
  txn a := by constructor <;> simp [muteHead_stamp hs, Coin.batch]
  solo a := by constructor <;> simp [muteHead_stamp hs, Coin.batch]

theorem singleHead_settled (b : Bool × Fin k) (neg : Bool) :
    Settled (singleHead stamp b neg ∘ stamp) := by
  rcases b with ⟨_ | _, b⟩
  · exact settled_txnHead hs _ _
  · rw [singleHead]
    split
    · exact muteHead_settled hs _
    · exact settled_soloHead hs _ _ ‹_›

theorem singleHead_apply (b : Bool × Fin k) (neg : Bool) (c : Coin k) :
    singleHead stamp b neg (stamp c) =
    if c.batch = b ∧ (c.neg = neg ∨ muted b = true ∨ (b.1 = true ∧ c.Wave = true))
      then 1 else 0 := by
  rcases b with ⟨_ | _, b⟩
  · simp [singleHead, txnHead_stamp hs, muted]
  · cases hm : muted (true, b) <;>
      simp [singleHead, soloHead_stamp hs, muteHead_stamp hs, hm, or_comm]

theorem singleHead_marker (b b' : Bool × Fin k) (neg s : Bool) :
    singleHead stamp b neg (stamp (.marker b' s)) =
    if b' = b ∧ (s = neg ∨ muted b = true) then 1 else 0 := by
  rcases b' with ⟨_ | _, b'⟩ <;>
    simp [singleHead_apply hs, Coin.marker, Coin.batch, Coin.neg, Coin.Wave]

theorem singleHead_ne_zero (b : Bool × Fin k) (neg : Bool) : singleHead stamp b neg ≠ 0 := by
  intro h
  simpa [singleHead_marker hs] using congrFun h (stamp (.marker b neg))

theorem singleHead_le_iff {b b' : Bool × Fin k} {neg s : Bool} :
    singleHead stamp b neg ≤ singleHead stamp b' s ↔ b = b' ∧ (neg = s ∨ muted b = true) := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, e⟩; exact (singleHead_same stamp e).le⟩
  have hm : b = b' ∧ (neg = s ∨ muted b' = true) := by
    by_contra hn
    simpa [singleHead_marker hs, hn] using h (stamp (.marker b neg))
  exact ⟨hm.1, hm.1.symm ▸ hm.2⟩

theorem singleHead_eq_iff {b b' : Bool × Fin k} {neg s : Bool} :
    singleHead stamp b neg = singleHead stamp b' s ↔ b = b' ∧ (neg = s ∨ muted b = true) :=
  ⟨fun h => (singleHead_le_iff hs).mp h.le, by rintro ⟨rfl, e⟩; exact singleHead_same stamp e⟩

end

variable {b : Fin k}

section
variable {d : MI σ} (h : Settled (d ∘ stamp)) (hs : Function.Injective stamp)
include h hs

theorem Settled.muteHead_le (hm : muted (true, b) = true) {neg}
    (hn : d (stamp (.solo b neg)) ≠ 0) :
    muteHead stamp b ≤ d := by
  have hw (s) : 1 ≤ d (stamp (.solo b s)) := by
    have he := (h.solo b).balanced
    simp only [Function.comp_apply] at he
    cases neg <;> cases s <;> omega
  intro x
  by_cases hx : x ∈ Set.range stamp
  · obtain ⟨c, rfl⟩ := hx
    rw [muteHead_stamp hs]
    split
    case isFalse => exact Nat.zero_le _
    rename_i hc
    cases c with
    | solo a s => cases hc; exact hw s
    | drive a s => cases hc; exact (hw s).trans ((h.solo _).muted hm s).ge
    | _ => cases hc
  · rw [muteHead_off _ _ hx]
    exact Nat.zero_le _

/-- A marker used at a settled degree (with at most two markers of
that batch) gives the head of that polarity as a lower bound. -/
theorem Settled.singleHead_le_of_two {a : Bool × Fin k} {neg}
    (hm : d (stamp (.marker a neg)) ≠ 0)
    (hc : d (stamp (.marker a false)) + d (stamp (.marker a true)) ≤ 2) :
    singleHead stamp a neg ≤ d := by
  rcases a with ⟨_ | _, a⟩
  · exact h.txnHead_le_of_two hs hm hc
  · rw [singleHead]
    split
    · rename_i hmut
      exact h.muteHead_le hs hmut (ne_of_gt
        (lt_of_lt_of_le (Nat.pos_of_ne_zero hm) ((h.solo _).tends neg)))
    · exact h.soloHead_le hs hm

end

variable {i j : MI σ} (hs : Function.Injective stamp)
  (hi : Settled (i ∘ stamp)) (hj : Settled (j ∘ stamp))
include hs hi hj

theorem muteHead_irred (h : i + j = muteHead stamp b) : i = 0 ∨ j = 0 := by
  have free {d : MI σ} (hd : Settled (d ∘ stamp)) (hle : d ≤ muteHead stamp b)
      (he : d (stamp (.solo b false)) = 0) : d = 0 := by
    have hw (s) : d (stamp (.solo b s)) = 0 := by
      cases s; exact he; exact (hd.solo b).balanced.symm.trans he
    funext x
    change d x = 0
    have := hle x
    by_cases hx : x ∈ Set.range stamp
    · obtain ⟨c, rfl⟩ := hx
      rw [muteHead_stamp hs] at this
      split at this
      case isFalse => exact Nat.eq_zero_of_le_zero this
      rename_i hc
      cases c with
      | solo a s => cases hc; exact hw _
      | drive a s =>
        cases hc
        exact Nat.eq_zero_of_le_zero (((hd.solo _).tends s).trans (hw _).le)
      | _ => cases hc
    · simpa [muteHead_off _ _ hx] using this
  have := congrFun h (stamp (.solo b false))
  simp [muteHead_stamp hs, Coin.batch] at this
  apply Or.imp (free hi (by rw [← h]; exact le_self_add)) (free hj (by rw [← h]; exact le_add_self))
  omega

theorem singleHead_irred {a : Bool × Fin k} {neg} (h : i + j = singleHead stamp a neg) :
    i = 0 ∨ j = 0 := by
  rcases a with ⟨_ | _, a⟩
  · exact hi.decomp hj hs (a := (false, a)) h
  · rw [singleHead] at h
    split at h
    · exact muteHead_irred hs hi hj h
    · exact hi.decomp hj hs (a := (true, a)) h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
