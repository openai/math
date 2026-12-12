module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.SimpleMask
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Affine

/-!
# From tag coverage to eligible simple masks

For the tag pressure inequality we want masks eligible for a specific
lowering `n * β`. We advance the construction of those masks out of the
coverage witnesses `LocalData.TagCover`, over a system that has the
minus profiles available. Their profiles will be
* high enough to give access to the plus profiles via reads, and
* low enough that lowering makes them free (under an existing read).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Pressure.Exchange

variable {R K L X : Type} [CommRing R] [Field K]

/-- Eligibility for the tag pressure inequality. -/
structure Bose.Eligible (T : Bose R L X) (p : ℕ) (z : Signal R L X)
    (F : SimpleMask) (n : ℕ) : Prop where
  read : T.Read z 0
  neg : F.head.b < 0
  small : n ≤ p
  gap : ∃ (l : PL) (δ : ℝ), T.Tag p n z l ∧ 0 < δ ∧ ∀ P, F.profile P + δ ≤ l P

namespace LocalData

variable {p : ℕ}

/-- The mask lowered according to its tag. -/
abbrev lower (D : LocalData R K p) (F : SimpleMask) (n : ℕ) : Mask :=
  F.mask.shift (-(n * D.beta))

lemma lower_profile (D : LocalData R K p) (F : SimpleMask) (n : ℕ) (P) :
    (D.lower F n).profile P = F.profile P - n * D.beta :=
  (F.mask.shift_profile_apply _ _).trans (sub_eq_add_neg ..).symm

variable {D : LocalData R K p} {T : Bose R L X} {z : Signal R L X}

/-- The covering family for a signal. -/
lemma TagCover.exists_eligible {f g : PL} (hf : D.TagCover T z f g)
    (hz : T.Read z 0) (hf0 : f 0 < 0) :
    ∃ (ι : Type) (_ : Finite ι) (F : ι → SimpleMask) (n : ι → ℕ),
      (∀ i, T.Eligible p z (F i) (n i)) ∧
      (∀ i, (D.lower (F i) (n i)).profile ≤ 0 ⊔ g) ∧
      ∀ P, max 0 (g P) < f P → ∃ i, f P ≤ (F i).profile P := by
  obtain ⟨α, _, n, l, δ, hcert, hcover⟩ := hf
  let q a := f ⊓ (l a - .const (δ a)) ⊓ ((0 ⊔ g) + .const (n a * D.beta))
  have hq (a) (P) : q a P = min (min (f P) (l a P - δ a)) (max 0 (g P) + n a * D.beta) := rfl
  have hq0 (a) : q a 0 < 0 := by simp [hq, hf0]
  choose β hβ F hle hhit using fun a => SimpleMask.cover (q a) (hq0 a)
  refine ⟨Σ a, β a, inferInstance, fun i => F i.1 i.2, fun i => n i.1, ?_, ?_, ?_⟩
  · rintro ⟨a, j⟩
    obtain ⟨hs, hl, hδ⟩ := hcert a
    refine ⟨hz, ?_, hs, _, _, hl, hδ, fun P => ?_⟩
    · rw [← SimpleMask.profile_zero]
      exact (hle a j 0).trans_lt (hq0 a)
    · rw [← le_sub_iff_add_le]
      exact (hle a j P).trans (le_trans (min_le_left ..) (min_le_right ..))
  · rintro ⟨a, j⟩ P
    rw [lower_profile, sub_le_iff_le_add]
    exact (hle a j P).trans (min_le_right ..)
  · intro P hp
    obtain ⟨a, hg, hl⟩ := hcover P hp
    have h : f P ≤ q a P := le_min (le_min le_rfl (le_sub_iff_add_le.mpr hl)) hg
    obtain ⟨j, hj⟩ := hhit a P ((max_lt_iff.mp hp).1.trans_le h)
    exact ⟨⟨a, j⟩, h.trans hj⟩

end LocalData

lemma Bose.Eligible.lower_neg {p : ℕ} [Fact p.Prime] {T : Bose R L X}
    {z : Signal R L X} {F : SimpleMask} {n} (he : T.Eligible p z F n)
    (D : LocalData R K p) :
    (D.lower F n).profile 0 < 0 := by
  rw [LocalData.lower_profile, F.profile_zero]
  exact sub_neg.mpr (he.neg.trans_le (mul_nonneg (Nat.cast_nonneg _) D.beta_pos.le))

end OAI.NumberTheory.ExtendedRiemannHypothesis
