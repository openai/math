module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Cvx

/-!
# Simple masks and coverage

The exchange argument uses simple masks, with each clause a
single affine function. Every PL profile negative at zero can
be **exactly** covered on its positive part by finitely many
simple masks with smaller or equal profiles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

open OAI.NumberTheory.Transcendence.Tensor

/-- A mask with one affine function per clause. -/
structure SimpleMask where
  Y : Type
  [fintype : Fintype Y]
  head : Pair
  row : Y → Pair
  head_lt : ∀ y, head.b < (row y).b

attribute [instance] SimpleMask.fintype

namespace SimpleMask

variable (F : SimpleMask)

/-- The actual mask. -/
abbrev mask : Mask where
  Y := F.Y
  I := Unit
  J := fun _ => Empty
  row := F.row
  head := fun _ => F.head
  side := fun _ => Empty.elim
  head_lt := fun _ => F.head_lt
  side_lt := fun _ j => Empty.elim j

abbrev profile := F.mask.profile

lemma headProfile : F.mask.headProfile = F.head.pl :=
  finSup_const (ι := F.mask.I) F.head.pl

lemma sideProfile (y : F.Y) : F.mask.sideProfile y = (F.row y).pl :=
  le_antisymm
    (finSup_le (by
      rintro (_ | j)
      · exact le_rfl
      · exact Empty.elim j))
    (F.mask.row_le _)

lemma profile_zero : F.profile 0 = F.head.b := by
  rw [profile, Mask.profile_zero, headProfile, Pair.pl_apply, Pair.apply_zero]

lemma le_profile (P : Plane) (r : ℝ) :
    r ≤ F.profile P ↔ r ≤ F.head P ∧ ∀ y, r ≤ F.row y P := by
  rw [profile, Mask.profile, PL.finInf_apply, le_finInf_iff, Option.forall]
  change (r ≤ F.mask.headProfile P ∧ ∀ y, r ≤ F.mask.sideProfile y P) ↔ _
  simp [headProfile, sideProfile]

/-! ### Exact coverage -/

private lemma facets (f : PL) (hf : f.Cvx) :
    ∃ s : Finset Pair, (∀ a : s, ∀ P, a.val P ≤ f P) ∧ (∀ P, ∃ a : s, a.val P = f P) := by
  obtain ⟨s, hs, rfl⟩ := hf
  refine ⟨s, fun a => Finset.le_sup' Pair.pl a.prop, fun P => ?_⟩
  obtain ⟨a, ha, e⟩ := s.exists_mem_eq_sup' hs (fun a => a P)
  exact ⟨⟨a, ha⟩, by rw [PL.sup'_apply]; exact e.symm⟩

/-- Cover `f` from below, exactly on its positive part. -/
lemma cover (f : PL) (hf : f 0 < 0) :
    ∃ (ι : Type) (_ : Finite ι) (F : ι → SimpleMask),
      (∀ i, (F i).profile ≤ f) ∧
        ∀ P, 0 < f P → ∃ i, f P ≤ (F i).profile P := by
  obtain ⟨g, h, hg, hh, rfl⟩ := f.exists_cvx_sub
  simp only [PL.sub_apply] at *
  obtain ⟨s, hs, es⟩ := facets g hg
  obtain ⟨t, ht, et⟩ := facets h hh
  obtain ⟨b₀, hb₀⟩ := et 0
  -- Each piece a-h is a minimum of facets a-b.
  -- Use 2*(a-b₀) for the head tap. This ensures a strict intercept
  -- gap, while remaining above a-h wherever a-h is positive.
  let F (a : s) : SimpleMask := {
    Y := t
    row b := a.val - b.val
    head := (2 : ℝ) • (a.val - b₀.val)
    head_lt b := by
      rw [← Pair.apply_zero, ← Pair.apply_zero (a.val - _), Pair.smul_apply,
        Pair.sub_apply, Pair.sub_apply, hb₀]
      linarith only [hf, hs a 0, ht b 0]
  }
  refine ⟨s, inferInstance, F, fun a P => ?_, fun P hp => ?_⟩
  · obtain ⟨b, eb⟩ := et P
    apply le_trans (((F a).le_profile P _).mp le_rfl |>.2 b)
    change (a.val - b.val) P ≤ g P - h P
    rw [Pair.sub_apply, eb]
    exact sub_le_sub_right (hs a P) _
  · obtain ⟨a, ea⟩ := es P
    refine ⟨a, ((F a).le_profile P _).mpr ?_⟩
    dsimp only [F]
    simp only [Pair.smul_apply, Pair.sub_apply, ea]
    exact ⟨by linarith only [hp, ht b₀ P], fun b => sub_le_sub_left (ht b P) _⟩

end SimpleMask
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
