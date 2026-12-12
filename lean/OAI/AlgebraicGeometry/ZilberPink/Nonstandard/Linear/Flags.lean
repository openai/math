module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Filtration
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Rank
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# External flags, frames, and height
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

open OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems.FormalFlags

variable (K : Type) [Field K]
open FlagInterpolation

lemma asFlt_push : ∀ᵂ M, ∀ [HasField M K] (I J : Type)
    [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J) (F : iFlt K J),
    push (asMat K I J A) (asFlt K J F) = asFlt K I ✧(push A F) := by
  eventually M =>
  intro _ I J _ _ _ _ A F
  change ModuleFlag.map _ _ = _
  funext p
  lin_transfer
  rfl

lemma asFlt_pull : ∀ᵂ M, ∀ [HasField M K] (I J : Type)
    [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J) (G : iFlt K I),
    pull (asMat K I J A) (asFlt K I G) = asFlt K J ✧(pull A G) := by
  eventually M =>
  intro _ I J _ _ _ _ A G
  change ModuleFlag.comap _ _ = _
  funext p
  lin_transfer
  rfl

lemma asFlt_pairTape : ∀ᵂ M, ∀ [IndexWorld M] [HasField M K] (I J : Type)
    [FrameIx I] [FrameIx J] [Finite I] [Finite J]
    (F : iFlt K I) (G : iFlt K J),
    pairTape (asFlt K I F) (asFlt K J G) =
      asFlt K (I ⊕ J) ✧(pairTape F G) := by
  eventually M =>
  intro _ _ I J _ _ _ _ F G
  change ModuleFlag.plus _ _ = _
  funext p
  lin_transfer
  rfl

lin_rule asFlt_push, asFlt_pull, asFlt_pairTape

lemma asFlt_maps : ∀ᵂ M, ∀ [HasField M K] (I J : Type)
    [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J) (F : iFlt K J) (G : iFlt K I),
    ☆(Maps F G A) → Maps (asFlt K J F) (asFlt K I G) (asMat K I J A) := by
  eventually M =>
  intro _ I J _ _ _ _ A F G h
  rw [← le_pull, ‡(asFlt_pull K)]
  apply ‡(asFlt_mono K)
  transfer [h]
  exact le_pull.mpr h

lemma asFlt_reflectsMaps : ∀ᵂ M, ∀ [HasField M K] (I J : Type)
    [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J) (F : iFlt K J) (G : iFlt K I),
    ☆(Antitone F) → ☆(Antitone G) →
    (∃ p, asFlt K J F p = ⊥) → (∃ p, asFlt K I G p = ⊤) →
    Maps (asFlt K J F) (asFlt K I G) (asMat K I J A) → ☆(Maps F G A) := by
  eventually M =>
  intro _ I J _ _ _ _ A F G hf hg b t h
  rw [← le_pull, ‡(asFlt_pull K)] at h
  have r := ‡(asFlt_reflectsLe K) J _ _ hf (by
      transfer [hg]
      exact fun _ _ e => Submodule.comap_mono (hg e)) b (by
      obtain ⟨p,hp⟩ := t
      use p
      lin_transfer [hp]
      intro hp
      rw [pull, hp, Submodule.comap_top]) h
  transfer [r]
  exact le_pull.mp r

lemma asFlt_fits : ∀ᵂ M, ∀ [HasField M K] (I : Type) [FrameIx I] [Finite I]
    (F : iFlt K I) (n : ℕ),
    (Fits n (asFlt K I F) ∧ ☆(Antitone F)) ↔ ☆(Fits ⬡(n : ★ ℕ) F) := by
  eventually M =>
  intro _ I _ _ F n
  have lo := show ((-(n:ℤ) : ℤ) : ★ ℤ) = -(n : ★ ℤ) by simp
  have hi := show ((n+1 : ℤ) : ★ ℤ) = (n : ★ ℤ) + 1 by simp
  constructor
  · rintro ⟨h,a⟩
    lin_transfer [a, lo, hi, h.lo, h.hi]
    norm_cast
    rintro a rfl rfl l u
    exact ⟨a,l,u⟩
  · intro h
    have a : ☆(Antitone F) := by transfer [h]; exact h.anti
    refine ⟨⟨‡(asFlt_antitone K) I F a, ?_, ?_⟩, a⟩
    · lin_transfer [h, lo]
      norm_cast
      rintro h rfl; exact h.lo
    · lin_transfer [h, hi]
      norm_cast
      rintro h rfl; exact h.hi

lemma asFlt_std : ∀ᵂ M, ∀ [HasField M K] (I : Type) [FrameIx I] [Finite I]
    (d : I → ℤ) (w : iVec ℤ I),
    (fun i => (d i : ★ ℤ)) = asVec ℤ I w →
    FlagInterpolation.std d = asFlt K I ✧(FlagInterpolation.std w) := by
  eventually M =>
  intro _ I _ _ d w hd
  funext p
  apply Submodule.ext
  rw [‡(forall_asVec K)]
  intro x
  have dd (i : I) : d i < p ↔ asVec ℤ I w i < (p : ★ ℤ) := by
    rw [← hd]
    exact Int.cast_lt.symm
  simp only [mem_std, dd]
  rw [(toIx I).symm.surjective.forall]
  lin_transfer
  exact mem_std.symm

lemma asFlt_shows : ∀ᵂ M, ∀ [HasField M K] (I : Type)
    [FrameIx I] [DecidableEq I] [Fintype I]
    (F : iFlt K I) (d : I → ℤ) (w : iVec ℤ I) (A : iMat K I I),
    (fun i => (d i : ★ ℤ)) = asVec ℤ I w →
    ((Shows (asFlt K I F) d (asMat K I I A) ∧ ☆(Antitone F)) ↔ ☆(Shows F w A)) := by
  eventually M =>
  intro _ I _ _ _ F d w A hd
  have step := ‡(asFlt_std K) I d w hd
  constructor
  · rintro ⟨h,hf⟩
    have e := h.eq
    rw [step, ‡(asFlt_push K)] at e
    have f := h.finite
    have r := ‡(asFlt_reflectsEq K) I F _ hf (by
        transfer; exact fun _ _ l => Submodule.map_mono (anti_std l))
      ⟨f.anti, f.low, f.high⟩ e.symm
    lin_transfer [r,h.unit]
    rintro rfl unit
    exact ⟨unit,rfl⟩
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · lin_transfer [h]
      exact Shows.unit
    · rw [step, ‡(asFlt_push K)]
      congr 1
      transfer [h]
      exact h.eq
    · transfer [h]; exact h.finite.anti

lemma asFlt_surjective : ∀ᵂ M, ∀ [HasField M K] (I : Type) [FrameIx I] [Finite I]
    (f : ModuleFlag (★ K) I),
    f.Good → ∃ F : iFlt K I, ☆(F.Good) ∧ asFlt K I F = f := by
  eventually M =>
  intro _ I _ _ f hf
  classical
  let := Fintype.ofFinite I
  obtain ⟨d,A,h⟩ := exists_shows (F := f) ⟨hf.anti, hf.bot, hf.top⟩
  obtain ⟨w,hw⟩ := ‡(asVec_surjective ℤ) I (fun i => (d i : ★ ℤ))
  obtain ⟨A,rfl⟩ := ‡(asMat_surjective K) I I A
  have e := h.eq
  rw [‡(asFlt_std K) I d w hw.symm, ‡(asFlt_push K)] at e
  refine ⟨_, ‡(asFlt_reflectsGood K) I _ ?_ (e.symm ▸ hf), e⟩
  transfer
  exact fun _ _ l => Submodule.map_mono (anti_std l)

lemma asFlt_ht : ∀ᵂ M, ∀ [HasField M K] (I : Type) [FrameIx I] [Finite I]
    (F : iFlt K I),
    ☆(Antitone F) → (asFlt K I F).Good →
    (ht (asFlt K I F) : ★ ℤ) = ☆(ht F) := by
  eventually M =>
  intro _ I _ _ F a hf
  classical
  let := Fintype.ofFinite I
  obtain ⟨d,A,h⟩ := exists_shows (F := asFlt K I F) ⟨hf.anti, hf.bot, hf.top⟩
  obtain ⟨w,hw⟩ := ‡(asVec_surjective ℤ) I (fun i => (d i : ★ ℤ))
  obtain ⟨A,rfl⟩ := ‡(asMat_surjective K) I I A
  have r := (‡(asFlt_shows K) I F d w A hw.symm).mp ⟨h,a⟩
  rw [h.ht, Int.cast_sum, ← hw]
  lin_transfer [r]
  exact fun h => h.ht.symm

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
