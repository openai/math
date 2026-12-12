module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Submodule
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Blocks
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardInt

/-!
# Externalization of filtrations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

open OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems.FormalFlags

variable (K : Type) [CommRing K]

@[linStar]
lemma asFlt_apply [M : World] [Arith M] [HasCommRing M K] (I : Type) [FrameIx I]
    (F : iFlt K I) (p : ℤ) :
    asFlt K I F p = asSub K I (fltLevel K I F p) := rfl

lemma asFlt_antitone : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Finite I]
    (F : iFlt K I),
    ☆(Antitone F) → Antitone (asFlt K I F) := by
  eventually M =>
  intro _ I _ _ F h p q le
  have ht : (p : ★ ℤ) ≤ q := Int.cast_le.mpr le
  lin_transfer [h, ht]
  exact fun h ht => h ht

lemma asFlt_mono : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Finite I]
    (F G : iFlt K I),
    ☆(F ≤ G) → asFlt K I F ≤ asFlt K I G := by
  eventually M =>
  intro _ I _ _ F G h p
  lin_transfer [h]
  exact fun h => h _

lemma asFlt_reflectsGood : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Finite I]
    (F : iFlt K I),
    ☆(Antitone F) → (asFlt K I F).Good → ☆(F.Good) := by
  eventually M =>
  intro _ I _ _ F h g
  obtain ⟨a,ha⟩ := g.top
  obtain ⟨b,hb⟩ := g.bot
  lin_transfer [h,ha,hb]
  exact fun h ha hb => ⟨h, ⟨_,ha⟩, ⟨_,hb⟩⟩

theorem sandwichIndex [M : World] [Arith M] {x : ★ ℤ} {a b : ℤ}
    (ha : (a : ★ ℤ) ≤ x) (hb : x ≤ b) : ∃ z : ℤ, x = z :=
  standard_int_of_abs_le (n := max a.natAbs b.natAbs) (abs_le.mpr
    ⟨le_trans (by rw [← Int.cast_natCast]; norm_cast; omega) ha, hb.trans (by rw [← Int.cast_natCast]; norm_cast; omega)⟩)

lemma asFlt_reflectsLe : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Finite I]
    (F G : iFlt K I),
    ☆(Antitone F) → ☆(Antitone G) →
    (∃ p, asFlt K I F p = ⊥) → (∃ p, asFlt K I G p = ⊤) →
    asFlt K I F ≤ asFlt K I G → ☆(F ≤ G) := by
  eventually M =>
  intro _ I _ _ F G hf hg b t h
  obtain ⟨a,ha⟩ := t
  obtain ⟨b,hb⟩ := b
  suffices ∀ p : ★ ℤ, ☆(F p ≤ G p) by
    transfer [this]; exact this
  intro p
  rcases le_total p (a : ★ ℤ) with l|l
  · lin_transfer [hg, ha, l]
    intro hg ha l
    exact (le_top.trans ha.ge).trans (hg l)
  rcases le_total (b : ★ ℤ) p with r|r
  · lin_transfer [hf, hb, r]
    intro hf hb r
    exact (hf r).trans (hb.le.trans bot_le)
  obtain ⟨z,rfl⟩ := sandwichIndex l r
  lin_transfer [h z]
  exact id

lemma asFlt_reflectsEq : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Finite I]
    (F G : iFlt K I),
    ☆(Antitone F) → ☆(Antitone G) → (asFlt K I F).Good →
    asFlt K I F = asFlt K I G → F = G := by
  eventually M =>
  intro _ I _ _ F G hf hg f e
  have g := e ▸ f
  have reflect := ‡(asFlt_reflectsLe K) I
  transfer [reflect F G hf hg f.bot g.top e.le, reflect G F hg hf g.bot f.top e.ge]
  exact le_antisymm ‹_› ‹_›

lemma asFlt_inf : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Finite I]
    (F G : iFlt K I),
    asFlt K I F ⊓ asFlt K I G = asFlt K I ✧(F ⊓ G) := by
  eventually M =>
  intro _ I _ _ F G
  funext p
  rw [Pi.inf_apply]
  lin_transfer
  rfl

lin_rule asFlt_inf

lemma asFlt_sup : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Finite I]
    (F G : iFlt K I),
    asFlt K I F ⊔ asFlt K I G = asFlt K I ✧(F ⊔ G) := by
  eventually M =>
  intro _ I _ _ F G
  funext p
  rw [Pi.sup_apply]
  lin_transfer
  rfl

lin_rule asFlt_sup

lemma asFlt_bot : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Finite I],
    (⊥ : ModuleFlag (★ K) I) = asFlt K I ✧⊥ := by
  eventually M =>
  intro _ I _ _
  funext p
  change ⊥ = _
  lin_transfer
  rfl

lin_rule asFlt_bot

lemma asFlt_top : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Finite I],
    (⊤ : ModuleFlag (★ K) I) = asFlt K I ✧⊤ := by
  eventually M =>
  intro _ I _ _
  funext p
  change ⊤ = _
  lin_transfer
  rfl

lin_rule asFlt_top

lemma asFlt_jump : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Finite I]
    (d : ℤ),
    ModuleFlag.jump d = asFlt K I ✧(ModuleFlag.jump ⬡(d : ★ ℤ)) := by
  eventually M =>
  intro _ I _ _ d
  funext p
  rw [ModuleFlag.jump]
  split_ifs with h
  · lin_transfer [(Int.cast_le (R := ★ ℤ)).mpr h]
    intro h
    rw [ModuleFlag.jump, ite_eq_left h]
  · lin_transfer [mt (Int.cast_le (R := ★ ℤ)).mp h]
    intro h
    rw [ModuleFlag.jump, ite_eq_right h]

lin_rule asFlt_jump

lemma asFlt_shift : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Finite I]
    (F : iFlt K I) (d : ℤ),
    (asFlt K I F).shift d = asFlt K I ✧(F.shift ⬡(d : ★ ℤ)) := by
  eventually M =>
  intro _ I _ _ F d
  funext p
  rw [ModuleFlag.shift, asFlt_apply, Int.cast_sub]
  lin_transfer
  rfl

lin_rule asFlt_shift

lemma asFlt_map : ∀ᵂ M, ∀ [HasCommRing M K] (I J : Type)
    [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J) (F : iFlt K J),
    (asFlt K J F).map (asMat K I J A) = asFlt K I ✧(F.map A) := by
  eventually M =>
  intro _ I J _ _ _ _ A F
  funext p
  rw [ModuleFlag.map]
  lin_transfer
  rfl

lin_rule asFlt_map

lemma asFlt_comap : ∀ᵂ M, ∀ [HasCommRing M K] (I J : Type)
    [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J) (F : iFlt K I),
    (asFlt K I F).comap (asMat K I J A) = asFlt K J ✧(F.comap A) := by
  eventually M =>
  intro _ I J _ _ _ _ A F
  funext p
  rw [ModuleFlag.comap]
  lin_transfer
  rfl

lin_rule asFlt_comap

lemma asFlt_plus : ∀ᵂ M, ∀ [IndexWorld M] [HasCommRing M K] (I J : Type)
    [FrameIx I] [FrameIx J] [Finite I] [Finite J]
    (F : iFlt K I) (G : iFlt K J),
    (asFlt K I F).plus (asFlt K J G) = asFlt K (I ⊕ J) ✧(F.plus G) := by
  eventually M =>
  intro _ _ I J _ _ _ _ F G
  funext p
  apply Submodule.ext
  change ∀ v, (v ∘ Sum.inl ∈ asFlt K I F p ∧ v ∘ Sum.inr ∈ asFlt K J G p) ↔ _
  lin_transfer
  exact fun _ => Iff.rfl

lin_rule asFlt_plus

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
