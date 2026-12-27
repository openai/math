module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Fringe.Diamond
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Certification, with a gap

Across a strict subgroup inclusion in a finite group there is an absolute
log-size gap. So
success of top-degree tests can actually be certified with a fixed
absolute target accuracy in the normalized lengths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

namespace BSD.P3.Layers.Fringe

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

variable {D : Type*} [Category* D] {Z : D}
  {len : D → ℝ} {fin : D → Prop} {trial prize : Subobject Z} {target : ℝ}

variable (len fin trial prize target) in
structure Reading : Prop where
  trial_fin : fin trial
  prize_fin : fin prize
  exact : len prize = target
  gap : trial = prize ∨ len trial + Real.log 2 ≤ target

lemma Reading.success (h : Reading len fin trial prize target) :
    trial = prize ↔ len trial = target := by
  refine ⟨fun e ↦ e ▸ h.exact, fun he ↦ h.gap.resolve_right ?_⟩
  rw [he]
  linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

lemma Reading.approx (h : Reading len fin trial prize target)
    (measured expected : ℝ)
    (hm : |measured - len trial| < Real.log 2 / 4)
    (he : |expected - target| < Real.log 2 / 4) :
    trial = prize ↔ expected < measured + Real.log 2 / 2 := by
  rw [abs_lt] at hm he
  constructor
  · intro eq
    linarith [h.success.mp eq]
  · intro closer
    exact h.gap.resolve_right (by linarith)

/-- Exactly the length hypothesis `Replay.Measures.reads`
(instantiated in both formal and actual comparison). -/
abbrev Reads (W : ModuleCat.{0} ℤ ⥤ D) (len : D → ℝ) (fin : D → Prop) : Prop :=
  ∀ (M : ModuleCat.{0} ℤ), Finite M → ∀ (T : D), (W.obj M ≅ T) →
    fin T ∧ len T = Real.log (Nat.card M)

lemma double {M N : ModuleCat.{0} ℤ} [Finite M] [Finite N]
    (f : M ⟶ N) [Mono f] (h : ¬ Epi f) :
    Real.log (Nat.card M) + Real.log 2 ≤ Real.log (Nat.card N) := by
  rw [ModuleCat.epi_iff_surjective, Function.Surjective] at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  have inj := (ModuleCat.mono_iff_injective f).mp inferInstance
  have ne (a b : M) : f a ≠ f b + x := by
    intro eq
    apply hx (a - b)
    rw [map_sub, eq, add_sub_cancel_left]
  have big := Nat.card_le_card_of_injective
    (Sum.elim (fun a ↦ f a) (fun b ↦ f b + x))
    (Sum.elim_injective.mpr ⟨inj, fun _ _ e ↦ inj (add_right_cancel e), ne⟩)
  rw [Nat.card_sum, ← mul_two] at big
  have : 0 < (Nat.card M : ℝ) := by exact_mod_cast Nat.card_pos
  rw [← Real.log_mul this.ne' (by norm_num)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast big)

lemma reading_post [Abelian D] {W : ModuleCat.{0} ℤ ⥤ D} [W.PreservesMonomorphisms]
    (m : Reads W len fin) {M : ModuleCat.{0} ℤ} (hM : Finite M)
    (β : W.obj M ⟶ Z) (hβ : Mono β) (P : Subobject M)
    (e : Real.log (Nat.card M) = target) :
    Reading len fin (post β P) (post β ⊤) target := by
  have hp : post β P = mk (W.map P.arrow ≫ β) := by
    rw [← imageSubobject_mono, image_comp]
    rfl
  have p : Finite (P : ModuleCat.{0} ℤ) :=
    Finite.of_injective _ ((ModuleCat.mono_iff_injective P.arrow).mp inferInstance)
  have tp := m _ p _ ((underlyingIso (W.map P.arrow ≫ β)).symm ≪≫
    eqToIso (congrArg underlying.obj hp.symm))
  have hb : post β ⊤ = mk β := (post_top β).trans (imageSubobject_mono _)
  have tb := m _ hM _ ((underlyingIso β).symm ≪≫ eqToIso (congrArg underlying.obj hb.symm))
  refine ⟨tp.1, tb.1, tb.2.trans e, ?_⟩
  by_cases full : Epi P.arrow
  · left
    have all := image_eq_top_iff.mpr full
    rw [imageSubobject_mono, mk_arrow] at all
    rw [all]
  · right
    rw [tp.2, ← e]
    exact double P.arrow full

end BSD.P3.Layers.Fringe

end OAI.NumberTheory.BirchSwinnertonDyer
