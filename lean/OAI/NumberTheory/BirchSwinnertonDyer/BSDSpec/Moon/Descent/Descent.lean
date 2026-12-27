module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Refine.Refine

/-!
# Existence of spreads and finite approximation lemmas
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

open BSD.Common Filter
open scoped nonZeroDivisors

namespace Descent

open RingNet Refine

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {X Y U : Scheme.{0}}

lemma eventually_plain (D : RingNet I S) (f : X ⟶ Spec (.of S)) [Smooth f] [IsProper f] :
    ∀ᶠ i in atTop, ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (D.obj i))),
      Smooth g ∧ IsProper g ∧ Pulls f (spm (D.ι i)) g := by
  filter_upwards [eventually_object (spreadable_smooth.inf spreadable_isProper)
    D (fp f) ⟨inferInstance, inferInstance⟩]
  rintro i ⟨Y, g, -, ⟨s, p⟩, h⟩
  exact ⟨Y, g, s, p, h⟩

lemma prod_pb (X : Scheme.{0}) (y : Y ⟶ Spec (.of ℤ)) :
    IsPullback prod.fst prod.snd (specZIsTerminal.from X) y := by
  rw [specZIsTerminal.hom_ext y (specZIsTerminal.from Y)]
  exact IsPullback.of_isLimit_binaryFan_of_isTerminal (prodIsProd X Y) _

lemma fp_int (X : Scheme.{0}) [h : FiniteTypeZ X] : FP (specZIsTerminal.from X) := by
  have := FiniteTypeZ.noetherian X
  have := h.loc
  have := h.qc
  exact fp _

lemma eventually_exists (D : RingNet I S) (f : X ⟶ Spec (.of S)) [Smooth f] [IsProper f]
    (U : Scheme.{0}) :
    ∀ᶠ i in atTop, ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (D.obj i))),
      Smooth g ∧ IsProper g ∧ Pulls f (spm (D.ι i)) g ∧
      (FiniteTypeZ U → Embeds f U → Embeds g U) := by
  by_cases! h : FiniteTypeZ U ∧ Embeds f U
  case neg =>
    filter_upwards [eventually_plain D f]
    rintro i ⟨_, g, s, p, w⟩
    exact ⟨_, g, s, p, w, fun t e => (h t e).elim⟩
  obtain ⟨t, w, c, rfl⟩ := h
  let b : D.Base (algebraMap ℤ S) :=
    ⟨fun _ => algebraMap ℤ _, fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩
  filter_upwards [eventually_success spreadable_isClosedImmersion
    (spreadable_smooth.inf spreadable_isProper) b (prod_pb U _) (fp_int U) (fp _) c
    ⟨inferInstance, inferInstance⟩]
  rintro i ⟨_, _, _, _, _, _, w', pb, pu, -, pw, c', ⟨s, p⟩, -⟩
  refine ⟨_, _, s, p, ⟨_, pw.paste_vert pb⟩, fun _ _ => ?_⟩
  change IsClosedImmersion w' at c'
  obtain ⟨e, he⟩ := Pulls.iso ⟨_, pu⟩ ⟨_, prod_pb U _⟩
  exact ⟨w' ≫ e.hom, inferInstance, by rw [Category.assoc, he]⟩

lemma exists_spread {k : Type} [Field k] {η : Spec (.of k) ⟶ U} (h : Model η)
    (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f] (Z : Scheme.{0}) :
    ∃ (U' : Scheme.{0}) (η' : Spec (.of k) ⟶ U') (Y : Scheme.{0}) (g : Y ⟶ U'),
      Submodel η' η ∧ Spread f η' g ∧ (FiniteTypeZ Z → Embeds f Z → Embeds g Z) := by
  obtain ⟨R, _, _, j, _, -, e, _, _, _, _⟩ := h.exists_chart (η default)
  obtain ⟨i, Y, g, s, p, w, m⟩ := (eventually_exists (locNet k R⁰) f Z).exists
  have q : spm ((locNet k R⁰).ι i) ≫ spm ((locBase k R⁰).of i) ≫ j = η := by
    rwa [← Category.assoc, ← spm_comp, (locBase k R⁰).ι_of]
  have : IsOpenImmersion (spm ((locBase k R⁰).of i)) :=
    IsOpenImmersion.of_isLocalization (S := Localization.Away i.val) i.val
  exact ⟨_, _, Y, g, ⟨h.of_open _ q, _, inferInstance, q⟩, ⟨s, p, w⟩, m⟩

lemma away : AwayGoal := by
  intro R _ _ K _ _ _ X f _ _
  obtain ⟨i, Y, g, s, p, w⟩ := (eventually_plain (locNet K R⁰) f).exists
  refine ⟨i.val, nonZeroDivisors.ne_zero i.mem, ?_⟩
  let k : Localization.Away i.val →+* K := (locNet K R⁰).ι i
  have hk : k.comp (algebraMap R _) = algebraMap R K := (locBase K R⁰).ι_of i
  intro S T _ _ a b c sq u
  obtain ⟨z, hz⟩ : ∃ z : Localization.Away i.val →+* S, z.comp (algebraMap R _) = c :=
    ⟨_, IsLocalization.Away.lift_comp _ u⟩
  have eq : a.comp k = b.comp z := by
    apply IsLocalization.ringHom_ext (Submonoid.powers i.val)
    rw [RingHom.comp_assoc, hk, sq, RingHom.comp_assoc, hz]
  have pb := Pulls.pb g (spm z)
  refine ⟨_, _, pb.smooth, pb.proper, SamePull.of_post ?_ pb⟩
  rw [← spm_comp, ← eq, spm_comp]
  exact (SamePull.refl ..).post w

/-! Finite supports. -/

lemma stage [Algebra R S] (i : FinStage R S) :
    ∃ s : Set S, s.Finite ∧ ∀ {S₀ : Type} [CommRing S₀] (j : S₀ →+* S),
      Function.Injective j → s ⊆ Set.range j → (∀ x, algebraMap R S x ∈ j.range) →
      ∃ t, j.comp t = (finStageNet R S).ι i := by
  obtain ⟨s, hs⟩ := i.fg
  refine ⟨_, s.finite_toSet, ?_⟩
  intro S₀ _ j hj hj' hj''
  have le : i.subalg ≤ { j.range with algebraMap_mem' := hj'' } := by
    rw [← hs]
    exact Algebra.adjoin_le hj'
  let g := ((finStageNet R S).ι i).codRestrict j.range
    (fun (x : i.subalg) => le x.property)
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => hj (Subtype.mk.inj h), j.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp g, RingHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (g x))

lemma same {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of S)}
    (hf : FP f) (hg : FP g) {a : R →+* T} {b : S →+* T} (h : SamePull f (spm a) g (spm b)) :
    ∃ t : Set T, t.Finite ∧ ∀ {T₀ : Type} [CommRing T₀]
      (a₀ : R →+* T₀) (b₀ : S →+* T₀) (j : T₀ →+* T),
      Function.Injective j → j.comp a₀ = a → j.comp b₀ = b → t ⊆ Set.range j →
      SamePull f (spm a₀) g (spm b₀) := by
  -- Work over the subring generated by R and S.
  let D := a.range ⊔ b.range
  let a' := a.codRestrict D fun x => (show a.range ≤ D from le_sup_left) ⟨x, rfl⟩
  let b' := b.codRestrict D fun x => (show b.range ≤ D from le_sup_right) ⟨x, rfl⟩
  obtain ⟨i, hi⟩ := (eventually_same (finStageBase D T) hf hg (spm a') (spm b') (by
    rw [← spm_comp, ← spm_comp]
    exact h)).exists
  obtain ⟨t, ft, st⟩ := stage i
  refine ⟨t, ft, ?_⟩
  intro T₀ _ a₀ b₀ j hj ha hb ht
  have le : D ≤ j.range := by
    apply sup_le
    · rw [← ha]; rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rw [← hb]; rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := st j hj ht fun x => le x.property
  have ea : z.comp (((finStageBase D T).of i).comp a') = a₀ := by
    rw [← RingHom.cancel_left hj, ← RingHom.comp_assoc, hz, ha]
    rfl
  have eb : z.comp (((finStageBase D T).of i).comp b') = b₀ := by
    rw [← RingHom.cancel_left hj, ← RingHom.comp_assoc, hz, hb]
    rfl
  simpa only [← spm_comp, ea, eb] using hi.pre (spm z)

lemma approx : ApproxGoal := by
  intro R S T _ _ _ X Y f _ _ g _ _ a b h
  -- Descend g.
  obtain ⟨i, Y', g', _, _, w⟩ := (eventually_plain (finStageNet ℤ S) g).exists
  obtain ⟨s, fs, st⟩ := stage i
  -- Descend the isomorphism.
  have h' := h.post w
  rw [← spm_comp] at h'
  obtain ⟨t, ft, dt⟩ := same (fp f) (fp g') h'
  refine ⟨s, t, fs, ft, ?_⟩
  intro S₀ T₀ _ _ a₀ b₀ k j hk hj ha hb hs ht
  obtain ⟨z, hz⟩ := st k hk hs fun x => by simp
  have pb := Pulls.pb g' (spm z)
  refine ⟨_, _, pb.smooth, pb.proper, Pulls.of_comp ?_ pb, SamePull.of_post ?_ pb⟩
  · rwa [← spm_comp, hz]
  · rw [← spm_comp]
    refine dt _ _ _ hj ha ?_ ht
    rw [← RingHom.comp_assoc, hb, RingHom.comp_assoc, hz]

end Descent

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
