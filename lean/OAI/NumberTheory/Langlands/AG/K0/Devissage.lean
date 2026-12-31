module

public import OAI.NumberTheory.Langlands.AG.K0.API
public import OAI.NumberTheory.Langlands.AG.ExactPair.Image

/-!
# Dévissage on K₀

Explicit inverse to the inclusion by refinement of filtrations.
-/

open CategoryTheory Limits

namespace OAI.NumberTheory.Langlands.AG.K0

variable {C : Type*} [Category* C] [Abelian C] (P : C → Prop)

inductive Weight : C → K0 P → Prop
  | of {X : C} (h : P X) : Weight X (cl P X)
  | ses {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hs : SEPair f g) {x z : K0 P}
    (hx : Weight X x) (hz : Weight Z z) : Weight Y (x + z)

namespace Weight

variable {P} {X : C} {x : K0 P} (hp : SQ P)

include hp

lemma iso {Y : C} (h : Weight P X x) (e : X ≅ Y) : Weight P Y x := by
  cases h with
  | of hx =>
    rw [hp.cl_iso e]
    exact .of ((hp.iso e).mp hx)
  | @ses _ _ _ f g hs _ _ hx hz =>
    have hs' : SEPair (f ≫ e.hom) (e.inv ≫ g) :=
      hs.of_iso (.refl _) e (.refl _) (by simp) (by simp)
    exact .ses hs' hx hz

lemma eq_cl (h : Weight P X x) (hx : P X) : x = cl P X := by
  induction h with
  | of => rfl
  | ses hs _ _ ih₁ ih₂ =>
    rw [hp.rel hs hx, ih₁ (hp.mono _ hs.mono_f hx), ih₂ (hp.epi _ hs.epi_g hx)]

/-- Refine at an arbitrary subobject by pullback/pushout. -/
lemma refine {Y A B : C} {y : K0 P} (h : Weight P Y y)
    {i : A ⟶ Y} {p : Y ⟶ B} (hs : SEPair i p) :
    ∃ a b, Weight P A a ∧ Weight P B b ∧ y = a + b := by
  induction h generalizing A B with
  | of hy =>
    exact ⟨_, _, .of (hp.mono _ hs.mono_f hy), .of (hp.epi _ hs.epi_g hy), hp.rel hs hy⟩
  | @ses X Y Z f g ht x z _ _ ih₁ ih₂ =>
    have := hs.mono_f
    have := ht.mono_f
    have := hs.epi_g
    have := ht.epi_g
    have pb := IsPullback.of_hasPullback f i
    have po := IsPushout.of_hasPushout g p
    obtain ⟨c, d, hc, hd, hx⟩ := ih₁ (hs.of_isPullback pb).image_right
    obtain ⟨e, k, he, hk, hz⟩ := ih₂ (hs.of_isPushout po).image_left
    exact ⟨_, _,
      .ses (ht.of_isPullback pb.flip).image_right hc he,
      .ses (ht.of_isPushout po.flip).image_left hd hk,
      by rw [hx, hz, add_add_add_comm]⟩

lemma unique (h : Weight P X x) {y : K0 P} (h' : Weight P X y) : x = y := by
  induction h generalizing y with
  | of hx => exact (h'.eq_cl hp hx).symm
  | ses hs _ _ ih₁ ih₂ =>
    obtain ⟨a, b, ha, hb, rfl⟩ := h'.refine hp hs
    rw [ih₁ ha, ih₂ hb]

lemma exists_weight (h : Filtered P X) : ∃ x, Weight P X x := by
  induction h with
  | of hx => exact ⟨_, .of hx⟩
  | iso e _ ih =>
    obtain ⟨_, hx⟩ := ih
    exact ⟨_, hx.iso hp e⟩
  | ses hs _ _ ih₁ ih₂ =>
    obtain ⟨_, hx⟩ := ih₁
    obtain ⟨_, hz⟩ := ih₂
    exact ⟨_, .ses hs hx hz⟩

omit hp in
lemma incl {Q : C → Prop} (hq : SQ Q) (hpq : P ≤ Q) (h : Weight P X x) (hx : Q X) :
    K0.incl P Q x = cl Q X := by
  induction h with
  | of h => exact incl_cl hpq h
  | ses hs _ _ ih₁ ih₂ =>
    rw [hq.rel hs hx, map_add, ih₁ (hq.mono _ hs.mono_f hx), ih₂ (hq.epi _ hs.epi_g hx)]

end Weight

variable {P}

public theorem devissage {Q : C → Prop} (hp : SQ P) (hq : SQ Q)
    (hpq : P ≤ Q) (hf : Q ≤ Filtered P) :
    Function.Bijective (incl P Q) := by
  classical
  have hex (X) (hx : Q X) := Weight.exists_weight hp (hf X hx)
  choose! w hw using hex
  have ha : IsAdditive Q w :=
    { iso := fun hx hy e ↦ ((hw _ hx).iso hp e).unique hp (hw _ hy)
      rel := fun hs hx hy hz ↦
        (hw _ hy).unique hp (.ses (.of hs) (hw _ hx) (hw _ hz)) }
  obtain ⟨l, hl⟩ := exists_lift ha
  constructor
  · have heq : l.comp (incl P Q) = LinearMap.id := by
      apply ext
      intro X hx
      rw [LinearMap.comp_apply, incl_cl hpq hx, hl _ (hpq _ hx)]
      exact (hw _ (hpq _ hx)).eq_cl hp hx
    exact Function.LeftInverse.injective (g := l) (LinearMap.congr_fun heq)
  · have heq : (incl P Q).comp l = LinearMap.id := by
      apply ext
      intro X hx
      rw [LinearMap.comp_apply, hl _ hx]
      exact (hw _ hx).incl hq hpq hx
    intro y
    exact ⟨l y, LinearMap.congr_fun heq y⟩

lemma Weight.filtered {X : C} {x : K0 P} (h : Weight P X x) : Filtered P X := by
  induction h with
  | of hx => exact .of hx
  | ses hs _ _ ih₁ ih₂ => exact .ses hs ih₁ ih₂

public theorem SQ.filtered (hp : SQ P) : SQ (Filtered P) where
  mono f _ hy := by
    obtain ⟨_, hy⟩ := Weight.exists_weight hp hy
    obtain ⟨_, _, hx, _, _⟩ := hy.refine hp (.cokernel f)
    exact hx.filtered
  epi f _ hx := by
    obtain ⟨_, hx⟩ := Weight.exists_weight hp hx
    obtain ⟨_, _, _, hy, _⟩ := hx.refine hp (.kernel f)
    exact hy.filtered

public theorem SQ.serre_filtered (hp : SQ P) {X : C} (hx : P X) : Serre (Filtered P) where
  toSQ := hp.filtered
  zero h := .of (hp.mono 0 (h.mono _) hx)
  ses := Filtered.ses

end OAI.NumberTheory.Langlands.AG.K0
