module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# MapsTo on subobjects

Convenience wrapper on `push f S ≤ T` for dot notation on proofs, and
maps on subobjects and quotients.
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject

open Limits Category Preadditive

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z W : C} {f f' : X ⟶ Y} {g : Y ⟶ Z}
variable {S S' : Subobject X} {T T' : Subobject Y} {U : Subobject Z}

/-- The map takes S into T. -/
def MapsTo (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) : Prop := S.push f ≤ T

lemma mapsTo_iff_le_pull : MapsTo f S T ↔ S ≤ T.pull f := push_le_iff_le_pull

lemma mapsTo_iff_factors : MapsTo f S T ↔ T.Factors (S.arrow ≫ f) := image_le_iff

lemma mapsTo_iff_zero : MapsTo f S T ↔ S.arrow ≫ f ≫ T.proj = 0 := push_le_iff

namespace MapsTo

lemma push_le (h : MapsTo f S T) : S.push f ≤ T := h

lemma le_pull (h : MapsTo f S T) : S ≤ T.pull f := mapsTo_iff_le_pull.mp h

lemma factors (h : MapsTo f S T) : T.Factors (S.arrow ≫ f) := mapsTo_iff_factors.mp h

@[reassoc]
lemma condition (h : MapsTo f S T) : S.arrow ≫ f ≫ T.proj = 0 := mapsTo_iff_zero.mp h

lemma mono_left (h : MapsTo f S T) (hs : S' ≤ S) : MapsTo f S' T :=
  mapsTo_iff_le_pull.mpr (hs.trans h.le_pull)

lemma mono_right (h : MapsTo f S T) (ht : T ≤ T') : MapsTo f S T' :=
  h.push_le.trans ht

lemma mono (h : MapsTo f S T) (hs : S' ≤ S) (ht : T ≤ T') : MapsTo f S' T' :=
  (h.mono_left hs).mono_right ht

lemma push (f : X ⟶ Y) (S : Subobject X) : MapsTo f S (S.push f) := le_rfl

lemma pull (f : X ⟶ Y) (T : Subobject Y) : MapsTo f (T.pull f) T := push_pull_le f T

lemma id_iff : MapsTo (𝟙 X) S S' ↔ S ≤ S' := by rw [MapsTo, push_id]

lemma id (S : Subobject X) : MapsTo (𝟙 X) S S := id_iff.mpr le_rfl

lemma of_le (h : S ≤ S') : MapsTo (𝟙 X) S S' := id_iff.mpr h

lemma zero (S : Subobject X) (T : Subobject Y) : MapsTo 0 S T := by simp [MapsTo]

lemma top (f : X ⟶ Y) (S : Subobject X) : MapsTo f S ⊤ := le_top

lemma bot (f : X ⟶ Y) (T : Subobject Y) : MapsTo f ⊥ T := mapsTo_iff_le_pull.mpr bot_le

lemma comp_push : MapsTo (f ≫ g) S U ↔ MapsTo g (S.push f) U := by
  simp only [MapsTo, push_comp]

lemma comp_pull : MapsTo (f ≫ g) S U ↔ MapsTo f S (U.pull g) := by
  simp only [mapsTo_iff_le_pull, pull_comp]

lemma comp (h : MapsTo f S T) (k : MapsTo g T U) : MapsTo (f ≫ g) S U :=
  comp_push.mpr (k.mono_left h.push_le)

lemma sq_push (h : MapsTo f S T) {l : X ⟶ W} {b : W ⟶ Z} (e : f ≫ g = l ≫ b) :
    MapsTo b (S.push l) (T.push g) := by
  rw [← comp_push, ← e]
  exact h.comp (push _ _)

lemma sq_pull (h : MapsTo g T U) {l : X ⟶ W} {b : W ⟶ Z} (e : f ≫ g = l ≫ b) :
    MapsTo l (T.pull f) (U.pull b) := by
  rw [← comp_pull, ← e]
  exact (pull _ _).comp h

lemma add (h : MapsTo f S T) (k : MapsTo f' S T) : MapsTo (f + f') S T :=
  (push_add_le _ _ _).trans (sup_le h k)

lemma neg (h : MapsTo f S T) : MapsTo (-f) S T := by
  rwa [MapsTo, push_neg]

lemma sub (h : MapsTo f S T) (k : MapsTo f' S T) : MapsTo (f - f') S T := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma nsmul (h : MapsTo f S T) (n : ℕ) : MapsTo (n • f) S T := by
  rw [mapsTo_iff_zero, nsmul_comp, comp_nsmul, h.condition, smul_zero]

lemma zsmul (h : MapsTo f S T) (n : ℤ) : MapsTo (n • f) S T := by
  rw [mapsTo_iff_zero, zsmul_comp, comp_zsmul, h.condition, smul_zero]

lemma sup_left_iff : MapsTo f (S ⊔ S') T ↔ MapsTo f S T ∧ MapsTo f S' T := by
  simp [mapsTo_iff_le_pull]

lemma sup (h : MapsTo f S T) (k : MapsTo f S' T') : MapsTo f (S ⊔ S') (T ⊔ T') :=
  sup_left_iff.mpr ⟨h.mono_right le_sup_left, k.mono_right le_sup_right⟩

lemma inf_right_iff : MapsTo f S (T ⊓ T') ↔ MapsTo f S T ∧ MapsTo f S T' := by
  simp [MapsTo]

lemma inf (h : MapsTo f S T) (k : MapsTo f S' T') : MapsTo f (S ⊓ S') (T ⊓ T') :=
  inf_right_iff.mpr ⟨h.mono_left _root_.inf_le_left, k.mono_left _root_.inf_le_right⟩

section

variable [BSD.SharedCat.SubobjectComplete C] {ι : Sort*}
  {s : ι → Subobject X} {t : ι → Subobject Y}

lemma iSup_left_iff : MapsTo f (⨆ i, s i) T ↔ ∀ i, MapsTo f (s i) T := by
  simp [mapsTo_iff_le_pull]

lemma iSup (h : ∀ i, MapsTo f (s i) (t i)) : MapsTo f (⨆ i, s i) (⨆ i, t i) :=
  iSup_left_iff.mpr fun i => (h i).mono_right (le_iSup _ i)

lemma iInf_right_iff : MapsTo f S (⨅ i, t i) ↔ ∀ i, MapsTo f S (t i) := by
  simp [MapsTo]

lemma iInf (h : ∀ i, MapsTo f (s i) (t i)) : MapsTo f (⨅ i, s i) (⨅ i, t i) :=
  iInf_right_iff.mpr fun i => (h i).mono_left (iInf_le _ i)

end

/-- The map on subobjects. -/
def restrict (h : MapsTo f S T) : (S : C) ⟶ (T : C) := T.factorThru _ h.factors

@[reassoc (attr := simp)]
lemma restrict_arrow (h : MapsTo f S T) : h.restrict ≫ T.arrow = S.arrow ≫ f :=
  T.factorThru_arrow _ _

/-- The map on quotients. -/
def quot (h : MapsTo f S T) : S.quot ⟶ T.quot :=
  cokernel.desc S.arrow _ h.condition

@[reassoc (attr := simp)]
lemma proj_quot (h : MapsTo f S T) : S.proj ≫ h.quot = f ≫ T.proj :=
  cokernel.π_desc _ _ _

@[reassoc]
lemma restrict_comp (h : MapsTo f S T) (k : MapsTo g T U) :
    (h.comp k).restrict = h.restrict ≫ k.restrict := by
  simp [← cancel_mono U.arrow]

@[reassoc]
lemma quot_comp (h : MapsTo f S T) (k : MapsTo g T U) :
    (h.comp k).quot = h.quot ≫ k.quot := by
  simp [← cancel_epi S.proj]

lemma restrict_of_le (h : S ≤ S') :
    (of_le h).restrict = Subobject.ofLE _ _ h := by
  rw [← cancel_mono S'.arrow]
  simp

@[simp]
lemma restrict_id (S : Subobject X) : (id S).restrict = 𝟙 _ := by
  simp [← cancel_mono S.arrow]

@[simp]
lemma quot_id (S : Subobject X) : (id S).quot = 𝟙 _ := by
  simp [← cancel_epi S.proj]

instance (h : MapsTo f S T) [Mono f] : Mono h.restrict :=
  mono_of_mono_fac h.restrict_arrow

instance (h : MapsTo f S T) [Epi f] : Epi h.quot :=
  epi_of_epi_fac h.proj_quot

lemma epi_restrict_iff (h : MapsTo f S T) : Epi h.restrict ↔ S.push f = T := by
  rw [← image_eq_top_iff, ← (push_injective T.arrow).eq_iff, push_arrow_top, ← image_comp,
    h.restrict_arrow]
  rfl

lemma mono_quot_iff (h : MapsTo f S T) : Mono h.quot ↔ S = T.pull f := by
  rw [← kernel_eq_bot_iff, ← (pull_injective S.proj).eq_iff, pull_proj_bot, ← kernel_comp,
    h.proj_quot, ← pull_bot, pull_comp, pull_proj_bot, eq_comm]

lemma restrict_sq {l : X ⟶ W} {b : W ⟶ Z} {V : Subobject W} (h : MapsTo f S T)
    (k : MapsTo g T U) (hl : MapsTo l S V) (hb : MapsTo b V U) (e : f ≫ g = l ≫ b) :
    h.restrict ≫ k.restrict = hl.restrict ≫ hb.restrict := by
  rw [← cancel_mono U.arrow]
  simp [e]

lemma quot_sq {l : X ⟶ W} {b : W ⟶ Z} {V : Subobject W} (h : MapsTo f S T)
    (k : MapsTo g T U) (hl : MapsTo l S V) (hb : MapsTo b V U) (e : f ≫ g = l ≫ b) :
    h.quot ≫ k.quot = hl.quot ≫ hb.quot := by
  rw [← cancel_epi S.proj]
  simp [reassoc_of% e]

end MapsTo
end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
