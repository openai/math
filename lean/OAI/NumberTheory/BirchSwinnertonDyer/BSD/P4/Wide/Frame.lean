module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic

/-! Chosen splittings for wide systems. -/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]

structure BandData.Basis (X : BandData C) where
  split {k l m : ℝ} (hk : k ≤ l) (hl : l ≤ m) :
    Splitting (X.tr hk le_rfl) (X.tr le_rfl hl)

structure Data.Basis (X : Data V C) where
  localBasis (v) : (X.localData v).Basis
  bump {v a b} (ha : X.High a) (h : Bump v a b) :
    Splitting (X.inc ha h.le) (X.read v (-a v) (ha.mono h.le) le_rfl)
  detect {v a b} (ha : X.Low a) (hb : X.High b) (h : Bump v a b) :
    SplitMono (X.read v (-a v) hb le_rfl)

namespace BandData.Basis

variable {X : BandData C} (F : X.Basis)
include F

theorem exact : X.Exact := fun _ _ _ hk hl => Splits.ses ⟨F.split hk hl⟩

/-- Author a band by supplying splittings. -/
abbrev toBand : Band C := ⟨X, F.exact⟩

end BandData.Basis

namespace Data.Basis

variable {X : Data V C} (F : X.Basis)
include F

theorem isSplit : X.IsSplit where
  band v _ _ _ hk hl := ⟨(F.localBasis v).split hk hl⟩
  bump ha h := ⟨F.bump ha h⟩
  detect ha hb h := ⟨⟨F.detect ha hb h⟩⟩

theorem exact : X.Exact := F.isSplit.exact

abbrev toWide : Wide V C := ⟨X, F.exact⟩

end Data.Basis

abbrev Band.Frame (X : Band C) := X.toBandData.Basis
abbrev Frame (X : Wide V C) := X.toData.Basis

abbrev Frame.band {X : Wide V C} (F : X.Frame) (v : V) : (X.band v).Frame := F.localBasis v

abbrev BandData.Basis.frame {X : BandData C} (F : X.Basis) : F.toBand.Frame := F
abbrev Data.Basis.frame {X : Data V C} (F : X.Basis) : F.toWide.Frame := F

def Data.IsSplit.basis {X : Data V C} (h : X.IsSplit) : X.Basis where
  localBasis v := ⟨fun hk hl => (h.band v hk hl).some⟩
  bump ha e := (h.bump ha e).some
  detect ha hb e := (h.detect ha hb e).exists_splitMono.some

namespace Splitting

variable {A B D : C} {i : A ⟶ B} {p : B ⟶ D}
variable (t : Splitting i p)

include t in
theorem ses : SES i p := Splits.ses ⟨t⟩

abbrev left : SplitMono i := ⟨t.r,t.i_r⟩
abbrev right : SplitEpi p := ⟨t.s,t.s_p⟩

open Preadditive

@[reassoc]
theorem into {Z} (f : Z ⟶ B) :
    f ≫ t.r ≫ i + f ≫ p ≫ t.s = f := by simpa [comp_add] using f ≫= t.total

@[reassoc]
theorem out {Z} (f : B ⟶ Z) :
    t.r ≫ i ≫ f + p ≫ t.s ≫ f = f := by simpa [add_comp] using t.total =≫ f

@[reassoc]
theorem factor_i {Z} (f : Z ⟶ B) (h : f ≫ p = 0) :
    f ≫ t.r ≫ i = f := by simpa [← Category.assoc,h] using t.into f

@[reassoc]
theorem factor_p {Z} (f : B ⟶ Z) (h : i ≫ f = 0) :
    p ≫ t.s ≫ f = f := by simpa [h] using t.out f

@[reassoc]
theorem s_r : t.s ≫ t.r = 0 := by
  have := t.ses.mono
  rw [← cancel_mono i, Limits.zero_comp, Category.assoc]
  simpa [t.s_p_assoc] using t.into t.s

/-- Constructor from uncoordinated splittings + kernel exactness. -/
def adjust
    (r : B ⟶ A) (s : D ⟶ B) (hr : i ≫ r = 𝟙 A) (hs : s ≫ p = 𝟙 D)
    (hz : i ≫ p = 0)
    (h : ∀ {Z} (f : Z ⟶ B), f ≫ p = 0 → ∃ g, g ≫ i = f) :
    Splitting i p where
  r := (𝟙 _ - p ≫ s) ≫ r
  s := s
  zero := hz
  i_r := by
    rw [← Category.assoc, comp_sub, ← Category.assoc, hz]
    simpa
  s_p := hs
  total := by
    apply add_eq_of_eq_sub
    obtain ⟨g,hg⟩ := h (𝟙 _ - p ≫ s) (by simp [sub_comp, hs])
    rw [← hg, Category.assoc g, hr, Category.comp_id]

end Splitting

namespace BandData.Basis

variable {X : BandData C} (F : X.Basis)

/-- Retraction for suffix inclusion. -/
def suffix {k k'} (hk : k' ≤ k) (l) : SplitMono (X.tr hk (le_refl l)) :=
  if h : k ≤ l then (F.split hk h).left
  else ⟨0, (X.empty (not_le.mp h).le).eq_of_src ..⟩

/-- Section for prefix projection. -/
def «prefix» (k) {l l'} (hl : l' ≤ l) : SplitEpi (X.tr (le_refl k) hl) :=
  if h : k ≤ l' then (F.split h hl).right
  else ⟨0, (X.empty (not_le.mp h).le).eq_of_src ..⟩

end BandData.Basis

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
