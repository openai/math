module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.GermVanishing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.GermFace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Omit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.ReduceBase
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum
public import OAI.NumberTheory.BirchSwinnertonDyer.All
public import OAI.NumberTheory.BirchSwinnertonDyer.Constants

/-!
# Bookkeeping for stabilization

Package omission isomorphisms with outer constancy. This lets us
transfer the two together using the five lemma.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open SharedCat P3.Stars

attribute [local instance] Abelian.hasFiniteBiproducts

variable {p : Cfg} {C : Type*} [Category* C] [Abelian C]

section

variable {Y Y' : Pro C}

/-- Isomorphism of constants. -/
structure Holds (a : Y ⟶ Y') : Prop where
  iso : IsIso a
  const : Pro.const.essImage Y

namespace Holds

lemma five {X X' Z Z' W W' V V' : Pro C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {k : Z ⟶ W} {l : W ⟶ V}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {k' : Z' ⟶ W'} {l' : W' ⟶ V'}
    (e₁ : ExactPair f g) (e₂ : ExactPair g k) (e₃ : ExactPair k l)
    (e₁' : ExactPair f' g') (e₂' : ExactPair g' k') (e₃' : ExactPair k' l')
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} {d : W ⟶ W'} {e : V ⟶ V'}
    (ha : Holds a) (hb : Holds b) (hd : Holds d) (he : Holds e)
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g')
    (hk : k ≫ d = c ≫ k') (hl : l ≫ e = d ≫ l') :
    Holds c where
  iso := by
    have := ha.iso
    have := he.iso
    exact e₁.five e₂ e₃ e₁' e₂' e₃' a b c d e hf.symm hg.symm hk.symm hl.symm
      inferInstance hb.iso hd.iso inferInstance
  const := Pro.constant_five e₁ e₂ e₃ ha.const hb.const hd.const he.const

omit [Abelian C] in
lemma via {a : Y ⟶ Y'} (h : Holds a) {X X'} (f : Y ⟶ X) (g : Y' ⟶ X')
    [IsIso f] [IsIso g] {b : X ⟶ X'} (e : a ≫ g = f ≫ b) : Holds b where
  const := Functor.essImage.ofIso (asIso f) h.const
  iso := by
    have := h.iso
    have : IsIso (f ≫ b) := e ▸ inferInstanceAs (IsIso (a ≫ g))
    exact IsIso.of_isIso_comp_left f _

omit [Abelian C] in
lemma from' {a : Y ⟶ Y'} (h : Holds a) {X X'} (f : X ⟶ Y) (g : X' ⟶ Y')
    [IsIso f] [IsIso g] {b : X ⟶ X'} (e : b ≫ g = f ≫ a) : Holds b where
  const := Functor.essImage.ofIso (asIso f).symm h.const
  iso := by
    have := h.iso
    have : IsIso (b ≫ g) := e.symm ▸ inferInstanceAs (IsIso (f ≫ a))
    exact IsIso.of_isIso_comp_right _ g

lemma bin {X X'} (s : BinSum X Y) (t : BinSum X' Y')
    {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : Holds f) (hg : Holds g) :
    Holds (s.map t f g) where
  iso := by have := hf.iso; have := hg.iso; infer_instance
  const := by
    have := (Pro.isIso_dup_iff _).mpr hf.const
    have := (Pro.isIso_dup_iff _).mpr hg.const
    rw [← Pro.isIso_dup_iff, s.image_naturality]
    infer_instance

omit [Abelian C] in
lemma via_const_iso (h : Pro.const.essImage Y) (a : Y ⟶ Y') [IsIso a] :
    Holds a := ⟨inferInstance, h⟩

lemma zero (h : IsZero Y) (h' : IsZero Y') {a : Y ⟶ Y'} : Holds a :=
  ⟨⟨0,h.eq_of_src ..,h'.eq_of_src ..⟩, Pro.constant_zero h⟩

end Holds
end

variable {I J : Finset ℝ}

abbrev co (J : Finset ℝ) : (Finset ℝ ⥤ C) ⥤ CochainComplex C ℤ :=
  faceCochain 0 J

abbrev coH (J : Finset ℝ) (n : ℤ) :=
  co (C := C) J ⋙ homologyFunctor C _ n

lemma co_ses {X Y Z : Finset ℝ ⥤ C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (e : IsSES f g) (J : Finset ℝ) :
    IsSES ((co J).map f) ((co J).map g) := by
  unfold co faceCochain
  exact e.map _

lemma coH_additive (J : Finset ℝ) (n : ℤ) : (coH (C := C) J n).Additive := by
  unfold coH co faceCochain
  infer_instance

abbrev resH (l : I ⊆ J) (n : ℤ) : coH (C := C) J n ⟶ coH I n :=
  Functor.whiskerRight (faceRes 0 l) _

lemma resH_δ {X Y Z : Finset ℝ ⥤ C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (e : IsSES f g) (l : I ⊆ J) (n : ℤ) :
    (co_ses e J).δ n ≫ (resH l (n+1)).app X =
      (resH l n).app Z ≫ (co_ses e I).δ n :=
  ((co_ses e J).δ_natural _ _ _ _
    ((faceRes 0 l).naturality f).symm
    ((faceRes 0 l).naturality g).symm n).symm

abbrev Steady (l : I ⊆ J) (n : ℤ) (X : Finset ℝ ⥤ Pro C) : Prop :=
  Holds ((resH l n).app X)

variable {X Y Z : Finset ℝ ⥤ Pro C} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma steady_left (h : IsSES f g) {l : I ⊆ J} (n : ℤ)
    (a : Steady l (n-1) Y) (b : Steady l (n-1) Z) (c : Steady l n Y) (d : Steady l n Z) :
    Steady l n X := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  simp only [add_sub_cancel_right] at a b
  let s := co_ses h J
  let t := co_ses h I
  exact Holds.five (s.exact₃ _) (s.exact₁ _) (s.exact₂ _) (t.exact₃ _) (t.exact₁ _) (t.exact₂ _)
    a b c d ((resH l _).naturality g) (resH_δ h l _) ((resH l _).naturality f) ((resH l _).naturality g)

lemma steady_mid (h : IsSES f g) {l : I ⊆ J} (n : ℤ)
    (p : Steady l (n-1) Z) (a : Steady l n X) (b : Steady l n Z) (q : Steady l (n+1) X) :
    Steady l n Y := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  simp only [add_sub_cancel_right] at p
  let s := co_ses h J
  let t := co_ses h I
  exact Holds.five (s.exact₁ _) (s.exact₂ _) (s.exact₃ _) (t.exact₁ _) (t.exact₂ _) (t.exact₃ _)
    p a b q (resH_δ h l _) ((resH l _).naturality f) ((resH l _).naturality g) (resH_δ h l _)

lemma steady_right (h : IsSES f g) {l : I ⊆ J} (n : ℤ)
    (a : Steady l n X) (b : Steady l n Y) (c : Steady l (n+1) X) (d : Steady l (n+1) Y) :
    Steady l n Z := by
  let s := co_ses h J
  let t := co_ses h I
  exact Holds.five (s.exact₂ _) (s.exact₃ _) (s.exact₁ _) (t.exact₂ _) (t.exact₃ _) (t.exact₁ _)
    a b c d ((resH l _).naturality f) ((resH l _).naturality g) (resH_δ h l _) ((resH l _).naturality f)

lemma steady_bin (s : BinSum X Y) {l : I ⊆ J} {n : ℤ}
    (a : Steady l n X) (b : Steady l n Y) : Steady l n s.pt := by
  have := coH_additive (C := Pro C) I n
  have := coH_additive (C := Pro C) J n
  unfold Steady
  rw [s.image_naturality]
  exact Holds.bin _ _ a b

lemma block_iso {U : p.Plays ⥤ C} (F : FaceLimit U)
    (A : Set ℝ) (H : FaceLimit (p.block A U)) (sub : Subdivision U)
    (k : ↑J ⊆ A) :
    IsIso ((co J).map (F.reduceHom (p.patch_ok A) H)) :=
  F.isIso_cochain_reduceHom _ H _ (p.patch_stage A).domain p.stage.domain sub J k

lemma block_isoH {U : p.Plays ⥤ C} (F : FaceLimit U)
    (A : Set ℝ) (H : FaceLimit (p.block A U)) (sub : Subdivision U)
    (k : ↑J ⊆ A) (n : ℤ) :
    IsIso ((coH J n).map (F.reduceHom (p.patch_ok A) H)) := by
  have := block_iso F A H sub k
  exact (homologyFunctor _ _ n).map_isIso _

lemma star_steady {D : Type*} [Category* D] [Abelian D] {W : Raw p D} {U : p.Plays ⥤ C}
    (F : FaceLimit (U ⋙ Pro.const)) (test : StarTests W U)
    {r} (h : StableOn W r ↑J) (l : I ⊆ J) (n : ℤ) (hn : n+2 ≤ I.card) :
    Steady l n F.diagram := by
  have t := test.post Pro.const
  have s := t.stable h
  let H : FaceLimit (p.block J U ⋙ Pro.const) :=
    FaceLimit.chosen s.stage.domain s.regular.subdiv
  have e : Steady l n H.diagram :=
    ⟨H.isIso_faceRes_H s 0 l le_rfl n (by omega),
      H.constant s le_rfl 0 n (by have := Finset.card_le_card l; omega)⟩
  have := block_isoH F J H t.toSubdivision (le_refl (J : Set ℝ)) n
  have := block_isoH F J H t.toSubdivision (Finset.coe_subset.mpr l) n
  exact Holds.from' e _ _ ((resH l n).naturality (F.reduceHom (p.patch_ok J) H)).symm

lemma co_iso_π (D : Finset ℝ ⥤ C) (J : Finset ℝ) :
    IsIso (((co J).obj D).homologyπ 1) := by
  have z : IsZero (((co J).obj D).X 0) := by
    rw [IsZero.iff_id_eq_zero]
    refine faceCochain.π_ext _ _ _ fun i e => ?_
    have := Finset.card_pos.mpr i.prop.2
    omega
  exact ((co J).obj D).isIso_homologyπ 0 1 (by simp) (z.eq_of_src ..)

/-! ## γ sequence -/

namespace Valid

variable {X Y : Raw p C} (x : Valid X)

def Γ : FaceLimit x.γ :=
  FaceLimit.chosen p.stage.domain x.γ_tests.toSubdivision

def KΓ := x.K.map x.Γ x.kγ

def ΓZ := x.Γ.map x.Z x.γz

lemma Γ_ses : IsSES x.KΓ x.ΓZ :=
  x.K.isSES x.Γ x.Z x.k_tests.regular x.γ_tests.toSubdivision
    (x.z_tests.post Pro.const).toSubdivision x.γ_ses

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
