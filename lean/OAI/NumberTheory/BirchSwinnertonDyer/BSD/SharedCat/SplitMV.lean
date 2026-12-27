module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Universally bicartesian squares via contracting homotopy

A convenient certificate that a square stays bicartesian after any
additive functor is a contracting homotopy on its three-term complex.
Here `SplitMV` denotes existence of such a homotopy, stated in coordinates;
does not presume the binary biproduct exists.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits Preadditive

variable {C D : Type*} [Category* C] [Category* D]
  {X Y Z T : C} {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ T} {k : Z ⟶ T}

section
variable [Preadditive C] [Preadditive D]

/-- Contractible Mayer–Vietoris square. This says the square commutes, and
the identity on the complex with differentials (f, −g) and (h, k) is
null-homotopic. Thus (c, −d) and (a, b) give the contracting homotopy. -/
structure SplitMV (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ T) (k : Z ⟶ T) : Prop where
  w : f ≫ h = g ≫ k
  homotopy : ∃ a b c d,
    a ≫ h + b ≫ k = 𝟙 _ ∧
    f ≫ c + g ≫ d = 𝟙 _ ∧
    c ≫ f + h ≫ a = 𝟙 _ ∧
    d ≫ g + k ≫ b = 𝟙 _ ∧
    c ≫ g = h ≫ b ∧
    d ≫ f = k ≫ a

namespace SplitMV

attribute [reassoc] w

variable (s : SplitMV f g h k)
include s

lemma flip : SplitMV g f k h := by
  obtain ⟨a,b,c,d,e₁,e₂,e₃,e₄,e₅,e₆⟩ := s.homotopy
  exact ⟨s.w.symm,b,a,d,c,(add_comm ..).trans e₁,(add_comm ..).trans e₂,e₄,e₃,e₆,e₅⟩

lemma op : SplitMV h.op k.op f.op g.op := by
  obtain ⟨a,b,c,d,e₁,e₂,e₃,e₄,e₅,e₆⟩ := s.homotopy
  refine ⟨Quiver.Hom.unop_inj s.w, c.op,d.op,a.op,b.op,Quiver.Hom.unop_inj e₂,
    Quiver.Hom.unop_inj e₁,(add_comm ..).trans (Quiver.Hom.unop_inj e₃),
    (add_comm ..).trans (Quiver.Hom.unop_inj e₄),
    Quiver.Hom.unop_inj e₆.symm,Quiver.Hom.unop_inj e₅.symm⟩

lemma span : ∃ a b, a ≫ h + b ≫ k = 𝟙 _ := by
  obtain ⟨a,b,_,_,e,_⟩ := s.homotopy
  exact ⟨a,b,e⟩

lemma detect : ∃ c d, f ≫ c + g ≫ d = 𝟙 _ := by
  obtain ⟨_,_,c,d,_,e,_⟩ := s.homotopy
  exact ⟨c,d,e⟩

lemma isPushout : IsPushout f g h k := by
  obtain ⟨a,b,c,d,e,_,eY,eZ,eYZ,eZY⟩ := s.homotopy
  refine .mk' s.w ?_ ?_
  · intro A l m bl br
    rw [← Category.id_comp l, ← Category.id_comp m, ← e, add_comp, add_comp,
        Category.assoc, Category.assoc b k l, bl, br]
    simp only [Category.assoc]
  · intro A l m w
    refine ⟨a ≫ l + b ≫ m, ?_, ?_⟩
    · rw [comp_add, ← Category.assoc, ← Category.assoc h b, ← eYZ, Category.assoc c,
          ← w, ← Category.assoc c, ← add_comp, add_comm, eY, Category.id_comp]
    · rw [comp_add, ← Category.assoc, ← Category.assoc k b, ← eZY, Category.assoc d,
          w, ← Category.assoc d, ← add_comp, eZ, Category.id_comp]

lemma isPullback : IsPullback f g h k :=
  s.op.isPushout.unop.flip

lemma isIso_cokernel [HasCokernel f] [HasCokernel k] :
    IsIso (cokernel.map _ _ _ _ s.w) :=
  isIso_cokernel_map_of_isPushout s.isPushout

lemma isIso_kernel [HasKernel f] [HasKernel k] :
    IsIso (kernel.map _ _ _ _ s.w) :=
  isIso_kernel_map_of_isPullback s.isPullback

lemma map (F : C ⥤ D) [F.Additive] :
    SplitMV (F.map f) (F.map g) (F.map h) (F.map k) := by
  obtain ⟨a,b,c,d,e₁,e₂,e₃,e₄,e₅,e₆⟩ := s.homotopy
  refine ⟨?_,F.map a,F.map b,F.map c,F.map d,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [← F.map_comp, ← F.map_add, s.w, e₁,e₂,e₃,e₄,e₅,e₆,F.map_id]

omit s in
lemma of_map (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    (m : SplitMV (F.map f) (F.map g) (F.map h) (F.map k)) :
    SplitMV f g h k := by
  obtain ⟨a,b,c,d,e₁,e₂,e₃,e₄,e₅,e₆⟩ := m.homotopy
  refine ⟨?_,F.preimage a,F.preimage b,F.preimage c,F.preimage d,?_,?_,?_,?_,?_,?_⟩
  all_goals apply F.map_injective
  all_goals simp only [F.map_add,F.map_comp,F.map_id,F.map_preimage,m.w,e₁,e₂,e₃,e₄,e₅,e₆]

lemma of_iso {X' Y' Z' T' : C} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'} {h' : Y' ⟶ T'} {k' : Z' ⟶ T'}
    (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') (t : T ≅ T')
    (ef : f ≫ y.hom = x.hom ≫ f')
    (eg : g ≫ z.hom = x.hom ≫ g')
    (eh : h ≫ t.hom = y.hom ≫ h')
    (ek : k ≫ t.hom = z.hom ≫ k') : SplitMV f' g' h' k' := by
  rw [show f' = x.inv ≫ f ≫ y.hom by rw [ef, Iso.inv_hom_id_assoc],
      show g' = x.inv ≫ g ≫ z.hom by rw [eg, Iso.inv_hom_id_assoc],
      show h' = y.inv ≫ h ≫ t.hom by rw [eh, Iso.inv_hom_id_assoc],
      show k' = z.inv ≫ k ≫ t.hom by rw [ek, Iso.inv_hom_id_assoc]]
  obtain ⟨a,b,c,d,e₁,e₂,e₃,e₄,e₅,e₆⟩ := s.homotopy
  refine ⟨?_,t.inv ≫ a ≫ y.hom,t.inv ≫ b ≫ z.hom,y.inv ≫ c ≫ x.hom,z.inv ≫ d ≫ x.hom,
    ?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_add]
  · rw [s.w_assoc]
  · rw [← Category.assoc, ← Category.assoc, ← add_comp, e₁, Category.id_comp, Iso.inv_hom_id]
  · rw [← Category.assoc, ← Category.assoc, ← add_comp, e₂, Category.id_comp, Iso.inv_hom_id]
  · rw [← Category.assoc, ← Category.assoc, ← add_comp, e₃, Category.id_comp, Iso.inv_hom_id]
  · rw [← Category.assoc, ← Category.assoc, ← add_comp, e₄, Category.id_comp, Iso.inv_hom_id]
  · rw [← Category.assoc c, e₅, Category.assoc]
  · rw [← Category.assoc d, e₆, Category.assoc]

omit s

lemma of_pushout (p : IsPushout f g h k) (hf : IsSplitMono f) : SplitMV f g h k := by
  obtain ⟨⟨c,hc⟩⟩ := hf.exists_splitMono
  let a := p.desc (𝟙 _ - c ≫ f) 0 (by
    rw [comp_sub, Category.comp_id, ← Category.assoc, hc, Category.id_comp, sub_self, comp_zero])
  let b := p.desc (c ≫ g) (𝟙 _) (by
    rw [← Category.assoc, hc, Category.id_comp, Category.comp_id])
  have ha : h ≫ a = _ := p.inl_desc ..
  have ka : k ≫ a = _ := p.inr_desc ..
  have hb : h ≫ b = _ := p.inl_desc ..
  have kb : k ≫ b = _ := p.inr_desc ..
  refine ⟨p.w, a, b, c, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine p.hom_ext ?_ ?_
    · rw [Category.comp_id, comp_add, ← Category.assoc, ← Category.assoc h b,
          ha, hb, sub_comp, Category.id_comp, Category.assoc, p.w, Category.assoc, sub_add_cancel]
    · rw [Category.comp_id, comp_add, ← Category.assoc, ← Category.assoc k b,
          ka, kb, zero_comp, zero_add, Category.id_comp]
  · rw [hc, comp_zero, add_zero]
  · rw [ha, add_sub_cancel]
  · rw [kb, zero_comp, zero_add]
  · rw [hb]
  · rw [ka, zero_comp]

end SplitMV

end

variable [Abelian C]

/-- In a comparison of short exact rows, if the rows have the same
quotient and the top inclusion splits, the left square is split MV. -/
lemma SplitMV.of_ses {A A' : C} {p : Y ⟶ A} {q : T ⟶ A'}
    (e : A ≅ A') (top : IsSES f p) (bot : IsSES k q)
    (l : f ≫ h = g ≫ k) (r : p ≫ e.hom = h ≫ q)
    (hf : IsSplitMono f) : SplitMV f g h k := by
  obtain ⟨⟨c,hc⟩⟩ := hf.exists_splitMono
  have := bot.mono
  have := top.epi
  let t : A ⟶ Y := top.desc (𝟙 _ - c ≫ f) (by
    rw [comp_sub, Category.comp_id, ← Category.assoc, hc, Category.id_comp, sub_self])
  have pt : p ≫ t = _ := top.g_desc ..
  have tp : t ≫ p = 𝟙 _ := by
    rw [← cancel_epi p, ← Category.assoc, pt, sub_comp, Category.assoc, top.zero, comp_zero,
        sub_zero, Category.id_comp, Category.comp_id]
  let a : T ⟶ Y := q ≫ e.inv ≫ t
  have ka : k ≫ a = 0 := by dsimp [a]; rw [bot.zero_assoc, zero_comp]
  have ha : h ≫ a = 𝟙 _ - c ≫ f := by
    dsimp [a]; rw [← Category.assoc, ← r, Category.assoc, Iso.hom_inv_id_assoc, pt]
  let b : T ⟶ Z := bot.lift (𝟙 _ - a ≫ h) (by
    rw [sub_comp, Category.id_comp, Category.assoc, ← r]
    dsimp [a]
    rw [Category.assoc, Category.assoc, ← Category.assoc t, tp, Category.id_comp,
        Iso.inv_hom_id, Category.comp_id, sub_self])
  have bk : b ≫ k = _ := bot.lift_f ..
  refine ⟨l, a, b, c, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bk, add_sub_cancel]
  · rw [hc, comp_zero, add_zero]
  · rw [ha, add_sub_cancel]
  · rw [zero_comp, zero_add, ← cancel_mono k, Category.assoc, bk, comp_sub, Category.comp_id,
        ← Category.assoc, ka, zero_comp, sub_zero, Category.id_comp]
  · rw [← cancel_mono k, Category.assoc, Category.assoc, bk, comp_sub, Category.comp_id,
        ← Category.assoc h, ha, sub_comp, Category.id_comp, Category.assoc, l, sub_sub_cancel]
  · rw [ka, zero_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
