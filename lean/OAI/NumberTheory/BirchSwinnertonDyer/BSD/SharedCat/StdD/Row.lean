module
public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Comparison of Hom exact sequences

A little five lemma across a triangulated functor. Includes
one-sided chases useful for arguments by effacement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Limits Pretriangulated

namespace BSD.SharedCat.StdD

variable {C D : Type*} [Category* C] [Category* D]

/-- Full faithfulness at an object pair. -/
abbrev Good (F : C ⥤ D) (X Y : C) : Prop :=
  Function.Bijective (F.map (X := X) (Y := Y))

lemma good_iso (F : C ⥤ D) {X Y X' Y' : C} (e : X ≅ X') (i : Y ≅ Y')
    (h : Good F X' Y') :
    Good F X Y := by
  constructor
  · intro f g eq
    rw [← cancel_epi e.inv, ← cancel_mono i.hom]
    apply h.injective
    simp only [F.map_comp, eq]
  · intro f
    obtain ⟨g, t⟩ := h.surjective (F.map e.inv ≫ f ≫ F.map i.hom)
    refine ⟨e.hom ≫ g ≫ i.inv, ?_⟩
    rw [F.map_comp, F.map_comp, t, assoc, ← F.map_comp_assoc, e.hom_inv_id,
      F.map_id, id_comp, assoc, ← F.map_comp, i.hom_inv_id, F.map_id, comp_id]

lemma good_iff [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] (X Y : C) :
    Good F X Y ↔
      (∀ (f : X ⟶ Y), F.map f = 0 → f = 0) ∧ Function.Surjective (F.map (X := X) (Y := Y)) := by
  constructor
  · exact fun h => ⟨fun f t => h.injective (t.trans (F.map_zero X Y).symm), h.surjective⟩
  · exact fun h => ⟨fun {f g} t => sub_eq_zero.mp (h.1 _ (by rw [F.map_sub, t, sub_self])), h.2⟩

variable [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {A B L R P X : C}

/-- Two consecutive arrows. -/
def Step (f : A ⟶ B) (g : B ⟶ L) : Prop :=
  ∃ δ, Triangle.mk f g δ ∈ distTriang C

lemma step (T : Triangle C) (h : T ∈ distTriang C) : Step T.mor₁ T.mor₂ :=
  ⟨T.mor₃, h⟩

namespace Step

variable {f : A ⟶ B} {g : B ⟶ L}

@[reassoc]
lemma zero (h : Step f g) : f ≫ g = 0 := by
  obtain ⟨δ, h⟩ := h; exact comp_distTriang_mor_zero₁₂ _ h

lemma desc (h : Step f g) (y : B ⟶ X) (z : f ≫ y = 0) : ∃ t, y = g ≫ t := by
  obtain ⟨δ, h⟩ := h; exact Triangle.yoneda_exact₂ _ h y z

lemma lift (h : Step f g) (y : X ⟶ B) (z : y ≫ g = 0) : ∃ t, y = t ≫ f := by
  obtain ⟨δ, h⟩ := h; exact Triangle.coyoneda_exact₂ _ h y z

end Step

variable [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

variable {w : P ⟶ A} {u : A ⟶ B} {v : B ⟶ L} {s : L ⟶ R}

lemma Step.map (h : Step u v) : Step (F.map u) (F.map v) := by
  obtain ⟨δ, h⟩ := h
  exact step _ (F.map_distinguished _ h)

variable {F}

lemma inj_left (e : Step u v) (e' : Step v s) (hl : Good F L X) (hr : Good F R X)
    (y : B ⟶ X) (z : u ≫ y = 0) (a : F.map y = 0) :
    y = 0 := by
  obtain ⟨t, rfl⟩ := e.desc y z
  rw [F.map_comp] at a
  obtain ⟨t', b⟩ := (e'.map F).desc _ a
  obtain ⟨r, rfl⟩ := hr.surjective t'
  rw [hl.injective (b.trans (F.map_comp ..).symm), e'.zero_assoc, zero_comp]

lemma surj_left (e : Step u v) (hl : Good F L X)
    (y : F.obj B ⟶ F.obj X) (z : F.map u ≫ y = 0) :
    ∃ g, F.map g = y := by
  obtain ⟨t, rfl⟩ := (e.map F).desc y z
  obtain ⟨r, rfl⟩ := hl.surjective t
  exact ⟨_, F.map_comp ..⟩

lemma five_left (d : Step w u) (e : Step u v) (e' : Step v s)
    (hp : Good F P X) (ha : Good F A X) (hl : Good F L X) (hr : Good F R X) :
    Good F B X := by
  rw [good_iff]
  constructor
  · intro y z
    apply inj_left e e' hl hr y _ z
    apply ha.injective
    rw [F.map_comp, z, comp_zero, F.map_zero]
  · intro y
    obtain ⟨a, t⟩ := ha.surjective (F.map u ≫ y)
    obtain ⟨g, rfl⟩ := d.desc a (hp.injective (by
      rw [F.map_comp, t, (d.map F).zero_assoc, zero_comp, F.map_zero]))
    obtain ⟨g', t'⟩ := surj_left e hl (y - F.map g) (by
      rw [Preadditive.comp_sub, ← F.map_comp, t, sub_self])
    exact ⟨g' + g, by rw [F.map_add, t', sub_add_cancel]⟩

lemma inj_right (d : Step w u) (e : Step u v) (hp : Good F X P) (ha : Good F X A)
    (y : X ⟶ B) (z : y ≫ v = 0) (b : F.map y = 0) :
    y = 0 := by
  obtain ⟨t, rfl⟩ := e.lift y z
  rw [F.map_comp] at b
  obtain ⟨t', a⟩ := (d.map F).lift _ b
  obtain ⟨r, rfl⟩ := hp.surjective t'
  rw [ha.injective (a.trans (F.map_comp ..).symm), assoc, d.zero, comp_zero]

lemma surj_right (e : Step u v) (ha : Good F X A)
    (y : F.obj X ⟶ F.obj B) (z : y ≫ F.map v = 0) :
    ∃ g, F.map g = y := by
  obtain ⟨t, rfl⟩ := (e.map F).lift y z
  obtain ⟨r, rfl⟩ := ha.surjective t
  exact ⟨_, F.map_comp ..⟩

lemma five_right (d : Step w u) (e : Step u v) (e' : Step v s)
    (hp : Good F X P) (ha : Good F X A) (hl : Good F X L) (hr : Good F X R) :
    Good F X B := by
  rw [good_iff]
  constructor
  · intro y z
    apply inj_right d e hp ha y _ z
    apply hl.injective
    rw [F.map_comp, z, zero_comp, F.map_zero]
  · intro y
    obtain ⟨l, t⟩ := hl.surjective (y ≫ F.map v)
    obtain ⟨g, rfl⟩ := e'.lift l (hr.injective (by
      rw [F.map_comp, t, assoc, (e'.map F).zero, comp_zero, F.map_zero]))
    obtain ⟨g', t'⟩ := surj_right e ha (y - F.map g) (by
      rw [Preadditive.sub_comp, ← F.map_comp, t, sub_self])
    exact ⟨g' + g, by rw [F.map_add, t', sub_add_cancel]⟩

/-- Closure across a triangle, given closure also at the adjacent
shifts. -/
def Across (Q : C → Prop) : Prop :=
  ∀ (T : Triangle C), T ∈ distTriang C →
    Q (T.obj₃⟦(-1 : ℤ)⟧) → Q T.obj₁ → Q T.obj₃ → Q (T.obj₁⟦(1 : ℤ)⟧) → Q T.obj₂

variable (F)

lemma across_left (X : C) : Across (fun Y => Good F Y X) :=
  fun T h => five_left (step _ (inv_rot_of_distTriang T h))
    (step T h) (step _ (rot_of_distTriang T h))

lemma across_right (X : C) : Across (Good F X) :=
  fun T h => five_right (step _ (inv_rot_of_distTriang T h))
    (step T h) (step _ (rot_of_distTriang T h))

/-- Build the middle term upstairs (for range arguments). -/
lemma glue (T : Triangle D) (h : T ∈ distTriang D)
    (e : F.obj A ≅ T.obj₁) (i : F.obj L ≅ T.obj₃)
    (g : Good F L (A⟦(1 : ℤ)⟧)) :
    ∃ (Y : C) (a : A ⟶ Y) (b : Y ⟶ L) (δ : L ⟶ _),
      Triangle.mk a b δ ∈ distTriang C ∧ Nonempty (F.obj Y ≅ T.obj₂) := by
  let s : F.obj (A⟦(1 : ℤ)⟧) ≅ (F.obj A)⟦(1 : ℤ)⟧ := (F.commShiftIso (1 : ℤ)).app A
  let t := (shiftFunctor D (1 : ℤ)).mapIso e
  obtain ⟨δ, d⟩ := g.surjective (i.hom ≫ T.mor₃ ≫ t.inv ≫ s.inv)
  obtain ⟨Y, a, b, h'⟩ := distinguished_cocone_triangle₂ δ
  refine ⟨Y, a, b, δ, h', ⟨Triangle.π₂.mapIso (isoTriangleOfIso₁₃ _ _
    (F.map_distinguished _ h') h e i ?_)⟩⟩
  change (F.map δ ≫ s.hom) ≫ t.hom = i.hom ≫ T.mor₃
  rw [d, assoc, assoc, assoc, assoc, s.inv_hom_id_assoc, t.inv_hom_id, comp_id]

end BSD.SharedCat.StdD

end OAI.NumberTheory.BirchSwinnertonDyer
