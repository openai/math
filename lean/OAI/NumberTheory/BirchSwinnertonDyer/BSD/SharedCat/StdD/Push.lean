module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Cut


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category _root_.HomologicalComplex HomologicalComplex

namespace BSD.SharedCat.StdD

abbrev send {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
  F.mapHomologicalComplex _

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {X Y Z : CochainComplex C ℤ}

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Full faithfulness on bounded derived categories. -/
def BddFF : Prop :=
  ∀ (a b : ℤ) (X Y : CochainComplex C ℤ)
    [X.IsGE a] [Y.IsGE a] [X.IsLE b] [Y.IsLE b],
    Function.Bijective (push F (X := X) (Y := Y))

/-- Essential image contains all bounded complexes with cohomology in
the ordinary essential image. -/
def BddRange : Prop :=
  ∀ (a b : ℤ) (K : CochainComplex D ℤ) [K.IsGE a] [K.IsLE b],
    (∀ i, F.essImage (K.homology i)) →
    ∃ X : CochainComplex C ℤ, X.IsGE a ∧ X.IsLE b ∧
      Nonempty (locD.obj ((send F).obj X) ≅ locD.obj K)

lemma sent_exact (i : ℤ) (h : X.ExactAt i) : ((send F).obj X).ExactAt i := by
  rw [exactAt_iff_isZero_homology]
  exact (F.map_isZero h.isZero_homology).of_iso (X.mapHomologyIso F i)

lemma sentLE (X : CochainComplex C ℤ) (n : ℤ) [X.IsLE n] : ((send F).obj X).IsLE n :=
  (CochainComplex.isLE_iff ..).mpr fun _ h => sent_exact F _ (X.exactAt_of_isLE n _ h)

lemma sentGE (X : CochainComplex C ℤ) (n : ℤ) [X.IsGE n] : ((send F).obj X).IsGE n :=
  (CochainComplex.isGE_iff ..).mpr fun _ h => sent_exact F _ (X.exactAt_of_isGE n _ h)

lemma keptGE (X : CochainComplex C ℤ) (m n : ℤ) [X.IsGE m] :
    (X.truncLE n).IsGE m := by
  refine (CochainComplex.isGE_iff ..).mpr fun i h => ?_
  rcases le_or_gt i n with l|l
  · have := X.quasiIsoAt_ιTruncLE n i l
    exact (exactAt_iff_of_quasiIsoAt (X.ιTruncLE n) i).mpr (X.exactAt_of_isGE m i h)
  exact (X.truncLE n).exactAt_of_isLE n i l

lemma isIso_cut_push (n : ℤ) (f : locD.obj X ⟶ locD.obj Y) (h : IsIso (cut n f)) :
    IsIso (cut n (push F f)) := by
  rw [isIso_cut_iff]
  intro i hi
  have := (isIso_cut_iff ..).mp h i hi
  rw [← isIso_comp_left_iff (X.mapHomologyIso F i).inv, ← push_coh]
  infer_instance

lemma push_lower_bijective (X : CochainComplex C ℤ) (n : ℤ) (Y : CochainComplex D ℤ)
    [Y.IsLE n] :
    Function.Bijective (fun g : locD.obj Y ⟶ _ => g ≫ push F (lower n X)) :=
  comp_bijective _ n (isIso_cut_push F _ _ ((isIso_cut_iff ..).mpr fun _ h => coh_lower _ _ h))

/-- Exact transport for cuts. -/
def cutPush (n : ℤ) (X : CochainComplex C ℤ) :
    locD.obj ((send F).obj (X.truncLE n)) ≅ locD.obj (((send F).obj X).truncLE n) :=
  have := sentLE F (X.truncLE n) n
  let s := push F (lower n X)
  let t := lower n ((send F).obj X)
  let a := (comp_lower_bijective _ _ n).surjective s
  let b := (push_lower_bijective F X n _).surjective t
  ⟨a.choose, b.choose,
    (push_lower_bijective ..).injective <| by
      change _ ≫ s = _ ≫ s
      rw [id_comp, assoc, b.choose_spec, a.choose_spec],
    (comp_lower_bijective ..).injective <| by
      change _ ≫ t = _ ≫ t
      rw [id_comp, assoc, a.choose_spec, b.choose_spec]⟩

@[reassoc]
lemma cutPush_lower (n : ℤ) (X : CochainComplex C ℤ) :
    (cutPush F n X).hom ≫ lower n _ = push F (lower n X) :=
  have := sentLE F (X.truncLE n) n
  (comp_lower_bijective _ _ n).surjective (push F (lower n X)) |>.choose_spec

@[reassoc]
lemma push_cut (f : locD.obj X ⟶ locD.obj Y) (n : ℤ) :
    push F (cut n f) ≫ (cutPush F n Y).hom =
      (cutPush F n X).hom ≫ cut n (push F f) := by
  have := sentLE F (X.truncLE n) n
  apply (comp_lower_bijective _ _ n).injective
  dsimp only
  rw [assoc, cutPush_lower, ← push_comp, cut_lower,
    assoc, cut_lower, cutPush_lower_assoc, push_comp]

section

variable (f : locD.obj ((send F).obj X) ⟶ locD.obj ((send F).obj Y)) (n : ℤ)

/-- The cut of an arrow between images, viewed between images. -/
def shipped : locD.obj ((send F).obj (X.truncLE n)) ⟶
    locD.obj ((send F).obj (Y.truncLE n)) :=
  (cutPush F n X).hom ≫ cut n f ≫ (cutPush F n Y).inv

@[reassoc]
lemma shipped_lower :
    shipped F f n ≫ push F (lower n Y) = push F (lower n X) ≫ f := by
  rw [shipped, assoc, assoc, ← cutPush_lower, Iso.inv_hom_id_assoc,
    cut_lower, cutPush_lower_assoc]

instance [IsIso f] : IsIso (shipped F f n) := by
  unfold shipped; infer_instance

lemma shipped_slope {m n : ℤ} (h : m ≤ n) :
    shipped F f m ≫ push F (slope Y h) = push F (slope X h) ≫ shipped F f n := by
  have := (X.truncLE m).isLE_of_le m n h
  have := sentLE F (X.truncLE m) n
  apply (push_lower_bijective F Y n _).injective
  dsimp only
  rw [assoc, ← push_comp _ (slope Y h), slope_lower, shipped_lower,
    assoc (push F (slope X h)), shipped_lower F f n, ← assoc (push F (slope X h)),
    ← push_comp F (slope X h), slope_lower]

end

namespace BddFF

variable {F} (hF : BddFF F) (a : ℤ) [X.IsGE a] [Y.IsGE a]
include hF a

lemma reflect (b : ℤ) [X.IsLE b] [Y.IsLE b]
    (f : locD.obj X ⟶ locD.obj Y) (h : IsIso (push F f)) : IsIso f := by
  obtain ⟨g, e⟩ := (hF a b _ _).surjective (inv (push F f))
  refine ⟨g, (hF a b X X).injective ?_, (hF a b Y Y).injective ?_⟩
  · rw [push_comp, push_id, e, IsIso.hom_inv_id]
  · rw [push_comp, push_id, e, IsIso.inv_hom_id]

variable (f : locD.obj ((send F).obj X) ⟶ locD.obj ((send F).obj Y)) (n : ℤ)

/-- For unbounded-above complexes in the source and a derived map
between their images, uniquely recover a derived map between their cuts. -/
def recover : locD.obj (X.truncLE n) ⟶ locD.obj (Y.truncLE n) :=
  have := keptGE X a n
  have := keptGE Y a n
  (hF a n _ _).surjective (shipped F f n) |>.choose

lemma push_recover : push F (hF.recover a f n) = shipped F f n :=
  have := keptGE X a n
  have := keptGE Y a n
  (hF a n _ _).surjective (shipped F f n) |>.choose_spec

instance [IsIso f] : IsIso (hF.recover a f n) := by
  have := keptGE X a n
  have := keptGE Y a n
  apply hF.reflect a n
  rw [push_recover]
  infer_instance

lemma recover_slope {m n : ℤ} (h : m ≤ n) :
    hF.recover a f m ≫ slope Y h = slope X h ≫ hF.recover a f n := by
  have := keptGE X a m
  have := keptGE Y a n
  have := (X.truncLE m).isLE_of_le m n h
  apply (hF a n _ _).injective
  rw [push_comp, push_comp, push_recover, push_recover]
  exact shipped_slope ..

end BddFF

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma push_push {E : Type*} [Category* E] [Abelian E]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (f : locD.obj X ⟶ locD.obj Y) :
    push (F ⋙ G) f = push G (push F f) := by
  obtain ⟨P, s, g, _, e⟩ := roof f
  rw [← cancel_epi (push (F ⋙ G) (locD.map s)), ← push_comp, e]
  have w (K : CochainComplex C ℤ) (i : P ⟶ K) :
      push (F ⋙ G) (locD.map i) = push G (push F (locD.map i)) := by
    rw [push_map, push_map, push_map]; rfl
  rw [w, w]
  erw [← push_comp, ← push_comp, e]

variable {F}

lemma BddFF.comp
    {E : Type*} [Category* E] [Abelian E]
    {G : D ⥤ E} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (h : BddFF F) (k : BddFF G) :
    BddFF (F ⋙ G) := by
  intro a b X Y _ _ _ _
  have p := h a b X Y
  have := sentLE F X b
  have := sentLE F Y b
  have := sentGE F X a
  have := sentGE F Y a
  rw [show push (F ⋙ G) = push G ∘ push F (X := X) (Y := Y) from
    funext fun f => push_push F G f]
  exact (k a b _ _).comp p

end BSD.SharedCat.StdD

end OAI.NumberTheory.BirchSwinnertonDyer
