module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire.Entire


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits BSD.P3.Vol

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [HasTower C]
    {X Y Z : EntCat C}

/-- Object for every speed; log radii go into the maps. -/
abbrev stage (X : EntCat C) : Entire C :=
  Entire.of X.seq.base.tower

variable [Linear ℝ C]

/-- Operator realized from speed `s` to speed `t`. -/
def Acts (f : X ⟶ Y) (s t : Speed) (g : stage X ⟶ stage Y) : Prop :=
  Emits f.mat (X.seq.level s) (Y.seq.level t) g.series

variable {s t u : Speed}

namespace Acts

variable {f f' : X ⟶ Y} {g g' : stage X ⟶ stage Y}

lemma emits (h : Acts f s t g) : Emits f.mat (X.seq.level s) (Y.seq.level t) g.series := h

lemma unique (h : Acts f s t g) (h' : Acts f s t g') : g = g' :=
  Entire.ext (h.emits.unique h'.emits)

lemma unique_of_eq (h : Acts f s t g) (h' : Acts f' s t g') (he : f = f') :
    g = g' := by subst f'; exact h.unique h'

lemma zero : Acts (0 : X ⟶ Y) s t 0 := Emits.zero

lemma id : Acts (𝟙 X) s s (𝟙 _) := Emits.id

lemma add (h : Acts f s t g) (h' : Acts f' s t g') :
    Acts (f + f') s t (g + g') :=
  h.emits.add h'.emits

lemma neg (h : Acts f s t g) :
    Acts (-f) s t (-g) :=
  h.emits.neg

lemma sub (h : Acts f s t g) (h' : Acts f' s t g') :
    Acts (f - f') s t (g - g') :=
  h.emits.sub h'.emits

lemma smul {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    (h : Acts f s t g) (a : 𝕜) : Acts (a • f) s t (a • g) :=
  h.emits.smul a

lemma comp [TowerClosed C] {k : Y ⟶ Z} {m : stage Y ⟶ stage Z}
    (h : Acts f s t g) (h' : Acts k t u m) :
    Acts (f ≫ k) s u (g ≫ m) :=
  h.emits.comp h'.emits

end Acts

variable [CostLinear ℝ C] [TowerCost C]

section

variable {A B : DSeq (Formal C)} {M : Mat A B} {p : A.ι → ℝ} {q : B.ι → ℝ}

/-- Entire operator emitted by a decaying matrix. -/
def Decays.operator (h : EDecays M p q) :
    Entire.of A.base.tower ⟶ Entire.of B.base.tower :=
  ⟨M.emit p q, h.isEntire_emit⟩

@[simp] lemma Decays.operator_series (h : EDecays M p q) :
    h.operator.series = M.emit p q :=
  rfl

lemma Decays.acts {f : X ⟶ Y} (h : EDecays f.mat (X.seq.level s) (Y.seq.level t)) :
    Acts f s t h.operator :=
  h.emits

end

lemma MatSystem.Hom.eventually_acts (f : X ⟶ Y) (s : Speed) :
    ∀ᶠ t in Filter.atTop, ∃ g, Acts f s t g :=
  (f.eventually_decays s).mono fun _ h => ⟨_, h.acts⟩

lemma MatSystem.Hom.exists_acts (f : X ⟶ Y) (s : Speed) :
    ∃ t g, Acts f s t g :=
  (f.eventually_acts s).exists

section

variable {p q : X.seq.ι → ℝ}

def widen (X : EntCat C) {p q : X.seq.ι → ℝ} (h : p ≤ q) :
    stage X ⟶ stage X :=
  Entire.const (Tame.of_ocost_zero (ocost_inc (X := X.seq.base) h))

lemma widen_series (h : p ≤ q) :
    (widen X h).series = Formal.const ((Mat.id X.seq.base).emit p q) :=
  rfl

lemma emits_widen (h : p ≤ q) :
    Emits (Mat.id X.seq) p q (widen X h).series := by
  have e := (emits_inc (X := X.seq.base) h).formal
  rw [Mat.formal_id] at e
  exact e

instance widen_mono (h : p ≤ q) : Mono (widen X h) where
  right_cancellation {_ f g} e := by
    have := (emits_widen h).id_mono
    exact Entire.ext ((cancel_mono (widen X h).series).mp (congrArg Entire.Hom.series e))

end

def raise (X : EntCat C) (h : s ≤ t) : stage X ⟶ stage X :=
  widen X (X.seq.level_mono h)

lemma acts_raise (X : EntCat C) (h : s ≤ t) :
    Acts (𝟙 X) s t (Depth.raise X h) :=
  emits_widen (X.seq.level_mono h)

instance (h : s ≤ t) : Mono (raise X h) := widen_mono _

@[simp] lemma raise_refl (X : EntCat C) (s : Speed) :
    raise X (le_refl s) = 𝟙 _ :=
  (acts_raise X _).unique .id

@[reassoc] lemma raise_comp (X : EntCat C) (h : s ≤ t) (h' : t ≤ u) :
    raise X h ≫ raise X h' = raise X (h.trans h') :=
  ((acts_raise X h).comp (acts_raise X h')).unique_of_eq (acts_raise X _) (Category.id_comp _)

variable {f : X ⟶ Y} {g : stage X ⟶ stage Y}

lemma Acts.pre (h : Acts f s t g) (e : u ≤ s) :
    Acts f u t (raise X e ≫ g) := by
  simpa using (acts_raise X e).comp h

lemma Acts.post (h : Acts f s t g) (e : t ≤ u) :
    Acts f s u (g ≫ raise Y e) := by
  simpa using h.comp (acts_raise Y e)

@[reassoc] lemma Acts.square {v : Speed} {g' : stage X ⟶ stage Y}
    (h : Acts f s t g) (h' : Acts f u v g')
    (e : s ≤ u) (e' : t ≤ v) :
    raise X e ≫ g' = g ≫ raise Y e' :=
  (h'.pre e).unique (h.post e')

/-- Stages as a directed system. -/
@[instance_reducible] def stages (X : EntCat C) : Speed ⥤ Entire C where
  obj _ := stage X
  map e := raise X (leOfHom e)
  map_id s := raise_refl X s
  map_comp _ _ := (raise_comp ..).symm

@[simp] lemma stages_obj (X : EntCat C) (s : Speed) :
    (stages X).obj s = stage X := rfl

@[simp] lemma stages_map (X : EntCat C) (e : s ⟶ t) :
    (stages X).map e = raise X (leOfHom e) := rfl

variable {D : Type*} [Category* D] [HasColimitsOfShape Speed D]
    (F : Entire C ⥤ D)

namespace GrowthAux

lemma exists_component (f : X ⟶ Y) (s : Speed) :
    ∃ k : F.obj (stage X) ⟶ colimit (stages Y ⋙ F),
      ∀ {t} {g}, Acts f s t g → k = F.map g ≫ colimit.ι (stages Y ⋙ F) t := by
  have w {t u : Speed} (e : t ≤ u) :
      F.map (raise Y e) ≫ colimit.ι (stages Y ⋙ F) u = colimit.ι (stages Y ⋙ F) t :=
    colimit.w (stages Y ⋙ F) (homOfLE e)
  obtain ⟨t,g,h⟩ := f.exists_acts s
  refine ⟨F.map g ≫ colimit.ι (stages Y ⋙ F) t, fun {u} {g'} h' => ?_⟩
  rw [← w (le_max_left t u), ← Category.assoc, ← F.map_comp,
      (h.post (le_max_left t u)).unique (h'.post (le_max_right t u)),
      F.map_comp, Category.assoc, w]

lemma exists_map (f : X ⟶ Y) :
    ∃ k : colimit (stages X ⋙ F) ⟶ colimit (stages Y ⋙ F),
      ∀ {s t} {g}, Acts f s t g →
        colimit.ι (stages X ⋙ F) s ≫ k = F.map g ≫ colimit.ι (stages Y ⋙ F) t := by
  choose k hk using exists_component F f
  refine ⟨colimit.desc _ ⟨_, ⟨k, ?_⟩⟩, ?_⟩
  · intro s u e
    change F.map (raise X (leOfHom e)) ≫ k u = k s ≫ 𝟙 _
    obtain ⟨t,g,h⟩ := f.exists_acts u
    rw [Category.comp_id, hk u h, ← Category.assoc, ← F.map_comp, hk s (h.pre (leOfHom e))]
  · intro s t g h
    erw [colimit.ι_desc]
    exact hk s h

end GrowthAux

open GrowthAux in
/-- Union of growth levels after realizing by `F`. -/
def growth : EntCat C ⥤ D where
  obj X := colimit (stages X ⋙ F)
  map f := (exists_map F f).choose
  map_id X := by
    refine colimit.hom_ext (fun s => ?_)
    rw [(exists_map F _).choose_spec Acts.id, F.map_id, Category.id_comp, Category.comp_id]
  map_comp f f' := by
    refine colimit.hom_ext (fun s => ?_)
    obtain ⟨t,g,h⟩ := f.exists_acts s
    obtain ⟨u,g',h'⟩ := f'.exists_acts t
    erw [(exists_map F _).choose_spec (h.comp h'), ← Category.assoc,
        (exists_map F _).choose_spec h, Category.assoc,
        (exists_map F _).choose_spec h', F.map_comp, Category.assoc]

/-- Canonical map into the union. -/
def growthι (X : EntCat C) (s : Speed) : F.obj (stage X) ⟶ (growth F).obj X :=
  colimit.ι (stages X ⋙ F) s

/-- The universal cocone for `growth`. -/
def growthCocone (X : EntCat C) : Cocone (stages X ⋙ F) where
  pt := (growth F).obj X
  ι := ⟨growthι F X, (colimit.cocone (stages X ⋙ F)).ι.naturality⟩

def growthColimit (X : EntCat C) : IsColimit (growthCocone F X) :=
  colimit.isColimit (stages X ⋙ F)

@[simp] lemma growthCocone_pt (X : EntCat C) :
    (growthCocone F X).pt = (growth F).obj X := rfl

@[simp] lemma growthCocone_ι_app (X : EntCat C) (s : Speed) :
    (growthCocone F X).ι.app s = growthι F X s := rfl

@[reassoc (attr := simp)]
lemma growthι_raise (X : EntCat C) (e : s ≤ t) :
    F.map (raise X e) ≫ growthι F X t = growthι F X s :=
  colimit.w (stages X ⋙ F) (homOfLE e)

@[reassoc]
lemma Acts.naturality (h : Acts f s t g) :
    growthι F X s ≫ (growth F).map f = F.map g ≫ growthι F Y t :=
  (GrowthAux.exists_map F _).choose_spec h

lemma growth_ext {A : D} {p q : (growth F).obj X ⟶ A}
    (h : ∀ s, growthι F X s ≫ p = growthι F X s ≫ q) : p = q :=
  (growthColimit F X).hom_ext h

section

variable (X : EntCat C) {A : D} (p : Speed → (F.obj (stage X) ⟶ A))
    (h : ∀ {s t} (e : s ≤ t), F.map (raise X e) ≫ p t = p s)

include h

def growthDesc : (growth F).obj X ⟶ A :=
  (growthColimit F X).desc ⟨A, ⟨p, by
    intro s t e
    change F.map (raise X (leOfHom e)) ≫ p t = p s ≫ 𝟙 A
    rw [Category.comp_id, h]
  ⟩⟩

@[reassoc (attr := simp)] lemma growthι_desc (s : Speed) :
    growthι F X s ≫ growthDesc F X p h = p s := by
  rw [growthDesc]
  exact (growthColimit F X).fac _ s

end

instance [Preadditive D] [F.Additive] : (growth F).Additive where
  map_add {X Y f f'} := by
    refine growth_ext F fun s => ?_
    obtain ⟨t, ⟨_,h⟩, ⟨_,h'⟩⟩ := ((f.eventually_acts s).and (f'.eventually_acts s)).exists
    rw [Preadditive.comp_add, h.naturality, h'.naturality, (h.add h').naturality,
        F.map_add, Preadditive.add_comp]

instance [Preadditive D] {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    [Linear 𝕜 D] [F.Linear 𝕜] : (growth F).Linear 𝕜 where
  map_smul f a := by
    refine growth_ext F fun s => ?_
    obtain ⟨_,_,h⟩ := f.exists_acts s
    rw [Linear.comp_smul, h.naturality, (h.smul a).naturality, F.map_smul, Linear.smul_comp]

section

variable {F} {G H : Entire C ⥤ D}

/-- Change of realization functor. -/
def growthMap (η : F ⟶ G) : growth F ⟶ growth G where
  app X := growthDesc F X (fun s => η.app (stage X) ≫ growthι G X s)
    (fun e => by rw [η.naturality_assoc, growthι_raise])
  naturality X Y f := by
    refine growth_ext F fun s => ?_
    obtain ⟨_,_,h⟩ := f.exists_acts s
    rw [growthι_desc_assoc, h.naturality_assoc, growthι_desc, Category.assoc,
        h.naturality, η.naturality_assoc]

@[reassoc] lemma growthι_map (η : F ⟶ G) (X : EntCat C) (s : Speed) :
    growthι F X s ≫ (growthMap η).app X = η.app (stage X) ≫ growthι G X s :=
  by simp [growthMap]

@[simp] lemma growthMap_id :
    growthMap (𝟙 F) = 𝟙 _ := by
  ext X
  refine growth_ext F fun s => ?_
  simp [growthι_map]

@[simp] lemma growthMap_comp (η : F ⟶ G) (ε : G ⟶ H) :
    growthMap (η ≫ ε) = growthMap η ≫ growthMap ε := by
  ext X
  refine growth_ext F fun s => ?_
  simp [growthι_map, growthι_map_assoc]

def growthIso (e : F ≅ G) : growth F ≅ growth G where
  hom := growthMap e.hom
  inv := growthMap e.inv
  hom_inv_id := by rw [← growthMap_comp, e.hom_inv_id, growthMap_id]
  inv_hom_id := by rw [← growthMap_comp, e.inv_hom_id, growthMap_id]

end


lemma growth_epi_of_stages (f : X ⟶ Y)
    (h : ∀ t, ∃ s g, Acts f s t g ∧ Epi (F.map g)) : Epi ((growth F).map f) where
  left_cancellation {_ p q} he := by
    refine growth_ext F fun t => ?_
    obtain ⟨s,g,hg,hg'⟩ := h t
    rw [← cancel_epi (F.map g), ← hg.naturality_assoc, ← hg.naturality_assoc, he]

section DepthZero

variable (h : ∀ x, X.seq.d x = 0)

include h

lemma raise_eq_id_of_zero (e : s ≤ t) : raise X e = 𝟙 _ := by
  refine (acts_raise X e).unique ?_
  have hl : X.seq.level s = X.seq.level t := by funext; simp [Shape.level, h]
  rw [Acts, hl]
  exact Emits.id

lemma growthι_eq_of_zero (s t : Speed) : growthι F X s = growthι F X t := by
  rw [← growthι_raise F X (le_max_left s t), ← growthι_raise F X (le_max_right s t),
    raise_eq_id_of_zero h, raise_eq_id_of_zero h]

lemma isIso_growthι_of_zero (s : Speed) : IsIso (growthι F X s) := by
  have hw : ∀ {s t} (e : s ≤ t), F.map (raise X e) ≫ 𝟙 _ = 𝟙 _ := by
    intro _ _ e; simp [raise_eq_id_of_zero h]
  refine ⟨growthDesc F X (fun _ => 𝟙 _) hw, ?_, ?_⟩
  · simp
  · refine growth_ext F fun t => ?_
    rw [growthι_desc_assoc, Category.id_comp, Category.comp_id]
    exact growthι_eq_of_zero F h s t

end DepthZero

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
