import OAI.CategoryTheory.DG.DiagramLabelling

/-!
Comparisons that fix the labels form a displayed category over split diagrams. Pullback along the
strict diagram functor gives the category of strict lifts.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

variable {J : Type} [SmallCategory J] [HasProjections J]

structure LabelledComparison (X P : SplitDiagram J MarkedDG) where
  labelling : DiagramLabelling X ((DiagramLabelling.labels J).obj P)
  essentiallySurjective : labelling.EssentiallySurjective
  isoToInduced : P ≅ labelling.induced
  fixesLabels : ∀ x z, (isoToInduced.hom.app x).obj z = z

namespace LabelledComparison
variable {P X Y Z : SplitDiagram J MarkedDG}
  {a : LabelledComparison X P} {b : LabelledComparison Y P} {c : LabelledComparison Z P}
  {f : X ⟶ Y} {g : Y ⟶ Z}

lemma iso_app {f : X ⟶ Y} [IsIso f] (x : J) : IsIso (f.app x) :=
  inferInstanceAs (IsIso (((SplitDiagram.forget J MarkedDG).map f).app ⟨x⟩))

@[ext]
structure Hom (a : LabelledComparison X P) (b : LabelledComparison Y P) (f : X ⟶ Y) where
  labelling : a.labelling.Hom b.labelling f (𝟙 _)
  square : a.isoToInduced.hom ≫ labelling.induced = b.isoToInduced.hom

lemma Hom.iso_induced (u : a.Hom b f) : IsIso u.labelling.induced :=
  IsIso.of_isIso_fac_left u.square

lemma Hom.dk (u : a.Hom b f) (x : J) : MarkedDG.DKEquivalence (f.app x) := by
  have := u.iso_induced
  have := iso_app (f := u.labelling.induced) x
  exact (u.labelling.induced_dk a.essentiallySurjective b.essentiallySurjective x).mp
    (MarkedDG.dk_of_iso _)

def id' (a : LabelledComparison X P) {f : X ⟶ X} (e : f = 𝟙 _) : a.Hom a f :=
  ⟨a.labelling.id.cast e.symm
      rfl, by rw [DiagramLabelling.Hom.induced_cast, DiagramLabelling.induced_id, comp_id]⟩

def Hom.join (u : a.Hom b f) (v : b.Hom c g) {h} (e : f ≫ g = h) : a.Hom c h :=
  ⟨u.labelling.join v.labelling e rfl, by
    unfold DiagramLabelling.Hom.join
    rw [DiagramLabelling.Hom.induced_cast, DiagramLabelling.Hom.induced_comp, ← assoc, u.square, v.square]⟩

lemma Hom.total_id (a : LabelledComparison X P) {f : X ⟶ X} (e : f = 𝟙 _) :
    (a.id' e).labelling.total = 𝟙 _ := a.labelling.id.total_cast e.symm rfl

lemma Hom.total_join (u : a.Hom b f) (v : b.Hom c g) {h} (e : f ≫ g = h) :
    (u.join v e).labelling.total = u.labelling.total ≫ v.labelling.total :=
  u.labelling.total_join v.labelling e rfl

lemma Hom.total_ext {u v : a.Hom b f} (e : u.labelling.total = v.labelling.total) : u = v :=
  Hom.ext (DiagramLabelling.Hom.total_ext e)

def displayed (P : SplitDiagram J MarkedDG) : Displayed (SplitDiagram J MarkedDG) where
  Obj X := LabelledComparison X P
  Hom f a b := a.Hom b f
  id' a e := a.id' e
  comp' u v e := u.join v e
  id_comp' e u := Hom.total_ext (by rw [Hom.total_join, Hom.total_id, id_comp])
  comp_id' u e := Hom.total_ext (by rw [Hom.total_join, Hom.total_id, comp_id])
  assoc' u v w _ _ _ _ := Hom.total_ext (by simp only [Hom.total_join, assoc])

end LabelledComparison

def strictLiftFamily (P : SplitDiagram J MarkedDG) : Displayed (SplitDiagram J DG.DGCat) :=
  (LabelledComparison.displayed P).pull (SplitDiagram.name J)

/-- Strict lifts with alignment. -/
abbrev StrictLifts (P : SplitDiagram J MarkedDG) := (strictLiftFamily P).Total

namespace StrictLifts
variable {P : SplitDiagram J MarkedDG} {x y z : StrictLifts P}

abbrev alignment (x : StrictLifts P) : LabelledComparison x.base.named P := x.val

abbrev under (f : x ⟶ y) : x.alignment.Hom y.alignment f.base.named := f.val

lemma dk (f : x ⟶ y) : ∀ i, DGCat.DKEquivalence (f.base.app i) :=
  fun i => (SplitDiagram.named_weakEq f.base i).mp ((under f).dk i)

end StrictLifts

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

variable {J : Type} [SmallCategory J] [HasProjections J]

namespace DiagramLabelling
variable {X Y Z : SplitDiagram J MarkedDG} {L M N : SplitDiagram J Type}
  {s : DiagramLabelling X L} {t : DiagramLabelling Y M} {w : DiagramLabelling Z N}
  {f : X ⟶ Y} {g : L ⟶ M} {f' : Y ⟶ Z} {g' : M ⟶ N}

lemma Hom.induced_join (a : s.Hom t f g) (b : t.Hom w f' g')
    {i j} (e : f ≫ f' = i) (d : g ≫ g' = j) :
    (a.join b e d).induced = a.induced ≫ b.induced :=
  ((a.comp b).induced_cast e d).trans (a.induced_comp b)

end DiagramLabelling

namespace LabelledComparison
variable {P X Y Z : SplitDiagram J MarkedDG}
  {a : LabelledComparison X P} {b : LabelledComparison Y P} {c : LabelledComparison Z P}
  {f : X ⟶ Y} {g : Y ⟶ Z}

lemma dk_isoToInduced (a : LabelledComparison X P) (x) :
    MarkedDG.DKEquivalence (a.isoToInduced.hom.app x) :=
  have := iso_app (f := a.isoToInduced.hom) x
  MarkedDG.dk_of_iso _

private lemma square_iff {A B C D : MarkedDG} {p : A ⟶ C} {q : B ⟶ D}
    {f : A ⟶ B} {g : C ⟶ D}
    (w : f ≫ q = p ≫ g) (hp : MarkedDG.DKEquivalence p) (hq : MarkedDG.DKEquivalence q) :
    MarkedDG.DKEquivalence g ↔ MarkedDG.DKEquivalence f :=
  ⟨fun hg => hq.of_comp_left (by rw [w]; exact hp.comp hg),
   fun hf => hp.of_comp_right (by rw [← w]; exact hf.comp hq)⟩

lemma dk_map_iff (a : LabelledComparison X P)
    {x y : J} {f : x ⟶ y} (hf : Active f) :
    MarkedDG.DKEquivalence (X.map hf) ↔ MarkedDG.DKEquivalence (P.map hf) :=
  (a.essentiallySurjective.map_dk hf).symm.trans <|
    square_iff (a.isoToInduced.hom.natural hf) (a.dk_isoToInduced x) (a.dk_isoToInduced y)

lemma dk_split_iff (a : LabelledComparison X P)
    {x i j : J} {p : x ⟶ i} {q : x ⟶ j} (d : Cuts p q) :
    MarkedDG.DKEquivalence (X.split d) ↔ MarkedDG.DKEquivalence (P.split d) :=
  (a.essentiallySurjective.split_dk d).symm.trans <|
    square_iff (a.isoToInduced.hom.split d).symm (a.dk_isoToInduced x)
      ((a.dk_isoToInduced i).tensor (a.dk_isoToInduced j))

/-! ## Restriction -/

variable {K : Type} [SmallCategory K] [HasProjections K] {F : K ⥤ J}

def restrict (a : LabelledComparison X P) (h : PreservesCuts F) :
    LabelledComparison (h.pullObj X) (h.pullObj P) where
  labelling := a.labelling.restrict h
  essentiallySurjective := a.essentiallySurjective.restrict h
  isoToInduced := (h.pull MarkedDG).mapIso a.isoToInduced
  fixesLabels x := a.fixesLabels (F.obj x)

def Hom.restrict (u : a.Hom b f) (h : PreservesCuts F) :
    (a.restrict h).Hom (b.restrict h) ((h.pull MarkedDG).map f) :=
  ⟨u.labelling.restrict h, congrArg (h.pull MarkedDG).map u.square⟩

/-! ## Factorization and transport -/

lemma Hom.pre_bij (u : a.Hom b f)
    {h} (e : f ≫ g = h) :
    Function.Bijective (fun v : b.Hom c g => u.join v e) := by
  have bij := u.labelling.pre_bij (w := c.labelling) (DiagramLabelling.bij_id _) e (g' := 𝟙 _) rfl
  constructor
  · intro v v' eq
    exact Hom.ext (bij.1 (congrArg Hom.labelling eq))
  · intro w
    obtain ⟨v, eq⟩ := bij.2 w.labelling
    dsimp only at eq
    refine ⟨⟨v, ?_⟩, Hom.ext eq⟩
    rw [← u.square, assoc,
      ← DiagramLabelling.Hom.induced_join u.labelling v e rfl]
    exact (congrArg (fun t => a.isoToInduced.hom ≫ t.induced) eq).trans w.square

lemma Hom.post_bij (v : b.Hom c g)
    {h} (e : f ≫ g = h) :
    Function.Bijective (fun u : a.Hom b f => u.join v e) := by
  have bij := v.labelling.post_bij (s := a.labelling) (fun x => (v.dk x).qff) e (g := 𝟙 _) rfl
  constructor
  · intro u u' eq
    exact Hom.ext (bij.1 (congrArg Hom.labelling eq))
  · intro w
    obtain ⟨u, eq⟩ := bij.2 w.labelling
    dsimp only at eq
    have := v.iso_induced
    refine ⟨⟨u, ?_⟩, Hom.ext eq⟩
    rw [← cancel_mono v.labelling.induced, assoc, v.square,
      ← DiagramLabelling.Hom.induced_join u v.labelling e rfl]
    exact (congrArg (fun t => a.isoToInduced.hom ≫ t.induced) eq).trans w.square

variable {s : DiagramLabelling X ((DiagramLabelling.labels J).obj P)}
    {t : DiagramLabelling Y ((DiagramLabelling.labels J).obj P)}

lemma fixesLabels_of_square (p : P ⟶ s.induced)
    (u : s.Hom b.labelling f (𝟙 _))
    (eq : p ≫ u.induced = b.isoToInduced.hom) (x : J) (z) :
    (p.app x).obj z = z :=
  (congrArg (fun q => (q.app x).obj z) eq).trans (b.fixesLabels x z)

def forward (a : LabelledComparison X P) (df : ∀ x, MarkedDG.DKEquivalence (f.app x))
    (u : a.labelling.Hom t f (𝟙 _)) : LabelledComparison Y P where
  labelling := t
  essentiallySurjective := u.essentiallySurjective df a.essentiallySurjective
  isoToInduced :=
    have := u.induced_iso (fun x => (df x).qff) (DiagramLabelling.bij_id _)
    a.isoToInduced ≪≫ asIso u.induced
  fixesLabels x := a.fixesLabels x

def toForward (a : LabelledComparison X P) (df : ∀ x, MarkedDG.DKEquivalence (f.app x))
    (u : a.labelling.Hom t f (𝟙 _)) : a.Hom (a.forward df u) f :=
  ⟨u, rfl⟩

lemma src (f : X ⟶ Y) (df : ∀ x, MarkedDG.DKEquivalence (f.app x)) (a : LabelledComparison X P) :
    ∃ b : LabelledComparison Y P, Nonempty (a.Hom b f) :=
  ⟨_, ⟨a.toForward df (a.labelling.toPush f)⟩⟩

section
variable (b : LabelledComparison Y P) (ff : ∀ x, MarkedDG.QuasiFullyFaithful (f.app x))
    (u : s.Hom b.labelling f (𝟙 _))

include ff

def backIso : P ≅ s.induced :=
  have := u.induced_iso ff (DiagramLabelling.bij_id _)
  b.isoToInduced ≪≫ (asIso u.induced).symm

lemma backIso_square :
    (b.backIso ff u).hom ≫ u.induced = b.isoToInduced.hom := by
  have := u.induced_iso ff (DiagramLabelling.bij_id _)
  change (b.isoToInduced.hom ≫ inv u.induced) ≫ _ = _
  rw [assoc, IsIso.inv_hom_id, comp_id]

def backward : LabelledComparison X P where
  labelling := s
  essentiallySurjective := u.essentiallySurjective_left ff (fun _ => Function.surjective_id) b.essentiallySurjective
  isoToInduced := b.backIso ff u
  fixesLabels := fixesLabels_of_square _ u (b.backIso_square ff u)

def fromBackward : (b.backward ff u).Hom b f :=
  ⟨u, b.backIso_square ff u⟩

end

lemma tgt (f : X ⟶ Y) (df : ∀ x, MarkedDG.DKEquivalence (f.app x)) (b : LabelledComparison Y P) :
    ∃ a : LabelledComparison X P, Nonempty (a.Hom b f) := by
  obtain ⟨s, ⟨u⟩⟩ := b.labelling.tgt f (𝟙 _) df
  exact ⟨_, ⟨b.fromBackward (fun x => (df x).qff) u⟩⟩

variable {C : Type*} [Category* C]

private lemma map_comp' (G : C ⥤ SplitDiagram J MarkedDG)
    {i j k : C} {f : i ⟶ j} {g : j ⟶ k} {h} (e : f ≫ g = h) :
    G.map f ≫ G.map g = G.map h := by rw [← G.map_comp, e]

lemma groupoidalBifibration (P : SplitDiagram J MarkedDG) (G : C ⥤ SplitDiagram J MarkedDG)
    (h : ∀ ⦃i j : C⦄ (f : i ⟶ j) (x : J), MarkedDG.DKEquivalence ((G.map f).app x)) :
    ((displayed P).pull G).GroupoidalBifibration where
  src f := src (G.map f) (h f)
  tgt f := tgt (G.map f) (h f)
  pre u e := Hom.pre_bij u (map_comp' _ e)
  post v e := Hom.post_bij v (map_comp' _ e)

end LabelledComparison

variable {K : Type} [SmallCategory K] [HasProjections K] {F : K ⥤ J}

lemma strictLiftFamily.flat {C : Type*} [Category* C] (P : SplitDiagram J MarkedDG)
    (G : C ⥤ SplitDiagram J DG.DGCat)
    (h : ∀ ⦃i j : C⦄ (f : i ⟶ j) (x : J), DGCat.DKEquivalence ((G.map f).app x)) :
    ((strictLiftFamily P).pull G).GroupoidalBifibration :=
  LabelledComparison.groupoidalBifibration P (G ⋙ SplitDiagram.name J)
    (fun _ _ f x => (SplitDiagram.named_weakEq (G.map f) x).mpr (h f x))

def strictLiftFamily.carry (h : PreservesCuts F) (P : SplitDiagram J MarkedDG) :
    (strictLiftFamily P).DisplayedFunctor (strictLiftFamily (h.pullObj P)) (h.pull DG.DGCat) where
  obj a := LabelledComparison.restrict a h
  map u := LabelledComparison.Hom.restrict u h
  map_id' _ _ := rfl
  map_comp' _ _ _ := rfl

namespace StrictLifts

def restrict (h : PreservesCuts F) (P : SplitDiagram J MarkedDG) :
    StrictLifts P ⥤ StrictLifts (h.pullObj P) :=
  (strictLiftFamily.carry h P).total

variable {P : SplitDiagram J MarkedDG}

lemma dk_map_iff (t : StrictLifts P)
    {x y : J} {f : x ⟶ y} (hf : Active f) :
    DGCat.DKEquivalence (t.base.map hf) ↔ MarkedDG.DKEquivalence (P.map hf) :=
  (MarkedDG.Q_dk _).symm.trans (t.alignment.dk_map_iff hf)

lemma dk_split_iff (t : StrictLifts P)
    {x i j : J} {p : x ⟶ i} {q : x ⟶ j} (d : Cuts p q) :
    DGCat.DKEquivalence (t.base.split d) ↔ MarkedDG.DKEquivalence (P.split d) :=
  (MarkedDG.Q_dk _).symm.trans (t.alignment.dk_split_iff d)

end StrictLifts

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

variable {J : Type} [SmallCategory J] [HasProjections J]

lemma LabelledDG.iso_of_iso {A B : LabelledDG} (f : A ⟶ B)
    (b : IsIso f.base) (l : IsIso f.label) :
    IsIso f :=
  inferInstanceAs (IsIso
    (LabelledDG.iso (X := A) (Y := B) (asIso f.base) (asIso f.label) f.arrowUnit f.representsIso).hom)

namespace DiagramLabelling

private lemma iso_app {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {X Y : SplitDiagram J C} (f : X ⟶ Y) (hf : IsIso f) (x : J) : IsIso (f.app x) :=
  inferInstanceAs (IsIso (((SplitDiagram.forget J C).map f).app ⟨x⟩))

lemma iso_of_projections {S T : SplitDiagram J LabelledDG} (f : S ⟶ T)
    (b : IsIso ((base J).map f)) (l : IsIso ((label J).map f)) :
    IsIso f :=
  SplitDiagram.iso_of_app _ fun x => LabelledDG.iso_of_iso _ (iso_app _ b x) (iso_app _ l x)

variable {X Y : SplitDiagram J MarkedDG} {L M : SplitDiagram J Type}
  {s : DiagramLabelling X L} {t : DiagramLabelling Y M} {f : X ⟶ Y} {g : L ⟶ M}

def Hom.present (p : s.total ⟶ t.total)
    (b : (base J).map p = f) (l : (label J).map p = g) :
    s.Hom t f g :=
  (packHom p).cast b l

lemma Hom.total_present (p : s.total ⟶ t.total)
    (b : (base J).map p = f) (l : (label J).map p = g) :
    (present p b l).total = p := by
  subst f g
  rfl

def Hom.toTarget {T : SplitDiagram J LabelledDG}
    {f : X ⟶ (base J).obj T} {g : L ⟶ (label J).obj T}
    (u : s.Hom (pack T) f g) :
    s.total ⟶ T where
  app := u.total.app
  natural hf := u.total.natural hf
  unit he := u.total.unit he
  split d := u.total.split d

lemma exists_liftIso (T : SplitDiagram J LabelledDG)
    (b : X ≅ (base J).obj T) (l : L ≅ (label J).obj T) :
    ∃ (s : DiagramLabelling X L) (i : s.total ≅ T),
      (base J).map i.hom = b.hom ∧ (label J).map i.hom = l.hom := by
  obtain ⟨s, ⟨u⟩⟩ := (pack T).tgt b.hom l.hom
    (fun x => have := LabelledComparison.iso_app (f := b.hom) x; MarkedDG.dk_of_iso _)
  have := iso_of_projections u.toTarget
    (inferInstanceAs (IsIso b.hom)) (inferInstanceAs (IsIso l.hom))
  exact ⟨s, asIso u.toTarget, rfl, rfl⟩

variable {K : Type} [SmallCategory K] [HasProjections K] {F : K ⥤ J}

lemma essentiallySurjective_of_restrict (s : DiagramLabelling X L) (h : PreservesCuts F)
    [h.activeCat.EssSurj]
    (r : (s.restrict h).EssentiallySurjective) : s.EssentiallySurjective := by
  intro y a
  obtain ⟨⟨x⟩, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := h.activeCat) ⟨y⟩
  have d := MarkedDG.dk_of_iso (X.activeCat.map i.hom)
  obtain ⟨b, p, hp⟩ := d.cover a
  obtain ⟨z, q, hq⟩ := r x b
  exact ⟨_, _, hp.mul (((X.activeCat.map i.hom).representsIso hq).mul
    (s.representsIso_map i.hom.active z))⟩

end DiagramLabelling

namespace LabelledComparison
open DiagramLabelling

variable {P X : SplitDiagram J MarkedDG}
    {s : DiagramLabelling X ((labels J).obj P)}

lemma fixesLabels_iff (p : P ⟶ s.induced) :
    (∀ x z, (p.app x).obj z = z) ↔
      (labels J).map p = 𝟙 ((labels J).obj P) := by
  constructor
  · intro h
    exact SplitDiagram.Hom.ext <| funext fun x => ConcreteCategory.hom_ext _ _ (h x)
  · intro h x z
    exact congrArg (fun f => f.app x z) h

end LabelledComparison

lemma LabelledDG.triangle {C : Type*} {D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    (full : F.FullyFaithful) {x y : C} {z : D}
    (right : F.obj y ≅ z) (top : F.obj x ≅ z) :
    ∃ i : x ≅ y, F.map i.hom ≫ right.hom = top.hom := by
  refine ⟨full.preimageIso (top ≪≫ right.symm), ?_⟩
  change F.map (full.preimage (top.hom ≫ right.inv)) ≫ _ = _
  rw [full.map_preimage, assoc, right.inv_hom_id, comp_id]

end

end OAI.CategoryTheory.DG
