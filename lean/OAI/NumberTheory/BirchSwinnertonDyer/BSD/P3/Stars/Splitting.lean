module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sample

/-!
# Persistence certificates on towers of samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

variable {X : Sample p ⥤ C} {A B E : Sample p}

/-- Compatibility with vectors coming from a larger sample.
No claim of uniqueness on the whole stage. -/
def Intertwines (X : Sample p ⥤ C) {A B} (f : X.obj A ⟶ X.obj B) : Prop :=
  ∃ W, ∃ a : W ⟶ A, ∃ b : W ⟶ B, X.map a ≫ f = X.map b

/-- Same with no outside axes in the certificate. -/
def LocalIntertwines (X : Sample p ⥤ C) {A B} (f : X.obj A ⟶ X.obj B) : Prop :=
  ∃ W, ∃ a : W ⟶ A, ∃ b : W ⟶ B, X.map a ≫ f = X.map b ∧
    ∀ i ∈ W.block, i ∈ A.block ∨ i ∈ B.block

lemma LocalIntertwines.intertwines {f : X.obj A ⟶ X.obj B} (h : LocalIntertwines X f) :
    Intertwines X f :=
  let ⟨W,a,b,e,_⟩ := h
  ⟨W,a,b,e⟩

lemma LocalIntertwines.id (X : Sample p ⥤ C) (A) : LocalIntertwines X (𝟙 (X.obj A)) :=
  ⟨A,𝟙 _,𝟙 _,Category.comp_id _,fun _ hi => .inl hi⟩

lemma LocalIntertwines.map (X : Sample p ⥤ C) (f : A ⟶ B) : LocalIntertwines X (X.map f) :=
  ⟨A,𝟙 _,f,by simp,fun _ hi => .inl hi⟩


/-- Factors through every larger sample on the same block. -/
def Persistent (X : Sample p ⥤ C) {A} {T : C} (f : T ⟶ X.obj A) : Prop :=
  ∀ W (a : W ⟶ A), W.block ⊆ A.block → ∃ r, r ≫ X.map a = f

/-- A splitting at one sample, compatible with restriction on all samples. -/
structure Splitting (X : Sample p ⥤ C) (A : Sample p) where
  run B : X.obj A ⟶ X.obj B
  naturality {B E : Sample p} (u : B ⟶ E) : run B ≫ X.map u = run E
  localIntertwines B : LocalIntertwines X (run B)

attribute [reassoc] Splitting.naturality

variable {T : C}

/-- A persistent vector is fixed by all local projectors. -/
@[reassoc]
lemma Persistent.fixed {f : T ⟶ X.obj A} (h : Persistent X f)
    {g : X.obj A ⟶ X.obj A} (k : LocalIntertwines X g) : f ≫ g = f := by
  obtain ⟨W,a,b,e,d⟩ := k
  obtain ⟨r,rfl⟩ := h W a (fun i hi => (d i hi).elim id id)
  rw [Category.assoc,e, Subsingleton.elim b a]

namespace Splitting

variable (s : Splitting X A)

@[reassoc]
lemma absorb {f : X.obj B ⟶ X.obj E} (h : Intertwines X f) :
    s.run B ≫ f = s.run E := by
  obtain ⟨W,a,b,e⟩ := h
  rw [← s.naturality a,Category.assoc,e,s.naturality]

lemma intertwines (B) : Intertwines X (s.run B) :=
  (s.localIntertwines B).intertwines

@[reassoc]
lemma idem : s.run A ≫ s.run A = s.run A := s.absorb (s.intertwines _)

lemma persistent (B) : Persistent X (s.run B) :=
  fun _ a _ => ⟨_, s.naturality a⟩

include s in
lemma agree {f : T ⟶ X.obj A} (h : Persistent X f)
    {g g' : X.obj A ⟶ X.obj B}
    (kg : Intertwines X g) (kg' : Intertwines X g') :
    f ≫ g = f ≫ g' := by
  rw [← h.fixed (s.localIntertwines A), Category.assoc,s.absorb kg,Category.assoc,s.absorb kg']

end Splitting

lemma Intertwines.comp [IsCodirectedOrder (Sample p)]
    {f : X.obj A ⟶ X.obj B} {g : X.obj B ⟶ X.obj E}
    (hf : Intertwines X f) (hg : Intertwines X g) : Intertwines X (f ≫ g) := by
  obtain ⟨I,a,b,e⟩ := hf
  obtain ⟨J,c,d,k⟩ := hg
  obtain ⟨W,i,j⟩ := exists_le_le I J
  refine ⟨W,homOfLE i ≫ a,homOfLE j ≫ d, ?_⟩
  rw [X.map_comp,Category.assoc, ← Category.assoc (X.map a), e,
    ← Category.assoc, ← X.map_comp, show homOfLE i ≫ b = homOfLE j ≫ c from rfl,
    X.map_comp, Category.assoc, k, X.map_comp]

variable {D : Type u'} [Category.{v'} D]

lemma Intertwines.post {f : X.obj A ⟶ X.obj B} (h : Intertwines X f) (F : C ⥤ D) :
    Intertwines (X ⋙ F) (A:=A) (B:=B) (F.map f) :=
  let ⟨W,a,b,e⟩ := h
  ⟨W,a,b,(F.map_comp ..).symm.trans (congrArg F.map e)⟩

lemma LocalIntertwines.post {f : X.obj A ⟶ X.obj B} (h : LocalIntertwines X f) (F : C ⥤ D) :
    LocalIntertwines (X ⋙ F) (A:=A) (B:=B) (F.map f) :=
  let ⟨W,a,b,e,l⟩ := h
  ⟨W,a,b,(F.map_comp ..).symm.trans (congrArg F.map e),l⟩

lemma Persistent.post {f : T ⟶ X.obj A} (h : Persistent X f) (F : C ⥤ D) :
    Persistent (X ⋙ F) (A:=A) (F.map f) := by
  intro W a wa
  obtain ⟨r,e⟩ := h W a wa
  exact ⟨F.map r,(F.map_comp ..).symm.trans (congrArg F.map e)⟩

def Splitting.post (s : Splitting X A) (F : C ⥤ D) : Splitting (X ⋙ F) A where
  run B := F.map (s.run B)
  naturality u := (F.map_comp ..).symm.trans (congrArg F.map (s.naturality u))
  localIntertwines B := (s.localIntertwines B).post F

lemma Persistent.pre {f : T ⟶ X.obj A} (h : Persistent X f) {T'} (g : T' ⟶ T) :
    Persistent X (g ≫ f) := by
  intro W a wa
  obtain ⟨r,rfl⟩ := h W a wa
  exact ⟨g ≫ r,Category.assoc ..⟩

lemma Persistent.map {f : T ⟶ X.obj A} (h : Persistent X f)
    {Y} (η : X ⟶ Y) : Persistent Y (f ≫ η.app A) := by
  intro W a wa
  obtain ⟨r,rfl⟩ := h W a wa
  exact ⟨r ≫ η.app W,by rw [Category.assoc, ← η.naturality,Category.assoc]⟩

private lemma intertwines_transport_aux {Y} (η : X ≅ Y)
    {f : X.obj A ⟶ X.obj B} {g : Y.obj A ⟶ Y.obj B}
    (e : η.hom.app A ≫ g = f ≫ η.hom.app B)
    {W} (a : W ⟶ A) (b : W ⟶ B) (k : X.map a ≫ f = X.map b) :
    Y.map a ≫ g = Y.map b := by
  rw [← cancel_epi (η.hom.app W), ← η.hom.naturality_assoc, e, ← Category.assoc,
    k, η.hom.naturality]

lemma Intertwines.transport {f : X.obj A ⟶ X.obj B} (h : Intertwines X f)
    {Y} (η : X ≅ Y) (g : Y.obj A ⟶ Y.obj B)
    (e : η.hom.app A ≫ g = f ≫ η.hom.app B) : Intertwines Y g :=
  let ⟨W,a,b,k⟩ := h
  ⟨W,a,b,intertwines_transport_aux η e a b k⟩

lemma LocalIntertwines.transport {f : X.obj A ⟶ X.obj B} (h : LocalIntertwines X f)
    {Y} (η : X ≅ Y) (g : Y.obj A ⟶ Y.obj B)
    (e : η.hom.app A ≫ g = f ≫ η.hom.app B) : LocalIntertwines Y g :=
  let ⟨W,a,b,k,l⟩ := h
  ⟨W,a,b,intertwines_transport_aux η e a b k,l⟩

section
variable (h : p ≤ q) {Y : Sample q ⥤ C}

lemma Intertwines.of_enlarge {f : Y.obj (A.relax h) ⟶ Y.obj (B.relax h)}
    (k : Intertwines (Sample.enlarge h ⋙ Y) (A:=A) (B:=B) f) :
    Intertwines Y f :=
  let ⟨W,a,b,e⟩ := k
  ⟨W.relax h,(Sample.enlarge h).map a,(Sample.enlarge h).map b,e⟩

lemma LocalIntertwines.of_enlarge {f : Y.obj (A.relax h) ⟶ Y.obj (B.relax h)}
    (k : LocalIntertwines (Sample.enlarge h ⋙ Y) (A:=A) (B:=B) f) :
    LocalIntertwines Y f :=
  let ⟨W,a,b,e,l⟩ := k
  ⟨W.relax h,(Sample.enlarge h).map a,(Sample.enlarge h).map b,e,l⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
