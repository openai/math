module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Principal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Fog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PIP
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Board

/-! # Meromorphic sections and Betti comparison -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



open SharedCat P2 Limits

namespace Shore

variable {R : Realization} {C : Type*} [Category* C] [Abelian C]
variable (J : Fog R ⥤ C)
variable {S T U : Set Nat.Primes}
variable {q r : ℝ} {a b : Caps}

/-- Realize weak-regime data. -/
@[instance_reducible] def mist : Fog R ⥤ IP C :=
  { J ⋙ IP.const with
    obj X := IP.const.obj (J.obj X)
    map f := IP.const.map (J.map f) }

/-- Realize integral data. -/
@[instance_reducible] def flash : L R ⥤ IP C :=
  { fog R ⋙ mist J with
    obj X := (mist J).obj ((fog R).obj X)
    map f := (mist J).map ((fog R).map f) }

instance [J.Additive] : (mist J).Additive :=
  inferInstanceAs ((J ⋙ IP.const).Additive)

instance [J.Additive] : (flash J).Additive :=
  inferInstanceAs ((fog R ⋙ mist J).Additive)


instance (X : Shore R) (q a) : IsSplitMono ((fog R).map (X.β q a)) := by
  rw [← portFrame_inl]
  infer_instance

instance (X : Shore R) (q a) : IsSplitMono ((flash J).map (X.β q a)) :=
  inferInstanceAs (IsSplitMono ((mist J).map _))

variable (X : Shore R)


/-- Filtered diagram of stages in the union. -/
@[instance_reducible] def bulgeDiagram (S) : Stage S ⥤ IP C where
  obj i := (flash J).obj (X.Γ i.q i.a)
  map h := (flash J).map (X.raise h.le.1 h.le.2)
  map_id _ := by rw [raise_refl,(flash J).map_id]
  map_comp _ _ := by rw [← Functor.map_comp, raise_raise]

/-- Meromorphic sections. -/
def mer (S : Set Nat.Primes) : IP C := colimit (X.bulgeDiagram J S)

def ι (q) (h : Support S a) :
    (flash J).obj (X.Γ q a) ⟶ X.mer J S :=
  colimit.ι (X.bulgeDiagram J S) ⟨q,a,h⟩

@[reassoc] lemma raise_ι (e : q ≤ r) (d : Below a b) (ha : Support S a) (hb : Support S b) :
    (flash J).map (X.raise e d) ≫ X.ι J r hb = X.ι J q ha :=
  colimit.w (X.bulgeDiagram J S)
    (homOfLE (show (⟨q,a,ha⟩ : Stage S) ≤ ⟨r,b,hb⟩ from ⟨e,d⟩))


lemma mer_ext {Z} {f g : X.mer J S ⟶ Z}
    (h : ∀ q {a} (ha : Support S a), X.ι J q ha ≫ f = X.ι J q ha ≫ g) :
    f = g :=
  colimit.hom_ext (fun i => h _ i.support)

section
variable {Z : IP C}
variable (f : ∀ q {a}, Support S a → ((flash J).obj (X.Γ q a) ⟶ Z))
variable (hf : ∀ {q r a b} (e : q ≤ r) (d : Below a b) (ha : Support S a) (hb : Support S b),
  (flash J).map (X.raise e d) ≫ f r hb = f q ha)

def merDesc : X.mer J S ⟶ Z :=
  colimit.desc (X.bulgeDiagram J S)
    (Cocone.mk Z { app i := f i.q i.support
                   naturality _ _ e := (hf e.le.1 e.le.2 _ _).trans
                     (Category.comp_id _).symm })

@[reassoc]
lemma ι_merDesc (q) (ha : Support S a) :
    X.ι J q ha ≫ X.merDesc J f hf = f q ha :=
  by unfold merDesc ι mer; rw [colimit.ι_desc]

end


def merBetti (S) : X.mer J S ⟶ (flash J).obj X.B :=
  X.merDesc J (fun q {a} _ => (flash J).map (X.β q a))
    (fun _ _ _ _ => by rw [← Functor.map_comp,raise_β])

@[reassoc]
lemma ι_merBetti (q) (h : Support S a) :
    X.ι J q h ≫ X.merBetti J S = (flash J).map (X.β q a) :=
  X.ι_merDesc J _ _ q h

instance : Mono (X.merBetti J S) := by
  let := IsFiltered.isConnected (Stage S)
  apply (colimit.isColimit (X.bulgeDiagram J S)).mono_of_mono_comp
  intro i
  change Mono (X.ι J i.q i.support ≫ X.merBetti J S)
  rw [ι_merBetti]
  infer_instance

instance (q) (h : Support S a) : Mono (X.ι J q h) := by
  have : Mono (X.ι J q h ≫ X.merBetti J S) := by rw [ι_merBetti]; infer_instance
  exact mono_of_mono _ (X.merBetti J S)


/-- Factoring through a union can be tested stage-by-stage here. -/
lemma into_mer (Y : Shore R) (k : X.mer J S ⟶ (flash J).obj Y.B)
    (h : ∀ q {a} (ha : Support S a), ∃ f,
      f ≫ Y.merBetti J T = X.ι J q ha ≫ k) :
    ∃ m, m ≫ Y.merBetti J T = k := by
  choose f e using @h
  refine ⟨X.merDesc J (fun q {a} => @f q a) ?_, ?_⟩
  · intro q r a b u v ha hb
    rw [← cancel_mono (Y.merBetti J T),Category.assoc,e,e,
      X.raise_ι_assoc J u v ha hb]
  · apply mer_ext
    intro q a ha; rw [ι_merDesc_assoc,e]

/-- Inclusion of unions. -/
def widen (d : S ⊆ T) : X.mer J S ⟶ X.mer J T :=
  X.merDesc J (fun q {_} h => X.ι J q (h.mono d))
    (fun _ _ _ _ => X.raise_ι J _ _ _ _)

@[reassoc]
lemma ι_widen (q) (ha : Support S a) (d : S ⊆ T) :
    X.ι J q ha ≫ X.widen J d = X.ι J q (ha.mono d) :=
  X.ι_merDesc J _ (fun _ _ _ _ => X.raise_ι J _ _ _ _) q ha

@[reassoc]
lemma widen_merBetti (d : S ⊆ T) :
    X.widen J d ≫ X.merBetti J T = X.merBetti J S := by
  apply mer_ext
  intro q a ha; rw [ι_widen_assoc,ι_merBetti,ι_merBetti]

instance (d : S ⊆ T) : Mono (X.widen J d) := by
  have : Mono (X.widen J d ≫ X.merBetti J T) := by rw [widen_merBetti]; infer_instance
  exact mono_of_mono _ (X.merBetti J T)

@[simp]
lemma widen_refl (S) : X.widen J (Set.Subset.refl S) = 𝟙 _ := by
  rw [← cancel_mono (X.merBetti J S),widen_merBetti,Category.id_comp]

@[reassoc] lemma widen_trans (d : S ⊆ T) (e : T ⊆ U) :
    X.widen J d ≫ X.widen J e = X.widen J (d.trans e) := by
  rw [← cancel_mono (X.merBetti J U),Category.assoc,
    widen_merBetti,widen_merBetti,widen_merBetti]

variable {X} {Y Z : Shore R} {f f' : X ⟶ Y} {g : Y ⟶ Z}

namespace Hom.In

lemma mer_exists (h : f.In S) :
    ∃ m, m ≫ Y.merBetti J S = X.merBetti J S ≫ (flash J).map f.betti := by
  apply into_mer
  intro q a ha
  obtain ⟨r,b,hb,p⟩ := h.pays q ha
  refine ⟨(flash J).map p.sectionMap ≫ Y.ι J r hb, ?_⟩
  rw [Category.assoc,ι_merBetti,ι_merBetti_assoc,← Functor.map_comp,
    p.sectionMap_β,Functor.map_comp]


/-- Action on meromorphic sections. -/
def merMap (h : f.In S) : X.mer J S ⟶ Y.mer J S :=
  (mer_exists J h).choose

@[reassoc]
lemma merMap_merBetti (h : f.In S) :
    merMap J h ≫ Y.merBetti J S = X.merBetti J S ≫ (flash J).map f.betti :=
  (mer_exists J h).choose_spec

@[reassoc]
lemma ι_merMap (h : f.In S) (p : f.Pays q a r b)
    (ha : Support S a) (hb : Support S b) :
    X.ι J q ha ≫ merMap J h = (flash J).map p.sectionMap ≫ Y.ι J r hb := by
  rw [← cancel_mono (Y.merBetti J S),Category.assoc,merMap_merBetti,
    ι_merBetti_assoc,Category.assoc,ι_merBetti,
    ← Functor.map_comp,← Functor.map_comp,p.sectionMap_β]

@[reassoc] lemma merMap_widen (h : f.In S) (d : S ⊆ T) :
    merMap J h ≫ Y.widen J d = X.widen J d ≫ merMap J (h.mono d) := by
  rw [← cancel_mono (Y.merBetti J T), Category.assoc, Category.assoc,
    widen_merBetti,merMap_merBetti,merMap_merBetti,widen_merBetti_assoc]

lemma id_merMap (X : Shore R) (S) :
    merMap J (.id (X := X) (S := S)) = 𝟙 _ := by
  rw [← cancel_mono (X.merBetti J S),merMap_merBetti,id_betti,(flash J).map_id]
  simp

lemma comp_merMap (h : f.In S) (k : g.In S) :
    merMap J (h.comp k) = merMap J h ≫ merMap J k := by
  rw [← cancel_mono (Z.merBetti J S),merMap_merBetti,Category.assoc,merMap_merBetti,
    merMap_merBetti_assoc,comp_betti,Functor.map_comp]

lemma add_merMap [J.Additive] (h : f.In S) (k : f'.In S) :
    merMap J (h.add k) = merMap J h + merMap J k := by
  rw [← cancel_mono (Y.merBetti J S),merMap_merBetti,Preadditive.add_comp,
    merMap_merBetti,merMap_merBetti,add_betti,(flash J).map_add,Preadditive.comp_add]

end Hom.In

namespace Restrict

@[instance_reducible]
def waters (S) : Restrict R S ⥤ IP C where
  obj X := X.mer J S
  map f := f.mem.merMap J
  map_id _ := Hom.In.id_merMap ..
  map_comp f g := Hom.In.comp_merMap J f.mem g.mem

instance [J.Additive] : (waters J S).Additive where
  map_add {_ _} f g := Hom.In.add_merMap J f.mem g.mem


@[instance_reducible]
def mirror (S) : Restrict R S ⥤ IP C :=
  { betti R S ⋙ flash J with
    obj X := (flash J).obj X.B
    map f := (flash J).map f.under.betti }

instance [J.Additive] : (mirror J S).Additive :=
  inferInstanceAs ((betti R S ⋙ flash J).Additive)

@[instance_reducible]
def toBetti (S) : waters J S ⟶ mirror J S where
  app X := X.merBetti J S
  naturality _ _ f := f.mem.merMap_merBetti J

instance : Mono (toBetti J S) := by
  let aux (X) : Mono ((toBetti J S).app X) := inferInstanceAs (Mono (X.merBetti J S))
  exact NatTrans.mono_of_mono_app _

@[instance_reducible] def infl (d : S ⊆ T) :
    waters J S ⟶ widen R d ⋙ waters J T where
  app X := X.toShore.widen J d
  naturality _ _ f := f.mem.merMap_widen J d

@[reassoc] lemma ι_water {X Y : Restrict R S} (f : X ⟶ Y)
    (p : f.under.Pays q a r b) (ha : Support S a) (hb : Support S b) :
    X.ι J q ha ≫ (waters J S).map f = (flash J).map p.sectionMap ≫ Y.ι J r hb :=
  f.mem.ι_merMap J p ha hb

end Restrict

variable (X)

lemma mer_ext_map {D : Type*} [Category* D] (G : IP C ⥤ D)
    [PreservesColimitsOfShape (Stage S) G] {Z : D} {f g : G.obj (X.mer J S) ⟶ Z}

    (h : ∀ q {a} (ha : Support S a),
      G.map (X.ι J q ha) ≫ f = G.map (X.ι J q ha) ≫ g) :
    f = g :=
  (isColimitOfPreserves G (colimit.isColimit (X.bulgeDiagram J S))).hom_ext
    (fun i => h i.q i.support)

/-- Compact diagram (fixed finite caps). -/
@[instance_reducible] def shelves (a : Caps) : ℝ ⥤ IP C where
  obj q := (flash J).obj (X.Γ q a)
  map e := (flash J).map (X.raise e.le (.refl a))
  map_id _ := by rw [raise_refl,(flash J).map_id]
  map_comp _ _ := by rw [← Functor.map_comp,raise_raise]

def fixed (a : Caps) : IP C := colimit (X.shelves J a)

def fixedι (q) (a) : (flash J).obj (X.Γ q a) ⟶ X.fixed J a :=
  colimit.ι (X.shelves J a) q

/-- Compact sections in the Mer union. -/
def fixedTo (h : Support S a) : X.fixed J a ⟶ X.mer J S :=
  colimit.desc (X.shelves J a) (Cocone.mk (X.mer J S) {
    app q := X.ι J q h
    naturality _ _ e := (X.raise_ι J e.le (.refl a) h h).trans (Category.comp_id _).symm })

@[reassoc]
lemma fixedι_to (q) (h : Support S a) :
    X.fixedι J q a ≫ X.fixedTo J h = X.ι J q h := by
  unfold fixedι fixedTo fixed
  rw [colimit.ι_desc]

instance (h : Support S a) : Mono (X.fixedTo J h) := by
  let := IsFiltered.isConnected ℝ
  apply (colimit.isColimit (X.shelves J a)).mono_of_mono_comp
  intro q
  change Mono (X.fixedι J q a ≫ X.fixedTo J h)
  rw [fixedι_to]
  infer_instance

@[reassoc]
lemma raise_fixed (e : q ≤ r) (a) :
    (flash J).map (X.raise e (.refl a)) ≫ X.fixedι J r a = X.fixedι J q a :=
  colimit.w (X.shelves J a) (homOfLE e)

lemma fixed_ext {Z} {f g : X.fixed J a ⟶ Z}
    (h : ∀ q, X.fixedι J q a ≫ f = X.fixedι J q a ≫ g) :
    f = g :=
  colimit.hom_ext h

lemma fixed_ext_map {D : Type*} [Category* D] (G : IP C ⥤ D)
    [PreservesColimitsOfShape ℝ G] {Z : D} {f g : G.obj (X.fixed J a) ⟶ Z}
    (h : ∀ q, G.map (X.fixedι J q a) ≫ f = G.map (X.fixedι J q a) ≫ g) :
    f = g :=
  (isColimitOfPreserves G (colimit.isColimit (X.shelves J a))).hom_ext h

lemma fixed_ext_pip {Z : PIP C} {f g : Pro.const.obj (X.fixed J a) ⟶ Z}
    (u : ℝ) (h : ∀ q, u ≤ q → Pro.const.map (X.fixedι J q a) ≫ f =
      Pro.const.map (X.fixedι J q a) ≫ g) :
    f = g := by
  apply fixed_ext_map
  intro q
  rw [← X.raise_fixed J (le_max_left q u),Functor.map_comp,Category.assoc,Category.assoc,
    h _ (le_max_right ..)]

end Shore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
