module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd

/-!
# Open subfunctors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

variable {X Y Z : Sch R} {a : R →+* S} {b : R →+* T}

abbrev PtPred (X : Sch R) := ∀ {S} [CommRing S] {a : R →+* S}, X.pt a → Prop

def DefinesOpen (p : PtPred X) : Prop :=
  ∃ V : X.scheme.left.Opens, ∀ {S} [CommRing S] {a : R →+* S} (x : X.pt a),
    p x ↔ Set.range (X.probe x) ⊆ V

/-- Predicate on points defining an open subscheme. -/
structure OpenSub (X : Sch R) where
  contains : PtPred X
  definesOpen : DefinesOpen contains

namespace OpenSub

variable (P : X.OpenSub)

def opens : X.scheme.left.Opens :=
  P.definesOpen.choose

lemma contains_iff (x : X.pt a) :
    P.contains x ↔ Set.range (X.probe x) ⊆ P.opens :=
  P.definesOpen.choose_spec x

lemma contains_local [IsLocalRing S] (x : X.pt a) :
    P.contains x ↔ X.support x ∈ P.opens :=
  (P.contains_iff x).trans (support_mem_iff x _).symm

lemma contains_map {x : X.pt a} (hx : P.contains x)
    (i : S →+* T) (h : i.comp a = b) : P.contains (X.map i h x) := by
  rw [contains_iff, probe_map]
  rintro _ ⟨_,rfl⟩
  exact (P.contains_iff x).mp hx ⟨_,rfl⟩

lemma contains_map_local_iff [IsLocalRing S] [IsLocalRing T] (x : X.pt a)
    (i : S →+* T) [IsLocalHom i] (h : i.comp a = b) :
    P.contains (X.map i h x) ↔ P.contains x := by
  rw [contains_local, contains_local, support_map]

lemma opens_eq (V : X.scheme.left.Opens)
    (h : ∀ {S} [CommRing S] {a : R →+* S} (x : X.pt a),
      P.contains x ↔ Set.range (X.probe x) ⊆ V) : P.opens = V := by
  ext z
  obtain ⟨K,_,a,x,rfl⟩ := exists_support_field z
  change _ ∈ P.opens ↔ _ ∈ V
  rw [← contains_local, h, support_mem_iff]

@[instance_reducible]
def ofOpens (V : X.scheme.left.Opens) : X.OpenSub :=
  ⟨fun x => Set.range (X.probe x) ⊆ V, V, fun _ => .rfl⟩

@[simp] lemma opens_ofOpens (V : X.scheme.left.Opens) :
    (ofOpens V).opens = V :=
  opens_eq _ _ (fun _ => .rfl)

lemma ext {P Q : X.OpenSub}
    (h : ∀ {S} [CommRing S] {a : R →+* S} (x : X.pt a), P.contains x ↔ Q.contains x) :
    P = Q := by
  cases P
  cases Q
  congr
  funext _ _ _ x
  exact propext (h x)

@[simp] lemma ofOpens_opens : ofOpens P.opens = P :=
  ext (fun x => (P.contains_iff x).symm)

@[instance_reducible]
def equiv (X : Sch R) : X.OpenSub ≃ X.scheme.left.Opens :=
  ⟨opens,ofOpens,ofOpens_opens,opens_ofOpens⟩

instance : CompleteLattice X.OpenSub := (equiv X).completeLattice

@[instance_reducible]
def orderIso (X : Sch R) : X.OpenSub ≃o X.scheme.left.Opens :=
  ⟨equiv X,.rfl⟩

lemma opens_injective : Function.Injective (opens (X := X)) :=
  (equiv X).injective

@[simp] lemma opens_sup (Q : X.OpenSub) : (P ⊔ Q).opens = P.opens ⊔ Q.opens :=
  (orderIso X).map_sup P Q

@[simp] lemma opens_inf (Q : X.OpenSub) : (P ⊓ Q).opens = P.opens ⊓ Q.opens :=
  (orderIso X).map_inf P Q

@[simp] lemma opens_iSup {ι : Sort*} (f : ι → X.OpenSub) :
    (⨆ i, f i).opens = ⨆ i, (f i).opens :=
  (orderIso X).map_iSup f

@[simp] lemma opens_top : (⊤ : X.OpenSub).opens = ⊤ :=
  (orderIso X).map_top

@[simp] lemma opens_bot : (⊥ : X.OpenSub).opens = ⊥ :=
  (orderIso X).map_bot

@[simp] lemma contains_inf (Q : X.OpenSub) (x : X.pt a) :
    (P ⊓ Q).contains x ↔ P.contains x ∧ Q.contains x := by
  rw [contains_iff, contains_iff, contains_iff, opens_inf]
  exact Set.subset_inter_iff

@[simp] lemma contains_top (x : X.pt a) : (⊤ : X.OpenSub).contains x := by
  rw [contains_iff, opens_top]
  exact Set.subset_univ _

lemma contains_sup [IsLocalRing S] (Q : X.OpenSub) (x : X.pt a) :
    (P ⊔ Q).contains x ↔ P.contains x ∨ Q.contains x := by
  rw [contains_local, contains_local, contains_local, opens_sup]
  rfl

section
variable {P} {Q : X.OpenSub}

lemma contains_mono (h : P ≤ Q) {x : X.pt a} (hx : P.contains x) :
    Q.contains x :=
  (Q.contains_iff x).mpr (((P.contains_iff x).mp hx).trans h)

lemma le_of_field (h : ∀ {K} [Field K] {a : R →+* K} {x : X.pt a},
    P.contains x → Q.contains x) : P ≤ Q := by
  intro p hp
  obtain ⟨K,_,a,x,rfl⟩ := exists_support_field p
  exact (Q.contains_local x).mp (h ((P.contains_local x).mpr hp))

end

private lemma range_comp_aux {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (V : C.Opens) : Set.range (f ≫ g) ⊆ V ↔ Set.range f ⊆ g ⁻¹ᵁ V := by
  change Set.range (g ∘ f) ⊆ _ ↔ _
  rw [Set.range_comp]
  exact Set.image_subset_iff

lemma contains_app_iff (u : Y ⟶ X) (y : Y.pt a) :
    P.contains (u.app _ y) ↔ Set.range (Y.probe y) ⊆ u.scheme.left ⁻¹ᵁ P.opens := by
  rw [contains_iff, probe_app, range_comp_aux]

@[instance_reducible]
def pull (u : Y ⟶ X) : Y.OpenSub where
  contains y := P.contains (u.app _ y)
  definesOpen := ⟨_, fun y => P.contains_app_iff u y⟩

lemma opens_pull (u : Y ⟶ X) :
    (P.pull u).opens = u.scheme.left ⁻¹ᵁ P.opens :=
  opens_eq _ _ (fun y => P.contains_app_iff u y)

lemma contains_bc_iff (f : S →+* T) (y : (X.bc a).pt f) :
    P.contains (a := f.comp a) y ↔
      Set.range ((X.bc a).probe y) ⊆ X.bcProj a ⁻¹ᵁ P.opens := by
  rw [contains_iff, ← range_comp_aux, probe_bc]

@[instance_reducible]
def bc (a : R →+* S) : (X.bc a).OpenSub where
  contains {_} _ {f} y := P.contains (a := f.comp a) y
  definesOpen := ⟨_, fun y => P.contains_bc_iff _ y⟩

lemma opens_bc (a : R →+* S) :
    (P.bc a).opens = X.bcProj a ⁻¹ᵁ P.opens :=
  opens_eq _ _ (fun y => P.contains_bc_iff _ y)

@[instance_reducible]
def ofHom (u : Y ⟶ X) [IsOpenImmersion u.scheme.left] : X.OpenSub :=
  ⟨fun x => x ∈ Set.range (u.app _), u.scheme.left.opensRange,
    fun x => u.range_app_of_open x⟩

lemma opens_ofHom (u : Y ⟶ X) [IsOpenImmersion u.scheme.left] :
    (ofHom u).opens = u.scheme.left.opensRange :=
  opens_eq _ _ (fun x => u.range_app_of_open x)

end OpenSub

lemma exists_natHom (f : Y.scheme.left ⟶ X.scheme.left)
    (hf : f ≫ X.scheme.hom = Y.scheme.hom) :
    ∃ u : Y ⟶ X, u.scheme.left = f := by
  obtain ⟨u,hu⟩ := (toOver R).map_surjective (X := Y) (Y := X) (Over.homMk f hf)
  exact ⟨u, congrArg (·.left) hu⟩

lemma exists_with_scheme (W : Scheme.{0}) (s : W ⟶ Spec (.of R)) :
    ∃ Y : Sch R, ∃ e : Y.scheme.left ≅ W, e.hom ≫ s = Y.scheme.hom := by
  obtain ⟨Y,⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := toOver R) (Over.mk s)
  exact ⟨Y,(Over.forget _).mapIso e,Over.w e.hom⟩

lemma exists_open_range (V : X.scheme.left.Opens) :
    ∃ (Y : Sch R) (u : Y ⟶ X), IsOpenImmersion u.scheme.left ∧ Set.range u.scheme.left = V := by
  obtain ⟨Y,e,he⟩ := exists_with_scheme _ (V.ι ≫ X.scheme.hom)
  obtain ⟨u,hu⟩ := exists_natHom (X := X) (e.hom ≫ V.ι) (by rw [Category.assoc, he])
  refine ⟨Y,u,by rw [hu]; infer_instance,?_⟩
  rw [hu]
  exact (e.hom.surjective.range_comp V.ι).trans V.range_ι

namespace OpenSub

variable (P : X.OpenSub)

lemma exists_ofHom :
    ∃ (Y : Sch R) (u : Y ⟶ X) (_ : IsOpenImmersion u.scheme.left), ofHom u = P := by
  obtain ⟨Y,u,_,h⟩ := exists_open_range P.opens
  refine ⟨Y,u,‹_›,opens_injective ?_⟩
  rw [opens_ofHom]
  exact SetLike.coe_injective h

abbrev pt (a : R →+* S) := {x : X.pt a // P.contains x}

@[instance_reducible]
def map (i : S →+* T) (h : i.comp a = b) (x : P.pt a) : P.pt b :=
  ⟨X.map i h x.val, P.contains_map x.property i h⟩

def ofHomPt (u : Y ⟶ X) [IsOpenImmersion u.scheme.left] (a : R →+* S) :
    Y.pt a ≃ (ofHom u).pt a :=
  Equiv.ofInjective _ (u.app_injective_of_mono a)

lemma representable :
    Nonempty (SchemeModel (fun a => P.pt a) (fun i h => P.map i h)) := by
  obtain ⟨Y,u,_,rfl⟩ := P.exists_ofHom
  refine ⟨modelVia Y (fun a => (ofHomPt u a).symm) ?_⟩
  intro S T _ _ a b i h x
  apply (ofHomPt u b).injective
  obtain ⟨y,rfl⟩ := (ofHomPt u a).surjective x
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  exact Subtype.ext (u.naturality i h y).symm

/-- The open subscheme. -/
@[instance_reducible]
def obj : Sch R where
  pt := P.pt
  map := P.map
  representable := P.representable

@[instance_reducible]
def ι : P.obj ⟶ X :=
  ⟨fun _ => Subtype.val, fun _ _ _ => rfl⟩

instance : Mono P.ι :=
  (mono_iff_app _).mpr (fun _ => Subtype.val_injective)

@[instance_reducible]
def lift (u : Y ⟶ X)
    (h : ∀ {S} [CommRing S] {a : R →+* S} (x : Y.pt a), P.contains (u.app a x)) :
    Y ⟶ P.obj where
  app a x := ⟨u.app a x, h x⟩
  naturality i hi x := Subtype.ext (u.naturality i hi x)

@[instance_reducible]
def isoOfHom (u : Y ⟶ X) [IsOpenImmersion u.scheme.left] :
    Y ≅ (ofHom u).obj :=
  isoOfBijective ((ofHom u).lift u (fun x => ⟨x,rfl⟩))
    (fun a => (ofHomPt u a).bijective)

instance : IsOpenImmersion P.ι.scheme.left := by
  obtain ⟨Y,u,_,rfl⟩ := P.exists_ofHom
  let v := (isoOfHom u).hom
  have : IsIso v.scheme.left := (isIso_scheme_iff _).mpr inferInstance
  apply (MorphismProperty.cancel_left_of_respectsIso (@IsOpenImmersion) v.scheme.left _).mp
  rw [← Over.comp_left, ← scheme_comp]
  exact inferInstanceAs (IsOpenImmersion u.scheme.left)

lemma range_ι_app (x : X.pt a) :
    x ∈ Set.range (P.ι.app a) ↔ P.contains x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  exact fun h => ⟨⟨x,h⟩,rfl⟩

@[simp] lemma ofHom_ι : ofHom P.ι = P :=
  ext (fun x => P.range_ι_app x)

lemma opensRange_ι : P.ι.scheme.left.opensRange = P.opens := by
  rw [← opens_ofHom, ofHom_ι]

lemma range_ι : Set.range P.ι.scheme.left = P.opens :=
  congrArg (·.carrier) P.opensRange_ι

@[instance_reducible]
def inclusion {P Q : X.OpenSub} (h : P ≤ Q) : P.obj ⟶ Q.obj :=
  Q.lift P.ι (fun x => contains_mono h x.property)

@[reassoc (attr := simp)]
lemma inclusion_ι {P Q : X.OpenSub} (h : P ≤ Q) :
    inclusion h ≫ Q.ι = P.ι := rfl

instance {P Q : X.OpenSub} (h : P ≤ Q) : IsOpenImmersion (inclusion h).scheme.left := by
  have : IsOpenImmersion ((inclusion h).scheme.left ≫ Q.ι.scheme.left) := by
    rw [← Over.comp_left, ← scheme_comp, inclusion_ι]
    infer_instance
  exact IsOpenImmersion.of_comp _ Q.ι.scheme.left

@[instance_reducible]
def restrict (u : Y ⟶ X) : (P.pull u).obj ⟶ P.obj :=
  P.lift ((P.pull u).ι ≫ u) (fun x => x.property)

lemma restrict_square (u : Y ⟶ X) :
    PtPullback (P.pull u).ι (P.restrict u) u P.ι where
  w := rfl
  ext h _ := Subtype.ext h
  lift y x e := by
    change u.app _ y = x.val at e
    exact ⟨⟨y, show P.contains _ from e.symm ▸ x.property⟩,rfl,Subtype.ext e⟩

lemma inf_square (Q : X.OpenSub) :
    PtPullback (inclusion (inf_le_left (b := Q))) (inclusion inf_le_right) P.ι Q.ι where
  w := rfl
  ext h _ := Subtype.ext (congrArg (fun z : P.obj.pt _ => z.val) h)
  lift x y e := by
    obtain ⟨x,hx⟩ := x
    obtain ⟨y,hy⟩ := y
    change x = y at e
    subst y
    exact ⟨⟨x,(contains_inf ..).mpr ⟨hx,hy⟩⟩,rfl,rfl⟩

lemma obj_bc (a : R →+* S) : (P.bc a).obj = P.obj.bc a := rfl

lemma ι_bc (a : R →+* S) : (P.bc a).ι = P.ι.bc a := rfl

end OpenSub

def TestedByFields (p : PtPred X) : Prop :=
  ∀ {S} [CommRing S] {a : R →+* S} (x : X.pt a),
    p x ↔ ∀ {K} [Field K] (i : S →+* K), p (X.map (g := i.comp a) i rfl x)

open IsLocalRing

lemma exists_spMap_field (z : Spec (.of S)) :
    ∃ (K : Type) (_ : Field K) (i : S →+* K), spMap i (closedPoint K) = z := by
  refine ⟨_,inferInstance,spPreimage ((Spec (.of S)).fromSpecResidueField z),?_⟩
  rw [spMap_spPreimage]
  exact Scheme.fromSpecResidueField_apply z _

lemma OpenSub.testedByFields (P : X.OpenSub) : TestedByFields P.contains := by
  intro S _ a x
  refine ⟨fun hx K _ i => P.contains_map hx i _, fun h => (P.contains_iff x).mpr ?_⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨K,_,i,rfl⟩ := exists_spMap_field z
  have hz := (P.contains_local _).mp (h i)
  rw [support, probe_map] at hz
  exact hz

lemma TestedByFields.congr {p q : PtPred X} (hp : TestedByFields p) (hq : TestedByFields q)
    (h : ∀ {K} [Field K] {a : R →+* K} (x : X.pt a), p x ↔ q x) :
    @p = @q := by
  funext S _ a x
  apply propext
  refine (hp x).trans (Iff.trans ?_ (hq x).symm)
  exact forall_congr' (fun _ => forall_congr' fun _ => forall_congr' fun _ => h _)

universe v

lemma DefinesOpen.of_atlas {ι : Type v} (p : PtPred X) (hp : TestedByFields p)
    {c : ι → X.AffChart} (hc : IsAtlas c)
    (h : ∀ j, ∃ V : (Spec (.of (c j).S)).Opens,
      ∀ {K} [Field K] {a : R →+* K} (i : (c j).S →+* K) (hi : i.comp (c j).a = a),
        p (X.map i hi (c j).pt) ↔ spMap i (closedPoint K) ∈ V) :
    DefinesOpen p := by
  choose V hV using h
  let W : X.scheme.left.Opens :=
    ⟨⋃ j, (X.probe (c j).pt) '' (V j),
      isOpen_iUnion fun j => (X.probe (c j).pt).isOpenEmbedding.isOpenMap _ (V j).isOpen⟩
  let P := OpenSub.ofOpens W
  suffices e : @p = @P.contains by rw [e]; exact P.definesOpen
  apply hp.congr P.testedByFields
  intro K _ a x
  rw [P.contains_local, show P.opens = W from OpenSub.opens_ofOpens _]
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := hc.exists_contains x
    obtain ⟨i,hi,rfl⟩ := (c j).exists_lift hj
    rw [support, probe_map]
    exact Set.mem_iUnion.mpr ⟨j,_,(hV j i hi).mp hx,rfl⟩
  · intro hx
    obtain ⟨j,z,hz,e⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i,hi,rfl⟩ := (c j).exists_lift (((c j).contains_iff x).mpr ⟨z,e⟩)
    rw [support, probe_map] at e
    have : z = spMap i (closedPoint K) := (X.probe (c j).pt).isOpenEmbedding.injective e
    exact (hV j i hi).mpr (this ▸ hz)

/-- Inverse images along affine probes detect open subfunctors. -/
lemma DefinesOpen.of_affine (p : PtPred X)
    (h : ∀ {S} [CommRing S] {a : R →+* S} (x : X.pt a), ∃ V : (Spec (.of S)).Opens,
      ∀ {T} [CommRing T] (i : S →+* T),
        p (X.map (g := i.comp a) i rfl x) ↔ Set.range (spMap i) ⊆ V) :
    DefinesOpen p := by
  have hp : TestedByFields p := by
    intro S _ a x
    obtain ⟨V,hV⟩ := h x
    have e : p (X.map (g := a) (.id S) rfl x) ↔ Set.range (spMap (.id S)) ⊆ V :=
      hV (.id S)
    rw [X.map_id, spMap_id] at e
    refine e.trans ⟨fun hall K _ i => (hV i).mpr (fun z _ => hall ⟨z,rfl⟩), ?_⟩
    intro k z _
    obtain ⟨K,_,i,rfl⟩ := exists_spMap_field z
    exact (hV i).mp (k i) ⟨_,rfl⟩
  obtain ⟨ι,c,hc⟩ := X.exists_atlas
  apply of_atlas p hp hc
  intro j
  obtain ⟨V,hV⟩ := h (c j).pt
  refine ⟨V,?_⟩
  intro K _ a i hi
  subst a
  refine (hV i).trans ⟨fun h => h ⟨_,rfl⟩, ?_⟩
  rintro hz _ ⟨z,rfl⟩
  rw [show z = closedPoint K from Subsingleton.elim (α := PrimeSpectrum K) _ _]
  exact hz

end Sch

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
