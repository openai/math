module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

/-!
# Products
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {ι κ : Type} [Finite ι] [Finite κ]
variable {K : Type} [Field K]

namespace Sch

def trivialModel (R : Type) [CommRing R] :
    SchemeModel (R := R) (fun _ => PUnit) (fun _ _ => id) where
  obj := Over.mk (𝟙 _)
  equiv _ :=
    { toFun := fun _ => Over.mkIdTerminal.from _
      invFun := fun _ => .unit
      left_inv := fun _ => rfl
      right_inv := fun _ => Over.mkIdTerminal.hom_ext _ _ }
  naturality _ _ _ := Over.mkIdTerminal.hom_ext _ _

@[instance_reducible]
def trivial (R : Type) [CommRing R] : Sch R where
  pt _ := PUnit
  map _ _ := id
  representable := ⟨trivialModel R⟩

variable {X Y : Sch R}

open MonoidalCategory CartesianMonoidalCategory in
def prodModel (m : X.Model) (n : Y.Model) :
    SchemeModel (fun f => X.pt f × Y.pt f) (fun i h => Prod.map (X.map i h) (Y.map i h)) where
  obj := m.obj ⊗ n.obj
  equiv f := ((m.equiv f).prodCongr (n.equiv f)).trans liftEquiv
  naturality i h x := by
    simp [m.naturality, n.naturality]

@[instance_reducible]
def prod (X Y : Sch R) : Sch R where
  pt f := X.pt f × Y.pt f
  map i h := Prod.map (X.map i h) (Y.map i h)
  representable := ⟨prodModel X.model Y.model⟩

def piModel {Z : ι → Sch R} (m : ∀ i, (Z i).Model) :
    SchemeModel (fun f => ∀ i, (Z i).pt f)
      (fun j h x i => (Z i).map j h (x i)) where
  obj := ∏ᶜ fun i => (m i).obj
  equiv f :=
    { toFun := fun x => Pi.lift (fun i => (m i).equiv f (x i))
      invFun := fun u i => ((m i).equiv f).symm (u ≫ Pi.π _ i)
      left_inv := fun x => by funext i; simp
      right_inv := fun u => by ext1; simp }
  naturality j h x := by ext1; simp [SchemeModel.naturality]

@[instance_reducible]
def pi (X : ι → Sch R) : Sch R where
  pt f := ∀ i, (X i).pt f
  map j h x i := (X i).map j h (x i)
  representable := ⟨piModel (fun i => (X i).model)⟩

@[instance_reducible]
def prodFst (X Y : Sch R) : X.prod Y ⟶ X where
  app _ := Prod.fst
  naturality _ _ _ := rfl

@[instance_reducible]
def prodSnd (X Y : Sch R) : X.prod Y ⟶ Y where
  app _ := Prod.snd
  naturality _ _ _ := rfl

@[instance_reducible]
def prodLift {Z : Sch R} (u : Z ⟶ X) (v : Z ⟶ Y) : Z ⟶ X.prod Y where
  app f x := (u.app f x, v.app f x)
  naturality j h x := Prod.ext (u.naturality j h x) (v.naturality j h x)

@[instance_reducible]
def piπ (X : ι → Sch R) (i : ι) : pi X ⟶ X i where
  app _ x := x i
  naturality _ _ _ := rfl

@[instance_reducible]
def piLift {Z : ι → Sch R} (u : ∀ i, X ⟶ Z i) : X ⟶ pi Z where
  app f x i := (u i).app f x
  naturality j h x := funext (fun i => (u i).naturality j h x)

def modelOfIso (e : X ≅ Y) (m : Y.Model) : X.Model where
  obj := m.obj
  equiv f := (isoPt e f).trans (m.equiv f)
  naturality j h x := by
    change m.equiv _ (e.hom.app _ _) = _
    rw [e.hom.naturality, m.naturality]
    rfl

end Sch

namespace GS

@[instance_reducible]
def trivial (R : Type) [CommRing R] : GS R where
  pt _ := PUnit
  group _ := inferInstance
  map _ _ := .id _
  representable := (Sch.trivial R).representable

@[instance_reducible]
def prod (G H : GS R) : GS R where
  pt f := G.pt f × H.pt f
  group _ := inferInstance
  map j h := (G.map j h).prodMap (H.map j h)
  representable := (G.space.prod H.space).representable

@[instance_reducible]
def pi (G : ι → GS R) : GS R where
  pt f := ∀ i, (G i).pt f
  group _ := inferInstance
  map j h := AddMonoidHom.pi (fun i => ((G i).map j h).comp (Pi.evalAddMonoidHom _ i))
  representable := (Sch.pi (fun i => (G i).space)).representable

variable {G H D : GS R}

@[instance_reducible]
def prodFst (G H : GS R) : G.prod H ⟶ G where
  app _ := .fst _ _
  naturality _ _ _ := rfl

@[instance_reducible]
def prodSnd (G H : GS R) : G.prod H ⟶ H where
  app _ := .snd _ _
  naturality _ _ _ := rfl

@[instance_reducible]
def prodLift (u : D ⟶ G) (v : D ⟶ H) : D ⟶ G.prod H where
  app f := (u.app f).prod (v.app f)
  naturality j h x := Prod.ext (u.naturality j h x) (v.naturality j h x)

@[instance_reducible]
def piπ (G : ι → GS R) (i : ι) : pi G ⟶ G i where
  app _ := Pi.evalAddMonoidHom _ i
  naturality _ _ _ := rfl

@[instance_reducible]
def piLift {J : ι → GS R} (u : ∀ i, G ⟶ J i) : G ⟶ pi J where
  app f := AddMonoidHom.pi (fun i => (u i).app f)
  naturality j h x := funext (fun i => (u i).naturality j h x)

def modelOfIso (e : G ≅ H) (m : H.Model) : G.Model :=
  Sch.modelOfIso ((forgetSpace R).mapIso e) m

/-- Product over an empty type. -/
def piEmpty [IsEmpty ι] (J : ι → GS R) : pi J ≅ trivial R :=
  isoOfBijective 0 (fun f => by
    change Function.Bijective (fun (_ : ∀ i, (J i).pt f) => PUnit.unit)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0,rfl⟩⟩)

/-- Reindex a finite product. -/
@[instance_reducible]
def piReindex (J : κ → GS R) (e : ι ≃ κ) : pi J ≅ pi (fun i => J (e i)) :=
  isoOfBijective (piLift fun i => piπ J (e i))
    (fun f => (Equiv.piCongrLeft (fun i => (J i).pt f) e).symm.bijective)

/-- Split off a factor. -/
@[instance_reducible]
def piOption (J : Option ι → GS R) :
    pi J ≅ (J none).prod (pi (fun i => J (some i))) :=
  isoOfBijective (prodLift (piπ J none) (piLift fun i => piπ J (some i)))
    (fun f => (Equiv.piOptionEquivProd (β := fun i => (J i).pt f)).bijective)

/-- A property invariant under isomorphism, stable under binary products, and holding on the
trivial group is stable under finite products. -/
lemma pi_property (P : GS R → Prop)
    (iso : ∀ {G H} (_ : G ≅ H), P H → P G)
    (unit : P (trivial R))
    (mul : ∀ {G H}, P G → P H → P (prod G H)) :
    ∀ (J : ι → GS R), (∀ i, P (J i)) → P (pi J) := by
  let Q (ι : Type) := ∀ [Finite ι] (J : ι → GS R), (∀ i, P (J i)) → P (pi J)
  apply Finite.induction_empty_option (P := Q) _ _ _ ι
  · intro α β e ih _ J h
    have := Finite.of_equiv _ e.symm
    exact iso (piReindex J e) (ih _ (fun i => h _))
  · intro _ J _; exact iso (piEmpty J) unit
  · intro α _ ih _ J h
    exact iso (piOption J) (mul (h _) (ih _ (fun i => h _)))

lemma IsAV.of_iso {G H : GS K} (e : G ≅ H) [h : H.IsAV] : G.IsAV := by
  obtain ⟨m,hm⟩ := h.exists_model
  exact ⟨modelOfIso e m, hm⟩

lemma geomInt_iso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    GeometricallyIntegral f := by
  constructor
  intro K _ a Z p q h
  have := h.isIso_snd_of_isIso
  exact AlgebraicGeometry.IsIntegral.of_isIso (inv q)

instance : (trivial K).IsAV where
  exists_model := by
    refine ⟨Sch.trivialModel K, ?_⟩
    exact ⟨inferInstanceAs (Smooth (𝟙 (Spec (.of K)))),
      inferInstanceAs (IsProper (𝟙 (Spec (.of K)))), geomInt_iso (𝟙 _)⟩

lemma geomInt_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Smooth f] [LocallyOfFiniteType g] [GeometricallyIntegral f] [GeometricallyIntegral g] :
    GeometricallyIntegral (f ≫ g) := by
  constructor
  intro K _ a W p q h
  let k := pullback.lift (p ≫ f) q ((Category.assoc _ _ _).trans h.w)
  have s : IsPullback p k f (pullback.fst g a) := by
    apply IsPullback.of_bot _ _ (.of_hasPullback g a)
    · unfold k; rw [pullback.lift_snd]; exact h
    · exact (pullback.lift_fst _ _ _).symm
  have : GeometricallyIntegral k := MorphismProperty.of_isPullback s inferInstance
  have : Smooth k := MorphismProperty.of_isPullback s inferInstance
  have : AlgebraicGeometry.IsIntegral (pullback g a) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback g a)
  have : IsLocallyNoetherian (pullback g a) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g a)
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian k

instance (G H : GS K) [hG : G.IsAV] [hH : H.IsAV] : (prod G H).IsAV where
  exists_model := by
    obtain ⟨m,h₁,h₂,h₃⟩ := hG.exists_model
    obtain ⟨n,h₄,h₅,h₆⟩ := hH.exists_model
    refine ⟨Sch.prodModel m n, ?_⟩
    change Smooth (pullback.fst m.obj.hom n.obj.hom ≫ m.obj.hom) ∧
      IsProper (pullback.fst m.obj.hom n.obj.hom ≫ m.obj.hom) ∧
      GeometricallyIntegral (pullback.fst m.obj.hom n.obj.hom ≫ m.obj.hom)
    exact ⟨inferInstance, inferInstance, geomInt_comp _ _⟩

instance (G : ι → GS K) [h : ∀ i, (G i).IsAV] : (pi G).IsAV :=
  pi_property IsAV (fun e _ => IsAV.of_iso e) inferInstance
    (fun _ _ => by infer_instance) G h

@[instance_reducible]
def prodMap {G' H' : GS R} (u : G ⟶ G') (v : H ⟶ H') : prod G H ⟶ prod G' H' :=
  prodLift (prodFst _ _ ≫ u) (prodSnd _ _ ≫ v)

@[instance_reducible]
def prodInl (G H : GS R) : G ⟶ prod G H := prodLift (𝟙 G) 0

@[instance_reducible]
def prodInr (G H : GS R) : H ⟶ prod G H := prodLift 0 (𝟙 H)

variable {J J' : ι → GS R}

@[instance_reducible]
def piMap (u : ∀ i, J i ⟶ J' i) : pi J ⟶ pi J' :=
  piLift (fun i => piπ J i ≫ u i)

/-- Insertion into a finite product. -/
def piι (J : ι → GS R) (i : ι) : J i ⟶ pi J := by
  classical
  exact piLift (fun j => if h : i = j then eqToHom (congrArg J h) else 0)

@[simp] lemma prodLift_fst (u : D ⟶ G) (v : D ⟶ H) :
    prodLift u v ≫ prodFst G H = u := rfl

@[simp] lemma prodLift_snd (u : D ⟶ G) (v : D ⟶ H) :
    prodLift u v ≫ prodSnd G H = v := rfl

@[simp] lemma piLift_π (u : ∀ i, G ⟶ J i) (i : ι) :
    piLift u ≫ piπ J i = u i := rfl

@[simp] lemma piι_π_same (J : ι → GS R) (i : ι) :
    piι J i ≫ piπ J i = 𝟙 _ := by simp [piι]

@[simp] lemma piι_π_ne (J : ι → GS R) {i j : ι} (h : i ≠ j) :
    piι J i ≫ piπ J j = 0 := by simp [piι, h]

lemma pi_ext {u v : G ⟶ pi J} (h : ∀ i, u ≫ piπ J i = v ≫ piπ J i) : u = v := by
  ext S _ f x; funext i
  exact congr($(h i).app f x)

lemma prod_ext {u v : D ⟶ prod G H}
    (h : u ≫ prodFst G H = v ≫ prodFst G H)
    (h' : u ≫ prodSnd G H = v ≫ prodSnd G H) : u = v := by
  refine hom_ext (fun f x => Prod.ext ?_ ?_)
  · exact congr($(h).app f x)
  · exact congr($(h').app f x)

lemma prod_total (G H : GS R) :
    (prodFst G H ≫ prodInl G H) + (prodSnd G H ≫ prodInr G H) = 𝟙 _ := by
  apply prod_ext <;> simp [prodInl, prodInr]

lemma pi_total {ι : Type} [Fintype ι] (J : ι → GS R) :
    ∑ i, (piπ J i ≫ piι J i) = 𝟙 _ := by
  apply pi_ext
  intro i
  rw [Preadditive.sum_comp, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

@[simp] lemma piπ_app (J : ι → GS R) (i : ι) (f : R →+* S) (x : (pi J).pt f) :
    (piπ J i).app f x = x i := rfl

lemma piι_app [DecidableEq ι] (J : ι → GS R) (i : ι) (f : R →+* S) (x : (J i).pt f) :
    (piι J i).app f x = (Pi.single i x : ∀ i, (J i).pt f) := by
  funext j
  change (piι J i ≫ piπ J j).app f x = _
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

@[simp] lemma piLift_app (u : ∀ i, G ⟶ J i) (f : R →+* S) (x : G.pt f) (i : ι) :
    (piLift u).app f x i = (u i).app f x := rfl

end GS

namespace AV

@[instance_reducible]
def trivial (K : Type) [Field K] : AV K where
  toGS := GS.trivial K
  isAV := inferInstance

@[instance_reducible]
def prod (A B : AV K) : AV K where
  toGS := A.toGS.prod B
  isAV := inferInstance

@[instance_reducible]
def pi (A : ι → AV K) : AV K where
  toGS := GS.pi (fun i => (A i).toGS)
  isAV := inferInstance

end AV

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
