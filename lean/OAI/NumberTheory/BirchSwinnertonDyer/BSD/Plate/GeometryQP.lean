module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QProj

/-!
# Category of smooth quasi-projective schemes over an affine base
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

/-- A smooth quasi-projective scheme of finite presentation over an affine base. -/
structure QP (R : Type) [CommRing R] where
  space : Sch R
  smooth : Smooth space.scheme.hom
  qc : QuasiCompact space.scheme.hom
  qp : QProj space

namespace QP

attribute [instance] smooth qc

variable {I J : Type} [Finite I] [Finite J]
variable {X Y Z W : QP R}

/-- Proper, equivalently projective. -/
abbrev Proj (X : QP R) := IsProper X.space.scheme.hom

/-- Of pure relative dimension `n`. -/
abbrev Dim (X : QP R) (n : ℕ) := SmoothOfRelativeDimension n X.space.scheme.hom

@[ext]
structure Hom (X Y : QP R) where
  hom : X.space ⟶ Y.space

instance : Category (QP R) where
  Hom := Hom
  id X := ⟨𝟙 X.space⟩
  comp u v := ⟨u.hom ≫ v.hom⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp]
lemma id_hom (X : QP R) : (𝟙 X : X ⟶ X).hom = 𝟙 X.space := rfl

@[simp]
lemma comp_hom (u : X ⟶ Y) (v : Y ⟶ Z) : (u ≫ v).hom = u.hom ≫ v.hom := rfl

/-- Forget smoothness and quasi-projectivity. -/
@[instance_reducible]
def toSch (R : Type) [CommRing R] : QP R ⥤ Sch R where
  obj := space
  map := Hom.hom

@[ext]
lemma hom_ext {u v : X ⟶ Y} (h : u.hom = v.hom) : u = v :=
  Hom.ext h

instance : (toSch R).Faithful where
  map_injective := hom_ext

instance : (toSch R).Full where
  map_surjective i := ⟨⟨i⟩, rfl⟩

instance : Small.{0} (X ⟶ Y) := small_of_injective (toSch R).map_injective

instance (u : X ⟶ Y) [IsIso u] : IsIso u.hom :=
  inferInstanceAs (IsIso ((toSch R).map u))

instance (u : X ⟶ Y) [IsIso u] : IsIso u.hom.scheme.left :=
  (Sch.isIso_scheme_iff _).mpr inferInstance

lemma isIso_iff (u : X ⟶ Y) : IsIso u ↔ IsIso u.hom :=
  ⟨fun _ => inferInstance, fun h => by
    have : IsIso ((toSch R).map u) := h
    exact isIso_of_reflects_iso u (toSch R)⟩

@[instance_reducible]
def isoMk (e : X.space ≅ Y.space) : X ≅ Y where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

instance separated (X : QP R) : IsSeparated X.space.scheme.hom := X.qp.separated

instance (X : QP R) : CompactSpace X.space.scheme.left :=
  (quasiCompact_iff_compactSpace _).mp X.qc

instance Hom.lfp (u : X ⟶ Y) : LocallyOfFinitePresentation u.hom.scheme.left where
  finitePresentation_appLE := by
    intro V hV W hW e
    apply RingHom.FinitePresentation.of_comp_finiteType
      (Y.space.scheme.hom.appLE ⊤ V (by simp)).hom
    · rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE, Over.w]
      exact Scheme.Hom.finitePresentation_appLE _ (isAffineOpen_top _) hW _
    · exact Y.space.scheme.hom.finiteType_appLE (isAffineOpen_top _) hV _

instance Hom.qc (u : X ⟶ Y) : QuasiCompact u.hom.scheme.left := by
  have h := X.qc
  rw [← Over.w u.hom.scheme] at h
  exact QuasiCompact.of_comp _ Y.space.scheme.hom

instance Hom.separated (u : X ⟶ Y) : IsSeparated u.hom.scheme.left := by
  have h := X.separated
  rw [← Over.w u.hom.scheme] at h
  exact IsSeparated.of_comp _ Y.space.scheme.hom

lemma Proj.proper (h : X.Proj) (u : X ⟶ Y) : IsProper u.hom.scheme.left := by
  rw [Proj, ← Over.w u.hom.scheme] at h
  exact IsProper.of_comp _ Y.space.scheme.hom

lemma Proj.of_proper (h : Y.Proj) (u : X ⟶ Y) [IsProper u.hom.scheme.left] : X.Proj := by
  rw [Proj, ← Over.w u.hom.scheme]
  infer_instance

variable {m n : ℕ}

lemma Dim.of_etale (h : Y.Dim n) (u : X ⟶ Y) [Etale u.hom.scheme.left] : X.Dim n := by
  rw [Dim, ← Over.w u.hom.scheme]
  rw [← Nat.zero_add n]
  infer_instance

@[instance_reducible]
def bc (X : QP R) (a : R →+* S) : QP S where
  space := X.space.bc a
  smooth := GeoOps.prop_bc_obj @Smooth X.smooth a
  qc := GeoOps.prop_bc_obj @QuasiCompact X.qc a
  qp := X.qp.bc a

@[instance_reducible]
def Hom.bc (u : X ⟶ Y) (a : R →+* S) : X.bc a ⟶ Y.bc a :=
  ⟨u.hom.bc a⟩

@[instance_reducible]
def baseChange (a : R →+* S) : QP R ⥤ QP S where
  obj X := X.bc a
  map u := u.bc a

lemma baseChange_comp (a : R →+* S) (b : S →+* T) :
    baseChange a ⋙ baseChange b = baseChange (b.comp a) := rfl

lemma baseChange_id (R : Type) [CommRing R] :
    baseChange (.id R) = 𝟭 (QP R) := rfl

lemma Proj.bc (h : X.Proj) (a : R →+* S) : (X.bc a).Proj :=
  GeoOps.prop_bc_obj @IsProper h a

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma Dim.bc (h : X.Dim n) (a : R →+* S) : (X.bc a).Dim n :=
  GeoOps.prop_bc_obj (@SmoothOfRelativeDimension n) h a

lemma Hom.prop_bc (u : X ⟶ Y) (P : MorphismProperty Scheme)
    [P.IsStableUnderBaseChange] (h : P u.hom.scheme.left) (a : R →+* S) :
    P (u.bc a).hom.scheme.left :=
  Sch.prop_bc _ _ h a

attribute [local instance] Sch.trivial_isIso

/-- The terminal object. -/
@[instance_reducible]
def trivial (R : Type) [CommRing R] : QP R where
  space := Sch.trivial R
  smooth := by infer_instance
  qc := by infer_instance
  qp := QProj.trivial R

instance : IsIso (trivial R).space.scheme.hom := Sch.trivial_isIso

lemma trivial_proj (R : Type) [CommRing R] : (trivial R).Proj := inferInstance

lemma trivial_dim (R : Type) [CommRing R] : (trivial R).Dim 0 := inferInstance

@[instance_reducible]
def toTrivial (X : QP R) : X ⟶ trivial R := ⟨X.space.toTrivial⟩

instance : Subsingleton (X ⟶ trivial R) := ⟨fun _ _ => Eq.trans (b := X.toTrivial) rfl rfl⟩

@[instance_reducible]
def trivialIsTerminal (R : Type) [CommRing R] : IsTerminal (trivial R) :=
  IsTerminal.ofUniqueHom toTrivial fun _ _ => rfl

lemma prop_toTrivial (P : MorphismProperty Scheme) [P.RespectsIso] (X : QP R) :
    P X.toTrivial.hom.scheme.left ↔ P X.space.scheme.hom := by
  rw [← Over.w X.toTrivial.hom.scheme, P.cancel_right_of_respectsIso]

@[instance_reducible]
def prod (X Y : QP R) : QP R where
  space := X.space.prod Y.space
  smooth := GeoOps.prop_prod @Smooth X.smooth Y.smooth
  qc := GeoOps.prop_prod @QuasiCompact X.qc Y.qc
  qp := X.qp.prod Y.qp

@[instance_reducible]
def prodFst (X Y : QP R) : X.prod Y ⟶ X := ⟨Sch.prodFst _ _⟩

@[instance_reducible]
def prodSnd (X Y : QP R) : X.prod Y ⟶ Y := ⟨Sch.prodSnd _ _⟩

@[instance_reducible]
def prodLift (u : Z ⟶ X) (v : Z ⟶ Y) : Z ⟶ X.prod Y :=
  ⟨Sch.prodLift u.hom v.hom⟩

@[simp]
lemma prodLift_fst (u : Z ⟶ X) (v : Z ⟶ Y) : prodLift u v ≫ prodFst X Y = u := rfl
@[simp]
lemma prodLift_snd (u : Z ⟶ X) (v : Z ⟶ Y) : prodLift u v ≫ prodSnd X Y = v := rfl

lemma prod_ext {u v : Z ⟶ X.prod Y}
    (h : u ≫ prodFst X Y = v ≫ prodFst X Y)
    (k : u ≫ prodSnd X Y = v ≫ prodSnd X Y) : u = v :=
  congrArg₂ prodLift h k

@[instance_reducible]
def Hom.prod (u : X ⟶ Z) (v : Y ⟶ W) : X.prod Y ⟶ Z.prod W :=
  prodLift (prodFst _ _ ≫ u) (prodSnd _ _ ≫ v)

@[instance_reducible]
def diagonal (X : QP R) : X ⟶ X.prod X := prodLift (𝟙 X) (𝟙 X)

instance : IsClosedImmersion X.diagonal.hom.scheme.left := X.space.diagonal_isClosedImmersion

@[instance_reducible]
def prodFunctor (R : Type) [CommRing R] : QP R × QP R ⥤ QP R where
  obj p := p.1.prod p.2
  map f := f.1.prod f.2

@[instance_reducible]
def prodIsLimit (X Y : QP R) :
    IsLimit (BinaryFan.mk (prodFst X Y) (prodSnd X Y)) :=
  BinaryFan.isLimitMk (fun s => prodLift s.fst s.snd) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h k => prod_ext h k)

lemma prop_prodFst (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    (h : P Y.space.scheme.hom) : P (prodFst X Y).hom.scheme.left :=
  Sch.prodFst_prop P h

lemma prop_prodSnd (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    (h : P X.space.scheme.hom) : P (prodSnd X Y).hom.scheme.left :=
  Sch.prodSnd_prop P h

lemma Hom.prop_prod (u : X ⟶ Z) (v : Y ⟶ W)
    (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (h : P u.hom.scheme.left) (k : P v.hom.scheme.left) : P (u.prod v).hom.scheme.left :=
  GeoOps.prodHom_prop P _ _ h k

instance : Smooth (prodFst X Y).hom.scheme.left := prop_prodFst @Smooth Y.smooth
instance : Smooth (prodSnd X Y).hom.scheme.left := prop_prodSnd @Smooth X.smooth

lemma Proj.prod (h : X.Proj) (k : Y.Proj) : (X.prod Y).Proj :=
  GeoOps.prop_prod @IsProper h k

lemma Dim.prod (h : X.Dim m) (k : Y.Dim n) : (X.prod Y).Dim (m+n) := by
  have : SmoothOfRelativeDimension _ (prodSnd X Y).hom.scheme.left :=
    prop_prodSnd (@SmoothOfRelativeDimension m) h
  rw [Dim, ← Over.w (prodSnd X Y).hom.scheme]
  infer_instance

local instance : MorphismProperty.IsMultiplicative @Smooth where
  id_mem _ := inferInstance

@[instance_reducible]
def pi (Z : I → QP R) : QP R where
  space := Sch.pi fun i => (Z i).space
  smooth := GeoOps.prop_pi @Smooth (fun _ => smooth _)
  qc := GeoOps.prop_pi @QuasiCompact (fun _ => qc _)
  qp := QProj.pi fun _ => qp _

section Pi
variable {A B : I → QP R}

@[instance_reducible]
def piπ (A : I → QP R) (i : I) : pi A ⟶ A i := ⟨Sch.piπ _ i⟩

@[instance_reducible]
def piLift (u : ∀ i, X ⟶ A i) : X ⟶ pi A := ⟨Sch.piLift fun i => (u i).hom⟩

@[simp]
lemma piLift_π (u : ∀ i, X ⟶ A i) (i : I) : piLift u ≫ piπ A i = u i := rfl

lemma pi_ext {u v : X ⟶ pi A} (h : ∀ i, u ≫ piπ A i = v ≫ piπ A i) : u = v :=
  congrArg piLift (funext h)

@[instance_reducible]
def piMap (u : ∀ i, A i ⟶ B i) : pi A ⟶ pi B := piLift fun i => piπ A i ≫ u i

@[instance_reducible]
def piIsLimit (A : I → QP R) : IsLimit (Fan.mk (pi A) (piπ A)) :=
  Fan.IsLimit.mk _ (fun s => piLift s.proj) (fun _ _ => rfl)
    (fun _ _ h => pi_ext h)

lemma proj_pi (h : ∀ i, (A i).Proj) : (pi A).Proj :=
  GeoOps.prop_pi @IsProper h

end Pi

@[instance_reducible]
def affine (R : Type) [CommRing R] (I : Type) [Finite I] : QP R where
  space := Sch.affineSpace R I
  smooth := inferInstance
  qc := by have := GeoOps.affineSpace_isAffine R I; infer_instance
  qp := QProj.affine R I

lemma affine_dim (R : Type) [CommRing R] (I : Type) [Finite I] :
    (affine R I).Dim (Nat.card I) :=
  inferInstanceAs (SmoothOfRelativeDimension _ (Sch.affineSpace R I).scheme.hom)

instance : IsAffine (affine R I).space.scheme.left := GeoOps.affineSpace_isAffine R I

@[instance_reducible]
def ps (R : Type) [CommRing R] (I : Type) [Finite I] : QP R where
  space := PS R I
  smooth := inferInstance
  qc := inferInstance
  qp := QProj.ps R I

lemma ps_dim (R : Type) [CommRing R] (I : Type) [Finite I] :
    (ps R I).Dim (Nat.card I - 1) :=
  PS.smoothOfRelativeDimension _ _

lemma ps_proj (R : Type) [CommRing R] (I : Type) [Finite I] :
    (ps R I).Proj :=
  inferInstanceAs (IsProper (PS R I).scheme.hom)

@[instance_reducible]
def affineIncl (R : Type) [CommRing R] (I : Type) [Finite I] :
    affine R I ⟶ ps R (Option I) :=
  ⟨GeoOps.affineIncl R I⟩

instance : IsOpenImmersion (affineIncl R I).hom.scheme.left :=
  inferInstanceAs (IsOpenImmersion (GeoOps.affineIncl R I).scheme.left)

lemma exists_immersion (X : QP R) :
    ∃ (I : Type) (_ : Finite I) (i : X ⟶ ps R I), IsImmersion i.hom.scheme.left := by
  obtain ⟨I,_,i,h⟩ := X.qp
  exact ⟨I,‹_›,⟨i⟩,h⟩

lemma Proj.exists_closed (h : X.Proj) :
    ∃ (I : Type) (_ : Finite I) (i : X ⟶ ps R I), IsClosedImmersion i.hom.scheme.left := by
  obtain ⟨I,_,i,h⟩ := X.qp.exists_closed h
  exact ⟨I,‹_›,⟨i⟩,h⟩

lemma exists_affine_closed (X : QP R) [IsAffine X.space.scheme.left] :
    ∃ (n : ℕ) (i : X ⟶ affine R (Fin n)), IsClosedImmersion i.hom.scheme.left := by
  obtain ⟨n,i,h⟩ := GeoOps.exists_affine_closed X.space
  exact ⟨n,⟨i⟩,h⟩

@[instance_reducible]
def ofAffine (A : Sch R) (h : IsAffine A.scheme.left) (s : Smooth A.scheme.hom) :
    QP R where
  space := A
  smooth := s
  qc := inferInstance
  qp := QProj.of_affine _

@[instance_reducible]
def spec (a : R →+* S) (h : a.Smooth) : QP R :=
  ofAffine (Sch.spec a) (GeoOps.spec_isAffine a) <| by
    apply (MorphismProperty.cancel_left_of_respectsIso (@Smooth)
      ((Sch.spec a).probe (Sch.specId a)) _).mp
    rw [Sch.probe_over]
    exact HasRingHomProperty.Spec_iff.mpr h

instance (a : R →+* S) (h : a.Smooth) : IsAffine (spec a h).space.scheme.left :=
  GeoOps.spec_isAffine a

@[instance_reducible]
def chart (X : QP R) (c : X.space.AffChart) : QP R :=
  spec c.a c.smooth

instance (c : X.space.AffChart) : IsAffine (X.chart c).space.scheme.left :=
  GeoOps.spec_isAffine c.a

@[instance_reducible]
def chartι (X : QP R) (c : X.space.AffChart) : X.chart c ⟶ X := ⟨c.hom⟩

instance (c : X.space.AffChart) : IsOpenImmersion (X.chartι c).hom.scheme.left :=
  inferInstanceAs (IsOpenImmersion c.hom.scheme.left)

@[instance_reducible]
def ofSmooth (X : QP R) {A : Sch R} (u : A ⟶ X.space)
    (h : Smooth u.scheme.left) (q : QuasiCompact u.scheme.left)
    (p : QProj A) : QP R where
  space := A
  smooth := by rw [← Over.w u.scheme]; infer_instance
  qc := by rw [← Over.w u.scheme]; infer_instance
  qp := p

section
variable (X : QP R) (V : X.space.OpenSub) (h : QuasiCompact V.ι.scheme.left)

@[instance_reducible]
def onOpen (h : QuasiCompact V.ι.scheme.left) : QP R :=
  X.ofSmooth V.ι inferInstance h (X.qp.of_immersion V.ι)

@[instance_reducible]
def incl : X.onOpen V h ⟶ X := ⟨V.ι⟩

instance : IsOpenImmersion (X.incl V h).hom.scheme.left :=
  inferInstanceAs (IsOpenImmersion V.ι.scheme.left)

@[instance_reducible]
def intoOpen (u : Y ⟶ X)
    (hu : ∀ {S} [CommRing S] {a : R →+* S} (y : Y.space.pt a),
      V.contains (u.hom.app a y)) : Y ⟶ X.onOpen V h :=
  ⟨V.lift u.hom hu⟩

end

instance : X.space.scheme.left.IsSeparated := by
  constructor
  rw [← terminal.comp_from X.space.scheme.hom]
  infer_instance

instance [IsNoetherianRing R] : AlgebraicGeometry.IsNoetherian X.space.scheme.left where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian X.space.scheme.hom

lemma open_qc_iff (V : X.space.OpenSub) :
    QuasiCompact V.ι.scheme.left ↔ IsCompact (V.opens : Set X.space.scheme.left) := by
  rw [quasiCompact_iff_compactSpace, ← V.range_ι, ← Set.image_univ,
    ← V.ι.scheme.left.isOpenEmbedding.isInducing.isCompact_iff, isCompact_univ_iff]

/-- Cartesian means the underlying schemes form a pullback. This implies but
doesn't in general follow from categorical pullback in `QP`. -/
abbrev PB (p : W ⟶ X) (q : W ⟶ Y) (u : X ⟶ Z) (v : Y ⟶ Z) :=
  Sch.PtPullback p.hom q.hom u.hom v.hom

variable {p : W ⟶ X} {q : W ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

lemma PB.comm (h : PB p q u v) : p ≫ u = q ≫ v := hom_ext h.w

lemma PB.isPullback (h : PB p q u v) : IsPullback p q u v :=
  .of_map_of_faithful (toSch R) h.pb

lemma PB.bc (h : PB p q u v) (a : R →+* S) :
    PB (p.bc a) (q.bc a) (u.bc a) (v.bc a) :=
  Sch.PtPullback.bc h a

lemma PB.flip (h : PB p q u v) : PB q p v u := Sch.PtPullback.of h.pb.flip

lemma PB.prop (h : PB p q u v) (P : MorphismProperty Scheme)
    [P.IsStableUnderBaseChange] (k : P u.hom.scheme.left) : P q.hom.scheme.left :=
  P.of_isPullback h.scheme k

variable (u v)

abbrev FiberSmooth : Prop :=
  Smooth (Sch.fiberProd u.hom v.hom).scheme.hom

lemma fiberSmooth (hu : Smooth u.hom.scheme.left) : FiberSmooth u v := by
  have : Smooth (Sch.fiberSnd u.hom v.hom).scheme.left :=
    MorphismProperty.of_isPullback (Sch.fiberSquare _ _).scheme hu
  rw [FiberSmooth, ← Over.w (Sch.fiberSnd u.hom v.hom).scheme]
  infer_instance

lemma fiberSmooth' (hv : Smooth v.hom.scheme.left) : FiberSmooth u v := by
  have : Smooth (Sch.fiberFst u.hom v.hom).scheme.left :=
    MorphismProperty.of_isPullback (Sch.fiberSquare _ _).scheme.flip hv
  rw [FiberSmooth, ← Over.w (Sch.fiberFst u.hom v.hom).scheme]
  infer_instance

lemma FiberSmooth.bc {u : X ⟶ Z} {v : Y ⟶ Z} (h : FiberSmooth u v) (a : R →+* S) :
    FiberSmooth (u.bc a) (v.bc a) := GeoOps.prop_bc_obj @Smooth h a

@[instance_reducible]
def fiberProd (s : FiberSmooth u v) : QP R where
  space := Sch.fiberProd u.hom v.hom
  smooth := s
  qc := by
    have : QuasiCompact (Sch.fiberSnd u.hom v.hom).scheme.left :=
      MorphismProperty.of_isPullback (Sch.fiberSquare _ _).scheme u.qc
    rw [← Over.w (Sch.fiberSnd u.hom v.hom).scheme]
    infer_instance
  qp := X.qp.pb Y.qp (Sch.fiberSquare _ _)

variable {u v} (s : FiberSmooth u v)

@[instance_reducible]
def fiberFst : fiberProd u v s ⟶ X := ⟨Sch.fiberFst _ _⟩

@[instance_reducible]
def fiberSnd : fiberProd u v s ⟶ Y := ⟨Sch.fiberSnd _ _⟩

lemma fiberSquare : PB (fiberFst s) (fiberSnd s) u v := Sch.fiberSquare _ _

@[instance_reducible]
def fiberLift (p : W ⟶ X) (q : W ⟶ Y) (w : p ≫ u = q ≫ v) :
    W ⟶ fiberProd u v s :=
  ⟨Sch.fiberLift p.hom q.hom (congrArg Hom.hom w)⟩

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
