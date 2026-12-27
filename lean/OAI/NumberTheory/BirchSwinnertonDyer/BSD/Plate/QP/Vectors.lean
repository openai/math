module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LocallyProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Codim

/-!
# Line bundles: affine bundle, zero section and complement
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


namespace QP

open LineBundle

@[instance_reducible]
def ofAffineHom (X : QP R) {A : Sch R} (u : A ⟶ X.space)
    [IsAffineHom u.scheme.left] [Smooth u.scheme.left] : QP R :=
  X.ofSmooth u inferInstance inferInstance (X.qp.of_affineHom u)

variable (X) (L : LineBundle X.space)

@[instance_reducible]
def vectors : QP R := X.ofAffineHom L.vectorProj

@[instance_reducible]
def vectorProj : X.vectors L ⟶ X := ⟨L.vectorProj⟩

instance : IsAffineHom (X.vectorProj L).hom.scheme.left :=
  inferInstanceAs (IsAffineHom L.vectorProj.scheme.left)

@[instance_reducible]
def vectorLift (u : Y ⟶ X) (s : (L.pull u.hom).Section) : Y ⟶ X.vectors L :=
  ⟨L.vectorLift u.hom s⟩

@[instance_reducible]
def vectorSect (s : L.Section) : X ⟶ X.vectors L :=
  ⟨s.hom⟩

@[instance_reducible]
def vectorZero : X ⟶ X.vectors L := X.vectorSect L 0

@[instance_reducible]
def vectorPull (u : Y ⟶ X) : Y.vectors (L.pull u.hom) ⟶ X.vectors L :=
  ⟨L.vectorPull u.hom⟩

lemma vector_pb (u : Y ⟶ X) :
    PB (X.vectorPull L u) (Y.vectorProj (L.pull u.hom)) (X.vectorProj L) u :=
  L.vector_square u.hom

@[instance_reducible]
def vectorIso {M : LineBundle X.space} (i : L.Iso M) :
    X.vectors L ≅ X.vectors M := isoMk i.vectorsIso

@[instance_reducible]
def vectorOne : X.prod (ga R) ≅ X.vectors 1 :=
  isoMk
    { hom := ⟨fun _ z => ⟨z.1,z.2⟩, fun _ _ _ => rfl⟩
      inv := ⟨fun _ z => (z.point,z.val), fun _ _ _ => rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }


lemma vector_locallyProd : LocallyProd (X.vectorProj L) (ga R) where
  chart x := by
    obtain ⟨_,c,hc,he⟩ := L.exists_trivial_atlas
    obtain ⟨i,hi⟩ := hc.exists_contains x
    let Y := X.chart (c i)
    let j := X.chartι (c i)
    obtain ⟨g⟩ := he i
    let l : Y.prod (ga R) ≅ Y.vectors (L.pull j.hom) :=
      Y.vectorOne ≪≫ Y.vectorIso 1 g.symm
    exact ⟨Y,j,_,inferInstance,((c i).contains_iff_range x).mp hi,
      (X.vector_pb L j).reparam l⟩

instance : SmoothOfRelativeDimension 1 (X.vectorProj L).hom.scheme.left :=
  (X.vector_locallyProd L).dim (ga_dim R)

lemma vectorSect_codim (s : L.Section) : ClosedCodim (X.vectorSect L s) 1 :=
  section_codim _ (X.vectorProj L) rfl 1

lemma vectorZero_codim : ClosedCodim (X.vectorZero L) 1 :=
  X.vectorSect_codim L 0

instance (s : L.Section) : IsClosedImmersion (X.vectorSect L s).hom.scheme.left :=
  (X.vectorSect_codim L s).closed

instance : IsClosedImmersion (X.vectorZero L).hom.scheme.left :=
  (X.vectorZero_codim L).closed

lemma vectors_dim {n : ℕ} (h : X.Dim n) : (X.vectors L).Dim (n+1) := by
  rw [Dim, ← Over.w (X.vectorProj L).hom.scheme, Nat.add_comm]
  infer_instance

@[instance_reducible]
def vectorCut : Cut (X.vectors L).space := GeoOps.tautCut L


lemma range_vectorZero (v : (X.vectors L).space.pt a) :
    v ∈ Set.range ((X.vectorZero L).hom.app a) ↔ (X.vectorCut L).Zero v := by
  constructor
  · rintro ⟨_,rfl⟩; rfl
  · intro h; exact ⟨v.point,congrArg (VecRaw.mk _) h.symm⟩

lemma vector_cutBy : Cut.CutBy (X.vectorCut L).single (X.vectorZero L).hom where
  mono := (Sch.mono_scheme_iff _).mp inferInstance
  range v := (X.range_vectorZero L v).trans ⟨fun h _ => h,fun h => h ()⟩

lemma vectorCut_regular : (X.vectorCut L).Regular :=
  (codim_one_iff (X.vector_cutBy L)).mp (X.vectorZero_codim L)

@[instance_reducible]
def frames : QP R := X.ofAffineHom L.framesProj

@[instance_reducible]
def framesProj : X.frames L ⟶ X := ⟨L.framesProj⟩

instance : IsAffineHom (X.framesProj L).hom.scheme.left :=
  inferInstanceAs (IsAffineHom L.framesProj.scheme.left)

@[instance_reducible]
def framesIso : X.frames L ≅ (X.vectors L).basic (X.vectorCut L) :=
  isoMk (GeoOps.frameBasic L)

@[instance_reducible]
def framesIncl : X.frames L ⟶ X.vectors L :=
  (X.framesIso L).hom ≫ (X.vectors L).basicι _

lemma frames_realizes : Realizes (X.vectorCut L).basic (X.framesIncl L) :=
  (realizes_incl _ _).of_iso (X.framesIso L)

instance : IsOpenImmersion (X.framesIncl L).hom.scheme.left :=
  (X.frames_realizes L).isOpen


lemma frames_complement : Complement (X.vectorZero L) (X.framesIncl L) where
  closed := inferInstance
  opened := inferInstance
  field v := by rw [(X.frames_realizes L).range, X.range_vectorZero]; exact (X.vectorCut L).field v

instance : SmoothOfRelativeDimension 1 (X.framesProj L).hom.scheme.left := by
  rw [show X.framesProj L = X.framesIncl L ≫ X.vectorProj L from rfl,
    comp_hom, Sch.scheme_comp, Over.comp_left]
  change SmoothOfRelativeDimension (0+1) _
  infer_instance

lemma frames_dim {n : ℕ} (h : X.Dim n) : (X.frames L).Dim (n+1) :=
  (X.vectors_dim L h).of_etale (X.framesIncl L)


@[instance_reducible]
def framesPull (u : Y ⟶ X) : Y.frames (L.pull u.hom) ⟶ X.frames L :=
  (Y.framesIso _).hom ≫
     (⟨(X.vectorCut L).basic.restrict (X.vectorPull L u).hom⟩ : _ ⟶ (X.vectors L).basic (X.vectorCut L)) ≫
    (X.framesIso L).inv

lemma frames_incl_pb (u : Y ⟶ X) :
    PB (X.framesPull L u) (Y.framesIncl _) (X.framesIncl L) (X.vectorPull L u) :=
  (X.frames_realizes L).pb (Y.frames_realizes _) rfl

lemma frames_pb (u : Y ⟶ X) :
    PB (X.framesPull L u) (Y.framesProj _) (X.framesProj L) u :=
  Sch.PtPullback.of ((X.frames_incl_pb L u).pb.paste_vert (X.vector_pb L u).pb)

lemma vectorZero_pb (u : Y ⟶ X) :
    PB u (Y.vectorZero _) (X.vectorZero L) (X.vectorPull L u) :=
  (X.vector_cutBy L).pb (Y.vector_cutBy _) rfl

/-- Contraction of the vector bundle. -/
@[instance_reducible]
def vectorScale : (X.vectors L).cyl ⟶ X.vectors L :=
  X.vectorLift L (prodFst _ _ ≫ X.vectorProj L) {
    app {S} _ _ z := (z.2 : S) • z.1.val
    naturality := by
      rintro _ _ _ _ _ _ z _ i h rfl
      exact (L.map i h (x := z.1.point) rfl).map_smul z.2 z.1.val }


lemma vectorScale_zero :
    (X.vectors L).atZero ≫ X.vectorScale L = X.vectorProj L ≫ X.vectorZero L :=
  hom_ext (Sch.hom_ext fun {S} _ _ z => congrArg (VecRaw.mk _) (zero_smul S z.val))

lemma vectorScale_one :
    (X.vectors L).atOne ≫ X.vectorScale L = 𝟙 _ :=
  hom_ext (Sch.hom_ext fun {S} _ _ z => congrArg (VecRaw.mk _) (one_smul S z.val))

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
