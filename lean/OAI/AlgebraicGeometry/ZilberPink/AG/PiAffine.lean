module

public import OAI.AlgebraicGeometry.ZilberPink.AG.AffineGamma
public import OAI.AlgebraicGeometry.ZilberPink.AG.Iso
public import OAI.AlgebraicGeometry.ZilberPink.AG.Pi
public import OAI.AlgebraicGeometry.ZilberPink.AG.Spaces
public import OAI.AlgebraicGeometry.ZilberPink.AG.QCart

/-!
# The model of ℂ^ι is affine space
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {ι : Type} [Finite ι]

def piAffine (ι : Type) [Finite ι] :
    model (ι → ℂ) ⟶ SFT.affSpace ι (Sp ℂ) :=
  (model _).toAffSpace (fun i => (morph_apply i).section)

def qpiAffine (ι : Type) [Finite ι] :
    qmodel (ι → ℂ) ⟶ SFT.affSpace ι (Sp qbar) :=
  (qmodel _).toAffSpace (fun i => (qmorph_apply i).section)

@[simp] lemma piAffine_affCoord (i : ι) :
    (piAffine ι).affCoord i = (morph_apply i).section := by
  rw [piAffine,SFT.affCoord_toAffSpace]

@[simp] lemma qpiAffine_affCoord (i : ι) :
    (qpiAffine ι).affCoord i = (qmorph_apply i).section := by
  rw [qpiAffine,SFT.affCoord_toAffSpace]

@[simp] lemma valΓ_piAffine (x : ι → ℂ) (i : ι) :
    valΓ x ((piAffine ι).affCoord i) = x i := by
  rw [piAffine_affCoord,Morph.valΓ_section]

@[simp] lemma qvalΓ_qpiAffine (x : ι → ℂ) (i : ι) :
    qvalΓ x ((qpiAffine ι).affCoord i) = x i := by
  rw [qpiAffine_affCoord,QMorph.qvalΓ_section]

lemma piAffine_comm :
    (qcart (ι → ℂ)).Comm (.affSpace _ _) (piAffine ι) (qpiAffine ι) := by
  rw [SFT.Cart.comm_affSpace_iff]
  intro i
  exact section_ext (fun x => by rw [valΓ_piAffine, ← qvalΓ_eq, qvalΓ_qpiAffine])

instance : IsIso (piAffine ι) := by
  let A := SFT.affSpace ι (Sp ℂ)
  have : _root_.AlgebraicGeometry.IsReduced A.X :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsReduced (𝔸(ι; Sp ℂ)))
  let f : (ι → ℂ) → Space A := onPts (piAffine ι)
  let g (x : Space A) (i : ι) := valΓ x (AffineSpace.coord (Sp ℂ) i)
  have gi : Function.Injective g :=
    (SFT.affSpacePtHomeo ι _).injective.comp (points (Space A)).injective
  have hf : Morph f := morph_onPts _
  have gf : Function.LeftInverse g f := by
    intro x
    ext i
    dsimp only [g]
    rw [← hf.valΓ_app, show hf.arrow = piAffine ι from Morph.arrow_onPts _]
    exact valΓ_piAffine ..
  have iso : IsoMorph f :=
    .mk hf (.pi (fun _ => morph_valΓ _)) gf (fun _ => gi (gf _))
  exact (show hf.arrow = piAffine ι from Morph.arrow_onPts _) ▸ iso.isIso_arrow

open MorphismProperty in
instance : IsIso (qpiAffine ι) := by
  let fpqc : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have : fpqc.IsStableUnderBaseChange := by
    constructor
    intro A X Y Z fst snd f g hpb hq
    exact ⟨⟨of_isPullback hpb hq.1.1, of_isPullback hpb hq.1.2⟩, of_isPullback hpb hq.2⟩
  have qc : fpqc (SFT.Cart.affSpace ι (Sp.map (algebraMap qbar ℂ))).hom :=
    of_isPullback (P := fpqc) (SFT.Cart.affSpace ..).pb.flip
      ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩
  have : IsIso (qpiAffine ι).hom :=
    of_isPullback_of_descendsAlong (P := isomorphisms _) piAffine_comm.pb.flip qc
      (inferInstanceAs (IsIso (piAffine ι).hom))
  exact SFT.isIso_of_hom _

instance : IsAffine (model (ι → ℂ)).X := isAffine_of_isAffineHom (piAffine ι).hom

instance : IsAffine (qmodel (ι → ℂ)).X := isAffine_of_isAffineHom (qpiAffine ι).hom

instance : IsAffine (model ℂ).X := inferInstanceAs (IsAffine (𝔸(Unit; Sp ℂ)))

instance : IsAffine (qmodel ℂ).X := inferInstanceAs (IsAffine (𝔸(Unit; Sp qbar)))

end OAI.AlgebraicGeometry.ZilberPink.AG
