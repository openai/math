module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.NumberTheory.Langlands.AG.Finite
public import OAI.NumberTheory.Langlands.AG.Smooth
public import Mathlib.Basic.Complex.Basic

/-! Smooth separated finite type over ℂ -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.Betti
open CategoryTheory EtaleTheory NumberTheory.Langlands.AG Space

structure SS (X : Over (spec ℂ)) : Prop where
  smooth : Smooth X.hom
  sep : Separated X.hom
  finiteType : FiniteType X.hom

namespace SS
variable {X Y Z : Over (spec ℂ)}


lemma qcSepScheme (h : SS X) : QcSepScheme X.left :=
  .of_base h.finiteType.representable h.finiteType.quasiCompact h.sep

lemma scheme (h : SS X) : IsScheme X.left :=
  h.finiteType.representable.scheme

lemma of_proper (hs : Smooth X.hom) (hp : Proper X.hom) : SS X :=
  ⟨hs,hp.separated,hp.finiteType⟩

lemma of_qc (hs : Smooth X.hom) (sep : Separated X.hom)
    (qc : IsQuasiCompact X.left) : SS X :=
  ⟨hs,sep,hs.locallyFinitePresentation.locallyFiniteType,
    (quasiCompact_affine _ (.spec _)).mpr qc⟩

lemma comp (h : SS Y) (f : X ⟶ Y) (hs : Smooth f.left) (sep : Separated f.left)
    (ft : FiniteType f.left) : SS X where
  smooth := Over.w f ▸ hs.comp h.smooth
  sep := Over.w f ▸ sep.comp h.sep
  finiteType := Over.w f ▸ ft.comp h.finiteType

lemma prod (hx : SS X) (hy : SS Y) {a : Z ⟶ X} {b : Z ⟶ Y}
    (sq : IsPullback a.left b.left X.hom Y.hom) : SS Z :=
  hy.comp b (hx.smooth.base sq) (hx.sep.base sq) (hx.finiteType.base sq)

lemma of_open_qc (h : SS Y) (f : X ⟶ Y) (ho : OpenImm f.left)
    (qc : IsQuasiCompact X.left) : SS X :=
  of_qc (Over.w f ▸ ho.etale.smooth.comp h.smooth)
    (Over.w f ▸ ho.separated.comp h.sep) qc

end SS
end OAI.AlgebraicGeometry.Langlands.Betti
