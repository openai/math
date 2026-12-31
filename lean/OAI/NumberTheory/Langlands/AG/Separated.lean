module

public import OAI.NumberTheory.Langlands.AG.QuasiCompact
public import OAI.NumberTheory.Langlands.AG.Diagonal

/-! # Separated and quasi-separated morphisms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable {A : CommAlgCat.{0} k} {f : X ⟶ Y} {g : Y ⟶ Z}


instance : BaseStable (k := k) Separated where
  base h sq := ⟨Diag.base ClosedImm h.diagonal sq⟩

lemma Separated.base {f : X ⟶ Z} (h : Separated f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : Separated b :=
  BaseStable.base (P := Separated) h sq

lemma Separated.pb_snd {f : X ⟶ Z} (h : Separated f) (g : Y ⟶ Z) :
    Separated (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma Separated.pb_fst {f : X ⟶ Z} (h : Separated f) (g : Y ⟶ Z) :
    Separated (pb.fst g f) :=
  h.base (pb.isPullback g f).flip

lemma Separated.of_mono (f : X ⟶ Y) [Mono f] : Separated f :=
  ⟨BaseStable.of_iso ClosedImm _⟩

lemma Separated.comp (h : Separated f) (k : Separated g) : Separated (f ≫ g) :=
  ⟨Diag.comp ClosedImm h.diagonal k.diagonal⟩

instance : CompStable (k := k) Separated where
  id _ := Separated.of_mono _
  comp := Separated.comp

lemma Separated.of_comp (h : Separated (f ≫ g)) : Separated f :=
  ⟨Diag.of_comp ClosedImm h.diagonal⟩

lemma Separated.compareBase {f : X ⟶ Z} {g : Y ⟶ Z} {s : Z ⟶ W}
    (h : Separated s) : ClosedImm (pb.compareBase f g s) :=
  Diag.compareBase ClosedImm h.diagonal

instance : BaseStable (k := k) QuasiSeparated where
  base h sq := ⟨Diag.base QuasiCompact h.diagonal sq⟩

lemma QuasiSeparated.base {f : X ⟶ Z} (h : QuasiSeparated f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : QuasiSeparated b :=
  BaseStable.base (P := QuasiSeparated) h sq

lemma QuasiSeparated.pb_snd {f : X ⟶ Z} (h : QuasiSeparated f) (g : Y ⟶ Z) :
    QuasiSeparated (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma QuasiSeparated.pb_fst {f : X ⟶ Z} (h : QuasiSeparated f) (g : Y ⟶ Z) :
    QuasiSeparated (pb.fst g f) :=
  h.base (pb.isPullback g f).flip

lemma QuasiSeparated.of_mono (f : X ⟶ Y) [Mono f] : QuasiSeparated f :=
  ⟨BaseStable.of_iso QuasiCompact _⟩

lemma QuasiSeparated.comp (h : QuasiSeparated f) (k : QuasiSeparated g) : QuasiSeparated (f ≫ g) :=
  ⟨Diag.comp QuasiCompact h.diagonal k.diagonal⟩

instance : CompStable (k := k) QuasiSeparated where
  id _ := QuasiSeparated.of_mono _
  comp := QuasiSeparated.comp

lemma QuasiSeparated.of_comp (h : QuasiSeparated (f ≫ g)) : QuasiSeparated f :=
  ⟨Diag.of_comp QuasiCompact h.diagonal⟩

lemma QuasiSeparated.compareBase {f : X ⟶ Z} {g : Y ⟶ Z} {s : Z ⟶ W}
    (h : QuasiSeparated s) : QuasiCompact (pb.compareBase f g s) :=
  Diag.compareBase QuasiCompact h.diagonal

instance : TargetLocal (k := k) QuasiSeparated where
  mk_local hz h := ⟨Diag.zariski QuasiCompact hz (fun _ y =>
    (h y).mono fun _ hi => hi.diagonal)⟩

instance : FpqcLocal (k := k) QuasiSeparated where
  mk_local hz h := ⟨Diag.fpqc QuasiCompact hz (fun _ y =>
    (h y).mono fun _ hi => hi.diagonal)⟩

lemma Separated.quasiSeparated (h : Separated f) : QuasiSeparated f :=
  ⟨h.diagonal.affine.quasiCompact⟩

lemma OpenImm.separated (h : OpenImm f) : Separated f :=
  have := h.mono
  Separated.of_mono _

lemma IsAffine.closedImm {r : Y ⟶ X} (hx : IsAffine X) (hy : IsAffine Y)
    (e : f ≫ r = 𝟙 X) : ClosedImm f := by
  obtain ⟨A, ⟨i⟩⟩ := hx
  obtain ⟨B, ⟨j⟩⟩ := hy
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (i.hom ≫ f ≫ j.inv)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (j.hom ≫ r ≫ i.inv)
  have : ψ ≫ φ = 𝟙 _ := Spec.map_injective (by
    simp [hφ, hψ, Category.assoc]
    rw [← Category.assoc f, e]
    simp)
  have hs : Function.Surjective φ := fun x => ⟨ψ x, congrArg (fun t => t x) this⟩
  rw [show f = i.inv ≫ Spec.map φ ≫ j.hom by simp [hφ]]
  exact (.of_isIso _ : ClosedImm _).comp (((closedImm_spec φ).mpr hs).comp (.of_isIso _))

lemma Affine.separated (h : Affine f) : Separated f := by
  have H {A} (y : Y A) : ClosedImm (diagonal (pb.snd f (ofPoint y))) := by
    have hx : IsAffine (pb f (ofPoint y)) := h.test _
    exact hx.closedImm (IsAffine.of_pullback (pb.isPullback _ _) hx hx (.spec _))
      (r := pb.fst ..) rfl
  constructor
  apply AffineWith.of_test
  intro A j
  rw [← ofPoint_app_id j]
  exact Diag.of_point ClosedImm _ rfl (H _)

lemma Separated.graph (h : Separated g) {a : X ⟶ Z} (e : a = f ≫ g) :
    ClosedImm (pb.lift (f := a) (g := g) (𝟙 X) f (by rw [Category.id_comp]; exact e)) :=
  Diag.graph ClosedImm h.diagonal e

lemma QuasiCompact.of_comp (h : QuasiCompact (f ≫ g)) (hg : QuasiSeparated g) :
    QuasiCompact f :=
  Diag.cancel QuasiCompact h hg.diagonal

lemma Affine.of_comp (h : Affine (f ≫ g)) (hg : Separated g) :
    Affine f :=
  Diag.cancel Affine h hg.diagonal.affine

lemma ClosedImm.of_comp (h : ClosedImm (f ≫ g)) (hg : Separated g) :
    ClosedImm f :=
  Diag.cancel ClosedImm h hg.diagonal

lemma FiniteMap.of_comp (h : FiniteMap (f ≫ g)) (hg : Separated g) :
    FiniteMap f :=
  Diag.cancel FiniteMap h hg.diagonal.finiteMap

lemma IntegralMap.of_comp (h : IntegralMap (f ≫ g)) (hg : Separated g) :
    IntegralMap f :=
  Diag.cancel IntegralMap h hg.diagonal.finiteMap.integralMap

lemma IsAffine.qcSepScheme (hx : IsAffine X) : QcSepScheme X where
  toIsScheme := hx.scheme
  compact := hx.isQuasiCompact.compact
  separated := (hx.affine .pt _).separated

instance : QcSepScheme (Spec A) := (IsAffine.spec _).qcSepScheme
instance : QcSepScheme (pt k) := IsAffine.pt.qcSepScheme

lemma QcSepScheme.sep (X : Space k) [QcSepScheme X] : Separated (toPt X) :=
  QcSepScheme.separated

lemma QcSepScheme.of_base [QcSepScheme Y] (hr : Representable f)
    (hq : QuasiCompact f) (hs : Separated f) : QcSepScheme X where
  toIsScheme := hr.scheme
  compact := (hq.isQuasiCompact (isQuasiCompact Y)).compact
  separated := hs.comp (sep Y)

lemma Affine.qcSepScheme [QcSepScheme Y] (h : Affine f) : QcSepScheme X :=
  .of_base h.representable h.quasiCompact h.separated

lemma separated [QcSepScheme X] (f : X ⟶ Y) : Separated f :=
  Separated.of_comp (g := toPt Y) (QcSepScheme.sep X)

lemma quasiCompact [QcSepScheme X] [QcSepScheme Y] (f : X ⟶ Y) : QuasiCompact f :=
  QuasiCompact.of_comp (QcSepScheme.quasiCompact X) (QcSepScheme.sep Y).quasiSeparated

lemma QcSepScheme.of_pullback {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [QcSepScheme X] [QcSepScheme Y] [QcSepScheme Z] (sq : IsPullback a b f g) :
    QcSepScheme W :=
  .of_base ((representable f).base sq) ((AG.quasiCompact f).base sq) ((AG.separated f).base sq)

instance [QcSepScheme X] [QcSepScheme Y] [QcSepScheme Z] (f : X ⟶ Z) (g : Y ⟶ Z) :
    QcSepScheme (pb f g) :=
  .of_pullback (pb.isPullback ..)

instance [QcSepScheme X] [QcSepScheme Y] : QcSepScheme (X ×ₛ Y) :=
  .of_pullback (prod.isPullback ..)

end OAI.NumberTheory.Langlands.AG
