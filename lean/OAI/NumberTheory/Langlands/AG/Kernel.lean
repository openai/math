module

public import OAI.NumberTheory.Langlands.AG.QC.Image
public import OAI.NumberTheory.Langlands.AG.FlatDefs

import OAI.NumberTheory.Langlands.AG.QC.FlatKernel
import OAI.NumberTheory.Langlands.AG.QC.PullComm
import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.AG.PushMapAt
import OAI.NumberTheory.Langlands.AG.QIdealDescent
import OAI.NumberTheory.Langlands.FiniteDesc
public import OAI.NumberTheory.Langlands.Fpqc

/-!
# Ideal sheaf as kernel on Spaces admitting a flat scheme atlas
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {X U : Space k} {A : CommAlgCat.{0} k}
variable {L M N K : QC X} {i : K ⟶ M} {f : M ⟶ N} {p : U ⟶ X}

lemma kernel_lift [IsScheme U] (hp : Flat p) (surj : FpqcSurj p) (h : IsFlatKernel i f)
    (g : L ⟶ M) (hg : g ≫ f = 0) : ∃ a : L ⟶ K, a ≫ i = g := by
  obtain ⟨b, hb⟩ := (h.pull hp).chart.exists_lift ((pull p).map g) (by
    rw [← Functor.map_comp, hg]; rfl)
  suffices ∃ a : L ⟶ K, (pull p).map a = b by
    obtain ⟨a, rfl⟩ := this
    exact ⟨a, surj.joint.qc_ext fun _ => hb⟩
  refine Exists.imp (fun _ ha => ha ()) (surj.joint.exists_qc_hom (fun _ => b) ?_)
  intro _ _ A x y e m
  have hs := hp.pb_snd p
  have := hs.representable.scheme
  have := ((h.pull hp).pull hs).chart.mono
  let u : pull p ⋙ pull (pb.fst p p) ⟶ pull p ⋙ pull (pb.snd p p) := (pullCongr (pb.condition p p)).hom
  have eq (T : QC X) (a : T ⟶ M) :
      u.app T ≫ (pull (pb.snd p p)).map ((pull p).map a) =
      (pull (pb.fst p p)).map ((pull p).map a) ≫ u.app M :=
    (u.naturality a).symm
  have H : (pull (pb.fst p p)).map b ≫ u.app K =
      u.app L ≫ (pull (pb.snd p p)).map b := by
    erw [← cancel_mono ((pull (pb.snd p p)).map ((pull p).map i))]
    erw [Category.assoc, eq K i, ← Category.assoc, ← Functor.map_comp, hb]
    erw [Category.assoc (u.app L), ← Functor.map_comp, hb]
    exact (eq L g).symm
  let z : (pb p p).obj A := ⟨(x, y), e⟩
  have E := pullCongr_hom_app (pb.condition p p) L z m
  exact (pullCongr_hom_app (pb.condition p p) K z (b.app x m)).symm.trans
    ((congrArg (fun a => a.app z m) H).trans (congrArg (b.app y) E))

lemma ideal_ext_chart [IsScheme X] {I J : QIdeal X}
    (h : ∀ ⦃A⦄ (x : X A), IsChart x → I.val x = J.val x) : I = J := by
  refine Chart.joint.fpqc.ideal_ext fun c => QIdeal.ext fun a => ?_
  change I.val (X.map a c.x) = J.val (X.map a c.x)
  erw [I.naturality, J.naturality, h c.x c.isChart]

@[expose] public section

/-- A quasi-coherent ideal sheaf realizing the ideal I. -/
structure QIdeal.IsSheaf (I : QIdeal X) (i : K ⟶ unit X) : Prop where
  image : imageIdeal i = I
  mono : Mono i
  injective : ∀ ⦃A⦄ (x : X A), Flat (ofPoint x) → Function.Injective (i.app x)
  isFinite : I.FG → K.IsFinite
  lift : ∀ {L : QC X} (g : L ⟶ unit X), imageIdeal g ≤ I → ∃ a, a ≫ i = g

end

public lemma QIdeal.exists_sheaf [IsScheme U] (I : QIdeal X)
    (p : U ⟶ X) (hp : Flat p) (surj : FpqcSurj p) :
    ∃ (K : QC X) (i : K ⟶ unit X), I.IsSheaf i := by
  have := I.closedImm_zeros.affine.hasPush
  let g : unit X ⟶ _ := (pullPushAdj I.zeros.ι).unit.app (unit X)
  obtain ⟨K, i, h⟩ := exists_flat_kernel p hp surj g
  have him : imageIdeal i = I := by
    refine surj.joint.ideal_ext fun _ => ideal_ext_chart fun A x hx => ?_
    ext a
    exact ((I.defines_zeros.mem_iff_unit (p.app x) a).trans
      (h.exact _ (hp.ofPoint hx.flat) a)).symm
  refine ⟨K, i, him, ?_, h.injective, ?_, ?_⟩
  · have := (h.pull hp).chart.mono
    constructor
    intro L a b e
    refine surj.joint.qc_ext fun _ => (cancel_mono ((QC.pull p).map i)).mp ?_
    rw [← Functor.map_comp, ← Functor.map_comp, e]
  · intro fg
    refine surj.joint.isFinite fun _ => isFinite_of_chart fun A x hx => ?_
    let f : K.obj (p.app x) →ₗ[A] A := i.appL _
    have hr : f.range.FG := (him.symm ▸ fg : (imageIdeal i).FG) (p.app x)
    have := Module.Finite.iff_fg.mpr hr
    exact Module.Finite.equiv (LinearEquiv.ofInjective f (h.injective _ (hp.ofPoint hx.flat))).symm
  · intro L a ha
    apply kernel_lift hp surj h a
    ext A x m
    exact (I.defines_zeros.mem_iff_unit ..).mp (ha x ⟨m, rfl⟩)

public lemma QIdeal.exists_sheaf_scheme [IsScheme X] (I : QIdeal X) :
    ∃ (K : QC X) (i : K ⟶ unit X), I.IsSheaf i :=
  I.exists_sheaf (𝟙 X) (CompStable.id _) (by intro A x; exact .of_forall fun _ => ⟨_, rfl⟩)

end OAI.NumberTheory.Langlands.AG
