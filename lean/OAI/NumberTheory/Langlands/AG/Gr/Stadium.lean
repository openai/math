module

public import OAI.NumberTheory.Langlands.AG.Gr.Arena
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.Studio
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Trdeg
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.T0
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Separated

/-! # Stability for Stadium -/

open CategoryTheory TopologicalSpace
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k] {X Y : Space k}
  {A B : CommAlgCat.{0} k}

private lemma alg_smooth :
    Smooth (toPt (Spec A)) ↔ Algebra.Smooth k A := by
  let i : baseAlg k ⟶ A := CommAlgCat.ofHom (Algebra.ofId k A)
  have h : Smooth (Spec.map i) ↔ Algebra.Smooth k A :=
    locally_spec.trans RingHom.smooth_algebraMap
  rw [← h]
  constructor
  · intro h
    have e : Spec.map i = toPt (Spec A) ≫ (ptIso k).hom := by
      rw [← cancel_mono (ptIso k).inv]
      rfl
    exact e.symm ▸ h.comp ((OpenImm.of_isIso _).locally _)
  · exact fun h => h.comp ((OpenImm.of_isIso (ptIso k).inv).locally _)


private lemma retract_spec (f : Spec A ⟶ Spec B) (r : Spec B ⟶ Spec A)
    (e : f ≫ r = 𝟙 _) (h : Smooth (toPt (Spec B))) :
    Smooth (toPt (Spec A)) := by
  rw [alg_smooth] at h ⊢
  let i : A ⟶ B := r.app (𝟙 B)
  let π : B ⟶ A := f.app (𝟙 A)
  have eq : i ≫ π = 𝟙 A := by
    have w := (r.naturality π (𝟙 B)).symm
    change i ≫ π = r.app (𝟙 B ≫ π) at w
    rw [w,Category.id_comp]
    change (f ≫ r).app _ = _
    rw [e]
    rfl
  have sec (a : A) : π (i a) = a := congrArg (fun g : A ⟶ A => g a) eq
  have : Algebra.FiniteType k A := .of_surjective π.hom (fun a => ⟨_,sec a⟩)
  have : Algebra.FormallySmooth k A := by
    rw [Algebra.FormallySmooth.iff_comp_surjective]
    intro C _ _ I hI g
    obtain ⟨g',q⟩ := Algebra.FormallySmooth.comp_surjective k B I hI (g.comp π.hom)
    refine ⟨g'.comp i.hom,?_⟩
    rw [← AlgHom.comp_assoc,q]
    ext a
    exact congrArg g (sec a)
  constructor
  all_goals first | exact (Algebra.FinitePresentation.of_finiteType.mp inferInstance : Algebra.FinitePresentation k A) | assumption


private lemma pull_sm {f : X ⟶ Y} (o : OpenImm f) (s : Smooth (toPt Y)) :
    Smooth (toPt X) := (o.locally _).comp s

private lemma retract {f : X ⟶ Y} {r : Y ⟶ X} (e : f ≫ r = 𝟙 X)
    (a : IsAffine Y) (s : Smooth (toPt Y)) :
    IsAffine X ∧ Smooth (toPt X) := by
  have ax : IsAffine X := by
    have sep : Separated r := .of_comp (g := toPt X) (a.affine ⟨_, ⟨(ptIso k).symm⟩⟩ (toPt Y)).separated
    exact (Affine.of_comp (e.symm ▸ CompStable.id _ : Affine (f ≫ r)) sep).isAffine a
  refine ⟨ax,?_⟩
  obtain ⟨A,⟨i⟩⟩ := ax
  obtain ⟨B,⟨j⟩⟩ := a
  apply pull_sm (OpenImm.of_isIso i.inv)
  apply retract_spec (i.hom ≫ f ≫ j.inv) (j.hom ≫ r ≫ i.inv)
  · simp [← Category.assoc f r, e]
  · exact pull_sm (OpenImm.of_isIso j.hom) s


variable [AmpleAPI]

public lemma qp_of_sm {L : QC.Line X} (s : Smooth (toPt X)) (a : Ample L) : QP X := by
  have h := a.relAmple (f := toPt X) (CompStable.id _)
  have := a.qcSepScheme; exact ⟨⟨⟨s.locallyFinitePresentation.locallyFiniteType,h.quasiCompact⟩, _,h⟩⟩

omit [AmpleAPI] in
private lemma compact [QP Y] {f : X ⟶ Y} (o : OpenImm f) :
    CompactSpace X.Pt :=
  have := (((Studio.point k).finiteType (QP.finiteType Y)).of_open o).scene
  inferInstance


omit [AmpleAPI] in
public lemma stadium_irred [QP X] [PreirreducibleSpace X.Pt] (s : Smooth (toPt X)) :
    Stadium X := by
  refine ⟨inferInstance,s,?_⟩
  cases isEmpty_or_nonempty X.Pt
  · exact ⟨0,fun x => isEmptyElim x⟩
  have := pt_quasiSober X
  have : IrreducibleSpace X.Pt := { toNonempty := inferInstance }
  let x := genericPoint X.Pt
  have h := (QP.finiteType X).locallyFiniteType.locallyFiniteExpansion.dimCl_lt_top x
  refine ⟨(dimCl x).toNat, fun y my => ?_⟩
  have e : x ≤ y := genericPoint_specializes y
  rw [← le_antisymm e (my e), ENat.natCast_toNat h.ne]

variable (k) in
public theorem stadiumAPI : StadiumAPI k where
  retract := retract
  court_open c o :=
    have := c.preirreducible
    have := qp_of_sm c.smooth (c.affine.ample (QC.Line.one _))
    ⟨compact o,o.pt.preirreducibleSpace⟩
  slice {X Y f} s o := by
    obtain ⟨_,sm,d,hd⟩ := s
    obtain ⟨_,a⟩ := QP.exists_ample Y
    have := qp_of_sm (pull_sm o sm) (a.pull_open o (compact o))
    have ex (Z : Space k) [QP Z] :=
      (QP.finiteType Z).locallyFiniteType.locallyFiniteExpansion
    exact ⟨this,pull_sm o sm,d,(fibersPureDim_toPt_iff (ex _) d).mp
      (((fibersPureDim_toPt_iff (ex _) d).mpr hd).etale (ex _) (o.locally _))⟩
  league {X} _ L c i h := by
    choose s m a b using h
    let f x := (s x).away.ι
    have o x : OpenImm (f x) :=
      openImm_onSet ((s x).isOpen_nonvanishing L.isLine.isBundle)
    have cover x : x ∈ Set.range (ptMap (f x)) := by
      change _ ∈ Set.range (ptMap (onSet _ _).ι)
      rw [range_ptMap_onSet]; exact m x
    obtain ⟨t,ct⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (ptMap (f x)))
      (fun x => (o x).pt.isOpen_range) (fun x _ => Set.mem_iUnion.mpr ⟨_,cover x⟩)
    have := IsScheme.of_cover (fun x : t => o x) (fun x => by
      obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp (ct (Set.mem_univ x))
      exact ⟨⟨y,hy⟩,h⟩) fun x => (a x).scheme
    have amp : Ample L := ⟨this,c,fun x => ⟨1,s x,one_pos,m x,a x⟩⟩
    have sm : Smooth (toPt X) := Locally.of_local (representable _) fun x =>
      ⟨_,_,o x,cover x,b x⟩
    have := qp_of_sm sm amp
    exact stadium_irred sm

end OAI.NumberTheory.Langlands.AG.Gr
