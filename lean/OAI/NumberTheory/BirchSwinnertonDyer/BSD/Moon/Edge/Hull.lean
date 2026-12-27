module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OpenImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Normalization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.AffineCurve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.ZMT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Normalizing curves over perfect fields

Uses relative normalization (of the inclusion of any smooth open).
On affines, this is the normalization in the function field, hence
finite; and a Dedekind domain in dimension one, hence smooth.
Compare also `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/OpenImpl.lean`, especially `good_affine`,
for related arguments in a generically étale setting.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.Moon.Edge

open CategoryTheory AlgebraicGeometry Land Common

variable {k : Type} [Field k] [PerfectField k]

lemma algebra (A B K : Type) [CommRing A] [CommRing B] [Field K]
    [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsFractionRing A K] [IsDomain A]
    [IsIntegrallyClosedIn B K] [IsDomain B]
    (g : Spec (.of A) ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (h : ringKrullDim A ≤ 1) (nf : ¬ IsField A) :
    SmoothOfRelativeDimension 1 (spMap (algebraMap A (integralClosure A B)) ≫ g) := by
  let C := integralClosure A B
  have := IsIntegralClosure.of_isIntegralClosure_of_isIntegrallyClosedIn A C B K
  let e := IsIntegralClosure.equiv A (integralClosure A K) K C
  let := (spPreimage g).toAlgebra
  have : Algebra.FiniteType k A := ft_map g
  have : Module.Finite A C := by
    have := Intersection.finite_normalization k A K
    exact Module.Finite.of_surjective e.toLinearMap e.surjective
  have : IsIntegrallyClosed C := by
    have : IsIntegrallyClosed (integralClosure A K) :=
      integralClosure.isIntegrallyClosedOfFiniteExtension K
    exact IsIntegrallyClosed.of_equiv e.toRingEquiv
  let := ((algebraMap A C).comp (spPreimage g)).toAlgebra
  have : IsScalarTower k A C := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType k C := .trans (S := A) inferInstance inferInstance
  have := Algebra.FiniteType.isNoetherianRing k C
  have : Ring.DimensionLEOne A := ⟨fun {_} =>
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
      (Ring.krullDimLE_iff.mpr (by simpa)) _⟩
  have : IsDedekindRing C := {}
  have n : ¬ IsField C :=
    fun hc => nf (isField_of_isIntegral_of_isField
      (show Function.Injective (algebraMap A C) from
        fun _ _ eq => IsFractionRing.injective A K (by
          rw [IsScalarTower.algebraMap_eq A C K]
          exact congrArg (algebraMap C K) eq)) hc)
  have z : SmoothOfRelativeDimension 1 (spMap (algebraMap k C)) :=
    (Sch.prop_model_iff _ (Sch.specModel _) _).mpr (P6.Esis.Y.smooth_spec k C n)
  change SmoothOfRelativeDimension 1 (spMap ((algebraMap A C).comp (spPreimage g))) at z
  rwa [spMap_comp,spMap_spPreimage] at z

section
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
variable (j : X ⟶ Y) [IsOpenImmersion j] (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g]
variable [Smooth (j ≫ g)] (hd : topologicalKrullDim Y ≤ 1)
    (hx : ¬ IsClosed ({genericPoint Y} : Set Y))

omit [PerfectField k] in
include g hx in
lemma nonfield (U : Y.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    ¬ IsField Γ(Y,U) := by
  intro hf
  have := LocallyOfFiniteType.jacobsonSpace g
  apply hx
  rw [← genericPoint_eq_of_isOpenImmersion hU.fromSpec]
  apply hU.fromSpec.closePoints_subset_preimage_closedPoints
  have : Subsingleton (Spec Γ(Y,U)) :=
    letI := hf.toField
    inferInstanceAs (Subsingleton (Spec (.of (Γ(Y,U)))))
  exact isClosed_singleton

-- We compute the chart of the relative normalization.
include hd hx in
lemma chart (U : Y.Opens) [ne : Nonempty U] (hU : IsAffineOpen U) :
    letI := (j.app U).hom.toAlgebra
    let C := integralClosure Γ(Y,U) Γ(X,j ⁻¹ᵁ U)
    SmoothOfRelativeDimension 1
      (spMap (algebraMap Γ(Y,U) C) ≫ hU.fromSpec ≫ g) := by
  have mem := (genericPoint_specializes ne.some.val).mem_open U.isOpen ne.some.prop
  have q := genericPoint_eq_of_isOpenImmersion j
  have : Nonempty (j ⁻¹ᵁ U) := ⟨⟨genericPoint X, show j _ ∈ U from q.symm ▸ mem⟩⟩
  let := (j.app U).hom.toAlgebra
  let : Algebra Γ(Y,U) X.functionField :=
    ((j.app U) ≫ X.germToFunctionField _).hom.toAlgebra
  have : IsScalarTower Γ(Y,U) Γ(X,j ⁻¹ᵁ U) X.functionField :=
    .of_algebraMap_eq' rfl
  have := CurveNormalization.normal_sections (fun p =>
    (SmoothIntegral.normal_stalk (j ≫ g) p).2) (j ⁻¹ᵁ U)
  have : IsFractionRing Γ(Y,U) X.functionField := by
    have := functionField_isFractionRing_of_isAffineOpen Y U hU
    have lift (y : Y) (e : j (genericPoint X) = y) (m : y ∈ U) :
        ∃ a : Y.presheaf.stalk y ≃+* X.functionField,
          ∀ z, a (Y.presheaf.germ _ _ m z) = algebraMap Γ(Y,U) X.functionField z := by
      subst y
      exact ⟨(asIso (j.stalkMap _)).commRingCatIsoToRingEquiv, fun z =>
        ConcreteCategory.congr_hom (j.germ_stalkMap _ _ m) z⟩
    obtain ⟨a,h⟩ := lift _ q mem
    exact IsFractionRing.of_algEquiv (K := Y.functionField)
      { a with commutes' := h }
  exact algebra _ _ X.functionField _ ((Dimension.spec _).ge.trans
    ((Dimension.le_lqf hU.fromSpec).trans hd)) (nonfield g hx U hU)

variable [QuasiCompact j]

include hd hx

-- Test smoothness on normalization charts.
lemma smooth :
    SmoothOfRelativeDimension 1 (j.fromNormalization ≫ g) := by
  refine (IsZariskiLocalAtSource.iff_of_openCover
    (P := @SmoothOfRelativeDimension 1) j.normalizationOpenCover).mpr ?_
  intro (U : Y.affineOpens)
  by_cases ne : Nonempty (U.1)
  · rw [← Category.assoc,j.ι_fromNormalization]
    erw [Category.assoc]
    exact chart j g hd hx _ U.2
  · refine IsZariskiLocalAtSource.of_iSup_eq_top (fun u : Empty => u.elim)
      (top_le_iff.mp ?_) (fun u => u.elim)
    intro x _
    have : j.normalizationOpenCover.f U x ∈ j.fromNormalization ⁻¹ᵁ U := by
      rw [j.fromNormalization_preimage]; exact ⟨_,rfl⟩
    exact (ne ⟨⟨_,this⟩⟩).elim

end

variable [Countable k] {V X : Land}

/-- Normalize via any smooth nonempty open. -/
public lemma normalize [Nonempty V.scm] [IsIntegral X.scm] {j : V ⟶ X} (hj : Op j)
    {g : X ⟶ spec k} (hg : Ft g) (sm : SM (j ≫ g))
    (hd : topologicalKrullDim X.scm ≤ 1) (hx : ∃ x : X.scm, ¬ IsClosed ({x} : Set X.scm)) :
    ∃ (Y : Land) (f : Y ⟶ X) (i : V ⟶ Y),
      IsIntegral Y.scm ∧ FinMap f ∧ SmoothOfRelativeDimension 1 (f ≫ g).scm ∧
      Op i ∧ i ≫ f = j := by
  have := isIntegral_of_isOpenImmersion j.scm
  obtain ⟨x,hx⟩ := hx
  rw [generic_of_nonclosed hd hx] at hx
  rw [SM, comp_scm] at sm
  have := smooth j.scm g.scm hd hx
  have := SmoothOfRelativeDimension.smooth 1 (j.scm.fromNormalization ≫ g.scm)
  have : IsFinite j.scm.fromNormalization :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
      ⟨inferInstance, locallyOfFiniteType_of_comp _ g.scm⟩
  refine ⟨X.over j.scm.fromNormalization, arrow j.scm.fromNormalization, arrow j.scm.toNormalization,
    ?_,?_,?_,?_,?_⟩
  · exact inferInstanceAs (IsIntegral j.scm.normalization)
  · rw [FinMap,arrow_scm]; exact this
  · rwa [comp_scm, arrow_scm]
  · rw [Op,arrow_scm]
    exact inferInstanceAs (IsOpenImmersion j.scm.toNormalization)
  · apply arrow_ext
    rw [comp_scm,arrow_scm,arrow_scm]
    exact j.scm.toNormalization_fromNormalization

variable [IsIntegral X.scm] {g : X ⟶ spec k}

lemma smooth_open (hg : Ft g) :
    ∃ (V : Land) (j : V ⟶ X), Op j ∧ Nonempty V.scm ∧ SM (j ≫ g) := by
  let U := g.scm.smoothLocus
  refine ⟨_,_,X.op_ι U, ⟨⟨_,g.scm.genericPoint_mem_smoothLocus_of_perfectField⟩⟩, ?_⟩
  rw [SM,comp_scm, ι_scm, ← Scheme.Hom.smoothLocus_eq_top_iff,
    ← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_le_iff.mp (fun x _ => x.prop)


public lemma normalize_thin (hg : Ft g)
    (hd : topologicalKrullDim X.scm ≤ 1) (hx : ∃ x : X.scm, ¬ IsClosed ({x} : Set X.scm)) :
    ∃ (Y : Land) (f : Y ⟶ X), IsIntegral Y.scm ∧ FinMap f ∧
      SmoothOfRelativeDimension 1 (f ≫ g).scm ∧ ThinIso f := by
  obtain ⟨V,j,hj,ne,sm⟩ := smooth_open hg
  obtain ⟨Y,f,i,hY,hf,h,hi,rfl⟩ := normalize hj hg sm hd hx
  refine ⟨Y,f,hY,hf,h,?_⟩
  intro x nx
  obtain ⟨v,rfl⟩ := in_open hj hd x nx
  refine ⟨i v,rfl,?_⟩
  intro y e
  obtain ⟨z,rfl⟩ := in_open hi ((Dimension.le_lqf f.scm).trans hd) y (by
    rwa [← closed_finite hf, ← apply_top,e])
  rw [hj.injective e]

end BSD.Moon.Edge
end

/-!
# Compactifying and normalizing curves

Compactification by Zariski's main theorem.
Criterion for the compactification being a genuine extension:
a map to a proper open in a projective line, dominant.
-/

noncomputable section

namespace BSD.Moon.Edge

open CategoryTheory AlgebraicGeometry Land


open BSD.Common

lemma envelope {X P : Land} [IsIntegral X.scm] {f : X ⟶ P}
    (hs : SepMap f) (ht : Ft f) (hq : LQF f) :
    ∃ (Y : Land) (i : X ⟶ Y) (h : Y ⟶ P), IsIntegral Y.scm ∧
      Op i ∧ FinMap h ∧ i ≫ h = f := by
  obtain ⟨W,j,u,hj,hu,rfl⟩ := open_finite hs ht hq
  obtain ⟨x,hx⟩ := X.top_surjective (genericPoint X.scm)
  obtain ⟨Y,g,y,hY,hg,-,e⟩ := (j x).envelope
  obtain ⟨D,a,b,sq⟩ := hj.ft.pb g
  obtain ⟨z,ez,-⟩ := sq.exists_pt x y e.symm
  have := hg.bc sq.flip
  have : Surjective a.scm := by
    constructor
    intro p
    refine (genericPoint_specializes p).mem_closed a.scm.isClosedEmbedding.isClosed_range
      ⟨z.top,?_⟩
    rwa [← apply_top,ez]
  have : IsIso a := (isIso_iff_scm a).mpr
    (isIso_of_isClosedImmersion_of_surjective _)
  exact ⟨Y, inv a ≫ b, g ≫ u, hY, (Op.of_iso _).comp (hj.bc sq),
    hg.finMap.comp hu, by rw [Category.assoc, ← Category.assoc b, ← sq.w,
      Category.assoc, IsIso.inv_hom_id_assoc]⟩


variable {X Y U P : Land}

@[expose] public def Big (X : Land) : Prop := ∃ x : X.scm, ¬ IsClosed ({x} : Set X.scm)

lemma big_window [Nonempty X.scm] {j : X ⟶ Y} {p : Y ⟶ P}
    (hp : FinMap p) (hj : Et (j ≫ p))
    [IrreducibleSpace P.scm] (h : topologicalKrullDim P.scm = 1) : Big Y := by
  obtain ⟨z,n⟩ : Big P := by
    unfold Big
    by_contra! e
    have := zero_dim.mpr e
    rw [h] at this
    exact not_le.mpr zero_lt_one this
  obtain ⟨x,hx⟩ : z ∈ Set.range (j ≫ p).scm := by
    rw [generic_of_nonclosed h.le n]
    exact (genericPoint_specializes _).mem_open (j ≫ p).scm.isOpenMap.isOpen_range
      ⟨Classical.ofNonempty,rfl⟩
  refine ⟨j.scm x,?_⟩
  rwa [← closed_finite hp, ← Scheme.Hom.comp_apply, ← comp_scm, hx]

section
variable {k : Type} [Field k] [Countable k] [PerfectField k]

lemma compact_et {f : X ⟶ P} (hf : Et f) (hs : SepMap f)
    {p : P ⟶ spec k} (hp : IsP p) [ConnectedSpace X.scm] :
    ∃ (Z : Land) (g : Z ⟶ spec k) (i : X ⟶ Z), Good g ∧
      IsIntegral Z.scm ∧ topologicalKrullDim Z.scm ≤ 1 ∧ Op i ∧
      i ≫ g = f ≫ p := by
  have := ruler_integral hp
  have sm := hf.sm.comp hp.sm
  have := SmoothIntegral.integral (f ≫ p).scm
  obtain ⟨Y,j,u,hY,hj,hu,rfl⟩ := envelope hs hf.ft hf.lqf
  have hd := (Dimension.le_lqf u.scm).trans (ruler_dim hp).le
  rw [Category.assoc] at sm
  obtain ⟨Z,g,i,hZ,hg,c,hi,rfl⟩ := normalize hj (hu.ft.comp hp.ft) sm hd
    (big_window hu hf (ruler_dim hp))
  rw [← Category.assoc] at c
  exact ⟨Z,_,i, ⟨(hg.comp hu).proper.comp hp.proper,c,
    ⟨P,_,_,hg.comp hu,hp,rfl⟩⟩, hZ, (Dimension.le_lqf g.scm).trans hd,hi,rfl⟩

public theorem compact_impl {f : X ⟶ U} (het : Et f) (hfin : FinMap f)
    {i : U ⟶ affine Unit (spec k)} (hi : Op i)
    [ConnectedSpace X.scm] :
    ∃ (Y : Land) (g : Y ⟶ spec k) (j : X ⟶ Y), Good g ∧
      IsIntegral Y.scm ∧ topologicalKrullDim Y.scm ≤ 1 ∧ Op j ∧
      j ≫ g = f ≫ i ≫ axis Unit (spec k) := by
  obtain ⟨P,p,a,h⟩ := exists_ruler (spec k)
  rw [← h.window_axis false]
  have t := hi.comp (h.window_op false)
  exact compact_et (het.comp t.et) (hfin.sepMap.comp t.sepMap) h.isP

end

lemma nonclosed_comp {i : X ⟶ Y} (hi : Op i) {x : X.scm}
    (h : ¬ IsClosed ({x} : Set X.scm)) :
    ¬ IsClosed ({i.scm x} : Set Y.scm) := by
  intro e
  apply h
  simpa [show i.scm ⁻¹' {i.scm x} = {x} from
    Set.ext fun _ => i.scm.isOpenEmbedding.injective.eq_iff] using
    e.preimage i.scm.continuous

lemma thin_bc {Z : Land} {i : X ⟶ Y} {f : Z ⟶ Y}
    (hi : Op i) (hf : ThinIso f) {g : U ⟶ X} {j : U ⟶ Z} (sq : PB g j i f) :
    ThinIso g := by
  intro x nx
  obtain ⟨z,e,h⟩ := hf (i x) (by rw [apply_top]; exact nonclosed_comp hi nx)
  obtain ⟨u,rfl,rfl⟩ := sq.exists_pt x z e.symm
  exact ⟨u,rfl,fun v ev => sq.pt_ext ev (h _ ((sq.apply v).symm.trans (congrArg i ev)))⟩

lemma thin_big {f : X ⟶ Y} (hf : FinMap f) (ht : ThinIso f) (hy : Big Y) : Big X := by
  obtain ⟨y,h⟩ := hy
  obtain ⟨z,rfl⟩ := Y.top_surjective y
  obtain ⟨x,rfl,-⟩ := ht z h
  exact ⟨x.top, by rwa [← closed_finite hf, ← apply_top]⟩

variable {k : Type} [Field k] [Countable k]
variable {g : P ⟶ spec k}

lemma covers (hg : IsP g) {f : X ⟶ P} (hf : FinMap f) (hx : Big X) :
    Function.Surjective f := by
  have := ruler_integral hg
  obtain ⟨x,h⟩ := hx
  have e : f.scm x = genericPoint P.scm :=
    generic_of_nonclosed (ruler_dim hg).le (by rwa [closed_finite hf])
  intro z
  exact (hf.ft.mem_range z).mpr ((genericPoint_specializes z.top).mem_closed
    f.scm.isClosedMap.isClosed_range ⟨_,e⟩)

variable [PerfectField k]

public lemma normalize_proper (hg : IsP g) [IsIntegral X.scm]
    {f : X ⟶ P} (hf : FinMap f) (hx : Big X) :
    ∃ (Y : Land) (h : Y ⟶ X), IsIntegral Y.scm ∧ FinMap h ∧ ThinIso h ∧
      SmoothOfRelativeDimension 1 (h ≫ f ≫ g).scm ∧ Function.Surjective (h ≫ f) := by
  obtain ⟨Y,h,i,l,s,t⟩ := normalize_thin (hf.ft.comp hg.ft)
    ((Dimension.le_lqf f.scm).trans (ruler_dim hg).le) hx
  exact ⟨Y,h,i,l,t,s,covers hg (l.comp hf) (thin_big l t hx)⟩

public lemma normalize_open (hg : IsP g)
    {i : U ⟶ P} (hi : Op i) (hp : ¬ Function.Surjective i)
    [IsIntegral X.scm] {f : X ⟶ U} (hf : FinMap f) (hx : Big X) :
    ∃ (Y : Land) (h : Y ⟶ X), IsIntegral Y.scm ∧ FinMap h ∧ ThinIso h ∧
      ∃ (Z : Land) (j : Y ⟶ Z) (q : Z ⟶ P),
        IsIntegral Z.scm ∧ FinMap q ∧ SmoothOfRelativeDimension 1 (q ≫ g).scm ∧
        Op j ∧ ¬ Function.Surjective j ∧ j ≫ q = h ≫ f ≫ i := by
  obtain ⟨W,u,v,hW,hu,hv,e⟩ := envelope (hf.sepMap.comp hi.sepMap)
    (hf.ft.comp hi.ft) (hf.lqf.comp hi.lqf)
  obtain ⟨Z,z,hZ,hz,t,c,s⟩ := normalize_proper hg hv (by
    obtain ⟨_,n⟩ := hx
    exact ⟨_,nonclosed_comp hu n⟩)
  obtain ⟨Y,h,j,sq⟩ := hu.ft.pb z
  have hh := hz.bc sq.flip
  have hj := hu.bc sq
  have r := thin_bc hu t sq
  have : Nonempty Y.scm := ⟨(thin_big hh r hx).choose⟩
  have eq : j ≫ z ≫ v = h ≫ f ≫ i := by rw [← e, ← Category.assoc, ← sq.w]; rfl
  refine ⟨Y,h,isIntegral_of_isOpenImmersion j.scm,hh,r,Z,j,z ≫ v,hZ,
    hz.comp hv,c,hj,?_,eq⟩
  intro sj
  apply hp
  have : Function.Surjective (j ≫ z ≫ v) := s.comp sj
  rw [eq] at this
  intro x
  obtain ⟨y,e⟩ := this x
  exact ⟨f (h y),e⟩

end BSD.Moon.Edge
end
end OAI.NumberTheory.BirchSwinnertonDyer
