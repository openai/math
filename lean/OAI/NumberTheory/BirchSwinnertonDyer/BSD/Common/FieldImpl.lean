module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Marker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate

/-!
# Affine neighbourhoods in commutative finite-type group schemes over fields

Let U be a dense affine open. For each closed point x define W(x), the open
of y such that x+y lands in U (after extending scalars to the residue field
of x). W(x) is dense affine since over the algebraic closure it's a finite
intersection of translates of U. And y ∈ W(x) iff x ∈ W(y) for closed points.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common

variable {k L : Type} [Field k] [Field L]

namespace Sch

variable {X : Sch k}

private structure GoodOpen (P : X.OpenSub) : Prop where
  dense : Dense (P.opens : Set X.scheme.left)
  aff : P.obj.Aff

namespace GoodOpen

lemma exists_goodOpen [AlgebraicGeometry.IsNoetherian X.scheme.left] :
    ∃ P : X.OpenSub, GoodOpen P := by
  have : WellFoundedGT X.scheme.left.Opens :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace X.scheme.left)
  obtain ⟨U,hU,hmax⟩ := wellFounded_gt.has_min
    {U : X.scheme.left.Opens | IsAffineOpen U} ⟨_,isAffineOpen_bot _⟩
  change IsAffineOpen U at hU
  refine ⟨OpenSub.ofOpens U, ?_, by simpa [OpenSub.aff_iff_isAffineOpen]⟩
  rw [OpenSub.opens_ofOpens]
  intro x
  by_contra hx
  obtain ⟨V,hV,hxV,h⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⟨_,isClosed_closure.isOpen_compl⟩ : X.scheme.left.Opens) from hx)
  exact hmax (U ⊔ V)
    (hU.sup_of_disjoint hV (disjoint_iff_inf_le.mpr fun _ hz =>
      (h hz.2 (subset_closure hz.1)).elim))
    (lt_of_le_not_ge le_sup_left fun le => hx (subset_closure (le (.inr hxV))))

variable {P : X.OpenSub}

lemma isAffineOpen (h : GoodOpen P) : IsAffineOpen P.opens :=
  (OpenSub.aff_iff_isAffineOpen _).mp h.aff

lemma pull {Y : Sch k} (e : Y ≅ X) (h : GoodOpen P) :
    GoodOpen (P.pull e.hom) := by
  have : IsIso e.hom.scheme.left := (isIso_scheme_iff _).mpr inferInstance
  constructor
  · rw [OpenSub.opens_pull]
    exact h.dense.preimage e.hom.scheme.left.isOpenMap
  · rw [OpenSub.aff_iff_isAffineOpen, OpenSub.opens_pull]
    exact h.isAffineOpen.preimage _

lemma bc (h : GoodOpen P) (i : k →+* L) : GoodOpen (P.bc i) := by
  constructor
  · rw [OpenSub.opens_bc]
    have : UniversallyOpen (X.bcProj i) :=
      MorphismProperty.of_isPullback (X.isPullback_bc i).flip inferInstance
    exact h.dense.preimage (X.bcProj i).isOpenMap
  · have := h.aff
    rw [OpenSub.obj_bc]
    infer_instance

lemma of_bc (i : k →+* L) (h : GoodOpen (P.bc i)) : GoodOpen P := by
  constructor
  · have := (X.fpqc_bcProj (ff_field i)).1.1
    refine (X.bcProj i).surjective.denseRange.dense_of_mapsTo
      (X.bcProj i).continuous h.dense ?_
    rw [OpenSub.opens_bc]
    exact fun _ h => h
  · have := h.aff
    rw [OpenSub.obj_bc] at this
    have := Aff.scheme (P.obj.bc i)
    have : IsAffineHom P.obj.scheme.hom :=
      descend_hom _ (ff_field i) inferInstance
    exact (aff_iff_model P.obj.model).mpr (isAffine_of_isAffineHom P.obj.scheme.hom)

variable {I : Type} [Finite I] {Q : I → X.OpenSub}

omit [Finite I] in
private lemma opens_iInf :
    (⨅ i, Q i).opens = ⨅ i, (Q i).opens :=
  (OpenSub.orderIso X).map_iInf _

lemma dense_iInf (h : ∀ i, GoodOpen (Q i)) :
    Dense ((⨅ i, Q i).opens : Set X.scheme.left) := by
  rw [opens_iInf, TopologicalSpace.Opens.coe_iInf]
  rw [← Set.biInter_univ]
  induction Set.univ, Set.finite_univ (α := I) using Set.Finite.induction_on with
  | empty => simp
  | @insert i _ _ _ ih =>
    rw [Set.biInter_insert]
    exact (h i).dense.inter_of_isOpen_left ih (Q i).opens.isOpen

lemma contains_iInf {S : Type} [CommRing S] {f : k →+* S} (x : X.pt f) :
    (⨅ i, Q i).contains x ↔ ∀ i, (Q i).contains x := by
  simp only [OpenSub.contains_iff, opens_iInf, TopologicalSpace.Opens.coe_iInf,
    Set.subset_iInter_iff]

lemma iInf [IsSeparated X.scheme.hom] [Nonempty I] (h : ∀ i, GoodOpen (Q i)) :
    GoodOpen (⨅ i, Q i) := by
  refine ⟨dense_iInf h,?_⟩
  rw [OpenSub.aff_iff_isAffineOpen, opens_iInf]
  have : IsSeparated (Limits.terminal.from X.scheme.left) := by
    rw [← Limits.terminal.comp_from X.scheme.hom]
    infer_instance
  exact IsAffineOpen.iInf (fun i => (h i).isAffineOpen)

end GoodOpen

public lemma exists_support_finite [LocallyOfFiniteType X.scheme.hom] (z : X.scheme.left)
    (hz : IsClosed {z}) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (x : X.pts L), X.support x = z := by
  obtain ⟨f,x,h⟩ := exists_probe (X.scheme.left.fromSpecResidueField z)
  have : f.Finite := by
    refine (IsFinite.SpecMap_iff (CommRingCat.ofHom f)).mp ?_
    change IsFinite (spMap f)
    rw [← probe_over x, h]
    rw [isClosed_singleton_iff_isClosedImmersion] at hz
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    exact MorphismProperty.comp_mem (@LocallyOfFiniteType)
      (X.scheme.left.fromSpecResidueField z) X.scheme.hom inferInstance inferInstance
  have hx : X.support x = z := by rw [support,h]; exact Scheme.fromSpecResidueField_apply z _
  exact ⟨_,inferInstance,f.toAlgebra,this,x,hx⟩

end Sch

namespace GS

open Sch Weil

variable [Algebra k L] [FiniteDimensional k L]
  {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

open Polynomial in
private lemma factors {F : Type} [Field F] (i : L →+* F) (j : Ω →+* F)
    (h : i.comp (algebraMap k L) = j.comp (algebraMap k Ω)) :
    ∃ a : L →ₐ[k] Ω, j.comp a.toRingHom = i := by
  let := (j.comp (algebraMap k Ω)).toAlgebra
  let f : L →ₐ[k] F := { i with commutes' := DFunLike.congr_fun h }
  let g : Ω →ₐ[k] F := { j with commutes' := fun _ => rfl }
  let f' := f.codRestrict g.range (by
    intro t
    have ht := minpoly.monic (IsIntegral.of_finite k t)
    refine (IsAlgClosed.splits _).mem_range_of_isRoot (i := j)
      ((ht.map (algebraMap k Ω)).ne_zero) ?_
    rw [Polynomial.map_map, IsRoot.def]
    change Polynomial.eval _ ((minpoly k t).map (algebraMap k F)) = _
    rw [eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
  let e := AlgEquiv.ofInjective g g.injective
  exact ⟨e.symm.toAlgHom.comp f', RingHom.ext fun t =>
    congrArg Subtype.val (e.apply_symm_apply (f' t))⟩

variable {G : GS k} (P : G.space.OpenSub) (x : G.pts L)

local notation "η" => algebraMap k L

omit [FiniteDimensional k L] in
private def patch : (G.space.bc η).OpenSub :=
  (P.bc η).pull ((G.bc η).translateIso x).hom

private def win : G.space.OpenSub :=
  (patch P x).resCore

private lemma win_contains {S : Type} [CommRing S] {f : k →+* S} (y : G.pt f) :
    (win P x).contains y ↔
      ∀ {F} [Field F] {g : k →+* F}
        (i : L →+* F) (hi : i.comp η = g) (j : S →+* F) (hj : j.comp f = g),
        P.contains (G.map j hj y + G.map i hi x) := by
  let a := BC.left L f
  let b := BC.right L f
  let h := BC.push L f
  let t : G.pt (a.comp η) := G.map b h.comm.symm y + G.map a rfl x
  have e {F} [Field F] {g : k →+* F}
      (i : L →+* F) (hi : i.comp η = g) (j : S →+* F) (hj : j.comp f = g)
      (d : BC L f →+* F) (hd : d.comp (a.comp η) = g) (di : d.comp a = i) (dj : d.comp b = j) :
      G.map d hd t = G.map j hj y + G.map i hi x := by
    rw [show t = _ + _ from rfl, map_add, G.map_map_eq dj, G.map_map_eq di]
  change P.contains t ↔ _
  constructor
  · intro ht F _ g i hi j hj
    let d := h.desc i j (hi.trans hj.symm)
    have di : d.comp a = i := h.desc_left
    have hd : d.comp (a.comp η) = g := by rw [← RingHom.comp_assoc, di, hi]
    rw [← e i hi j hj d hd di h.desc_right]
    exact P.contains_map ht _ _
  · intro hall
    apply (P.testedByFields t).mpr
    intro F _ d
    have hj : (d.comp b).comp f = d.comp (a.comp η) :=
      (RingHom.comp_assoc ..).trans (congrArg d.comp h.comm.symm)
    have eq := e (g := d.comp (a.comp η)) (d.comp a) rfl (d.comp b) hj d rfl rfl rfl
    exact (congrArg P.contains eq).mpr (hall (d.comp a) rfl (d.comp b) hj)

private lemma win_symm {M : Type} [Field M] [Algebra k M] [FiniteDimensional k M]
    (y : G.pts M) (h : (win P x).contains y) : (win P y).contains x := by
  rw [win_contains] at *
  intro F _ g i hi j hj
  rw [add_comm]
  exact h _ _ _ _

private lemma win_bc :
    (win P x).bc (algebraMap k Ω) =
      ⨅ i : L →ₐ[k] Ω, patch P (G.map _ i.comp_algebraMap x) := by
  apply le_antisymm
  · apply OpenSub.le_of_field
    intro F _ f y hy
    change G.pt (f.comp (algebraMap k Ω)) at y
    rw [GoodOpen.contains_iInf]
    intro i
    let g := f.comp (algebraMap k Ω)
    change P.contains (y + G.map f (g := g) rfl _)
    have hi : (f.comp i.toRingHom).comp η = g :=
      (RingHom.comp_assoc ..).trans (congrArg f.comp i.comp_algebraMap)
    rw [G.map_map]
    have := (win_contains P x (f := g) y).mp hy _ hi (.id F) rfl
    rwa [G.map_id] at this
  · apply OpenSub.le_of_field
    intro K _ f y hy
    change G.pt (f.comp (algebraMap k Ω)) at y
    rw [GoodOpen.contains_iInf] at hy
    refine (win_contains P x (f := f.comp (algebraMap k Ω)) y).mpr ?_
    intro F _ g i hi j hj
    obtain ⟨a,ha⟩ := factors i (j.comp f) (hi.trans hj.symm)
    have ha' : j.comp (f.comp ↑a) = i := ha
    have ht : P.contains (y + G.map f rfl (G.map _ a.comp_algebraMap x)) := hy a
    have := P.contains_map ht _ hj
    change P.contains (G.map _ _ _) at this
    rwa [map_add, G.map_map _ _ f, G.map_map_eq ha'] at this

private lemma win_good (h : GoodOpen P) : GoodOpen (win P x) := by
  let j := algebraMap k (AlgebraicClosure k)
  have := (G.bc j).separated_field
  have : IsSeparated (G.space.bc j).scheme.hom :=
    inferInstanceAs (IsSeparated (G.bc j).scheme.hom)
  have : Nonempty (L →ₐ[k] AlgebraicClosure k) := ⟨IsAlgClosed.lift⟩
  apply GoodOpen.of_bc (algebraMap k (AlgebraicClosure k))
  rw [win_bc]
  exact GoodOpen.iInf (fun _ => GoodOpen.pull _ (h.bc _))

variable (G) [G.FiniteType]

private lemma lft : LocallyOfFiniteType G.space.scheme.hom :=
  inferInstanceAs (LocallyOfFiniteType G.scheme.hom)

private lemma qc : QuasiCompact G.space.scheme.hom :=
  inferInstanceAs (QuasiCompact G.scheme.hom)

attribute [local instance] lft qc

public lemma affineNbhd : G.space.AffineNbhd := by
  have := LocallyOfFiniteType.isLocallyNoetherian G.space.scheme.hom
  have := (quasiCompact_iff_compactSpace _).mp (qc G)
  have : AlgebraicGeometry.IsNoetherian G.space.scheme.left := .mk
  have := LocallyOfFiniteType.jacobsonSpace G.space.scheme.hom
  have : Nonempty G.space.scheme.left := ⟨G.space.support (0 : G.pt (.id k))⟩
  obtain ⟨P,hP⟩ := GoodOpen.exists_goodOpen (X := G.space)
  intro s hs
  have h (z : s) : ∃ Q : G.space.OpenSub, GoodOpen Q ∧
      ∀ {M} [Field M] [Algebra k M] [FiniteDimensional k M] (y : G.pts M),
        Q.contains y → z.val ∈ (win P y).opens := by
    obtain ⟨p,hz,hp⟩ := nonempty_inter_closedPoints
      (Set.singleton_nonempty z.val).closure isClosed_closure.isLocallyClosed
    obtain ⟨K,_,_,_,x,rfl⟩ := exists_support_finite p hp
    exact ⟨_,win_good P x hP, fun y hy => (specializes_iff_mem_closure.mpr hz).mem_open
      (win P y).opens.isOpen ((OpenSub.contains_local ..).mp (win_symm P x y hy))⟩
  choose Q hQ hc using h
  have := hs.to_subtype
  obtain ⟨p,hQ,hp⟩ := nonempty_inter_closedPoints
    (GoodOpen.dense_iInf hQ).nonempty (⨅ i, Q i).opens.isOpen.isLocallyClosed
  obtain ⟨K,_,_,_,y,rfl⟩ := exists_support_finite p hp
  have hy := (GoodOpen.contains_iInf _).mp ((OpenSub.contains_local ..).mpr hQ)
  exact ⟨_,(win_good P y hP).aff, fun _ hz => hc ⟨_,hz⟩ y (hy _)⟩

variable (k) (X : GS L) [X.FiniteType]

public theorem hasRes_field_impl : HasRes k X :=
  X.affineNbhd.hasRes

public theorem res_field_finiteType_impl [HasRes k X] : (X.res k).FiniteType := by
  have := (X.affineNbhd.res_props (R := k)).1
  exact ⟨(X.res k).model,
    inferInstanceAs (LocallyOfFiniteType (X.space.res k).scheme.hom),
    Sch.res_quasiCompact (qc X)⟩

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
