module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary
public import OAI.NumberTheory.BirchSwinnertonDyer.EtCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrStore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeomConn.GeomConn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Compactifications with curve boundary

For a finite étale cover of smooth curve open in a larger space,
suppose we have an SNC compactification extending the map.
Then we automatically have the good-compactification condition
`Scalar.Compactifies` over the valuation ring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate

namespace BSD.Weight.Spread

variable {A : Type} [CommRing A]

variable {U X B C : QP A} {i : U ⟶ X} {j : B ⟶ C} {d : U ⟶ B} {p : X ⟶ C}

/-- As in `SNC.Hom.cartesian_iff_proper` (Plate Geometry Extension),
but target needn't have a boundary. -/
private theorem pb_compact [IsOpenImmersion i.hom.scheme.left]
    [IsSchemeTheoreticallyDominant i.hom.scheme.left]
    [IsOpenImmersion j.hom.scheme.left]
    [IsProper d.hom.scheme.left]
    (e : i ≫ p = d ≫ j) : QP.PB i d p j := by
  have g := QP.fiberSmooth' p j inferInstance
  let f := QP.fiberFst g
  let q := QP.fiberSnd g
  have sq : QP.PB f q p j := QP.fiberSquare g
  have : IsOpenImmersion f.hom.scheme.left := (QP.PB.flip sq).prop _ inferInstance
  let l := QP.fiberLift g i d e
  have sq' : QP.PB (𝟙 U) l i f :=
    ⟨rfl, fun h _ => h, fun z _ h =>
      ⟨z,rfl,f.hom.app_injective_of_mono _ h⟩⟩
  have : IsSchemeTheoreticallyDominant l.hom.scheme.left :=
    .of_isPullback sq'.scheme
  have : IsOpenImmersion l.hom.scheme.left := sq'.prop _ inferInstance
  have : IsProper (l.hom.scheme.left ≫ q.hom.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp]
    exact ‹IsProper d.hom.scheme.left›
  have := IsProper.of_comp l.hom.scheme.left q.hom.scheme.left
  have : IsClosedImmersion l.hom.scheme.left :=
    ⟨⟨l.hom.scheme.left.isOpenEmbedding.isEmbedding,
      l.hom.scheme.left.isClosedMap.isClosed_range⟩⟩
  have := Sch.isIso_of_sd l.hom
  refine ⟨congrArg QP.Hom.hom e, fun h _ => i.hom.app_injective_of_mono _ h,
    fun x y h => ?_⟩
  obtain ⟨z,rfl,rfl⟩ := sq.lift x y h
  obtain ⟨z,rfl⟩ := ((Sch.isIso_iff_app _).mp this _).surjective z
  exact ⟨z,rfl,rfl⟩

variable {D : Boundary X}

theorem dim_of_compact (hi : D.Complement i) {n : ℕ} (hd : U.Dim n) : X.Dim n := by
  have := hi.dense; have := hi.isOpen
  have e : X.dimAt = fun _ => n := by
    apply i.hom.scheme.left.denseRange.equalizer X.dimAt_lc.continuous continuous_const
    funext z
    change X.dimAt _ = n
    obtain ⟨_,_,_,x,rfl⟩ := Sch.exists_support_field z
    rw [i.dimAt_etale, U.dimAt_support, hd.rank]
  exact (X.dim_iff n).mpr fun x => by rw [← X.dimAt_support, e]

private abbrev S (D : Boundary X) := {s : Set D.I // s.Nonempty}

private theorem stratum_etale (hd : X.Dim 1) (s : S D) :
    Etale (D.stratum s.1).space.scheme.hom := by
  have : Nonempty s.1 := s.2.to_subtype
  have hc : 1 ≤ Nat.card (D.sub s.1).I := Nat.card_pos (α := s.1)
  rw [Etale.iff_smoothOfRelativeDimension_zero, ← Nat.sub_eq_zero_of_le hc]
  exact (D.sub s.1).dim hd

private def edge (D : Boundary X) {T : Type} [CommRing T] (a : A →+* T) : Set (X.space.pt a) :=
  ⋃ s : S D, Set.range ((D.stratumι s.1).hom.app a)

private theorem edge_field (hi : D.Complement i)
    {L : Type} [Field L] (a : A →+* L) :
    edge D a = (Set.range (i.hom.app a))ᶜ := by
  ext x
  simp only [edge, Set.mem_iUnion, Set.mem_compl_iff, hi.range,
    Boundary.contains, Boundary.Good, Cut.field, not_forall, not_not]
  constructor
  · rintro ⟨⟨s,⟨l,hl⟩⟩,y,rfl⟩
    exact ⟨l,y.2 ⟨l,hl⟩⟩
  · rintro ⟨l,hl⟩
    refine ⟨⟨{l},Set.singleton_nonempty _⟩,⟨x,?_⟩,rfl⟩
    rintro ⟨_,(rfl : _ = _)⟩
    exact hl

private theorem edge_map {T : Type} [CommRing T] (a : A →+* T)
    (h : ∀ s : S D, Function.Bijective
      ((D.stratum s.1).space.map (f := .id A) a rfl)) :
    Set.BijOn (X.space.map a rfl) (edge D (.id A)) (edge D a) := by
  simp only [edge, Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn, Set.subset_def,
    Set.mem_iUnion, Set.mem_image]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨s,x,rfl⟩
    exact ⟨s,_,(D.stratumι s.1).hom.naturality ..⟩
  · rintro _ ⟨s,x,rfl⟩ _ ⟨t,y,rfl⟩ e
    rw [← Sch.NatHom.naturality, ← Sch.NatHom.naturality] at e
    obtain ⟨z,hx,hy⟩ := (D.stratum_pb s.1 t.1).lift _ _ e
    let u : S D := ⟨s.1 ∪ t.1,s.2.mono Set.subset_union_left⟩
    obtain ⟨z,rfl⟩ := (h u).surjective z
    rw [Sch.NatHom.naturality] at hx hy
    rw [← (h s).injective hx, ← (h t).injective hy]
    rfl
  · rintro _ ⟨s,x,rfl⟩
    obtain ⟨x,rfl⟩ := (h s).surjective x
    exact ⟨_, ⟨s,x,rfl⟩, ((D.stratumι s.1).hom.naturality ..).symm⟩

attribute [local instance] Sch.locallyQuasiFinite_of_etale

theorem finite_pt_etale (X : QP A) [Etale X.space.scheme.hom]
    {L : Type} [Field L] [IsAlgClosed L] (a : A →+* L) :
    Finite (X.space.pt a) := by
  have : Etale (X.bc a).space.scheme.hom :=
    MorphismProperty.of_isPullback (X.space.isPullback_bc a) inferInstance
  have : Finite (X.bc a).space.scheme.left :=
    Set.finite_univ_iff.mp ((X.bc a).space.scheme.hom.finite_preimage Set.finite_univ)
  exact Finite.of_injective _ (Sch.support_injective (X := (X.bc a).space))

theorem punctures_of_compact {f : Fr} {U X : QP f.R} {D : Boundary X} {i : U ⟶ X}
    (hi : D.Complement i) (hd : X.Dim 1) (hp : X.Proj) :
    Scalar.Punctures f.gen f.red i.hom := by
  refine ⟨edge D (.id _), Set.finite_iUnion fun s => ?_, ?_, ?_⟩
  · have := stratum_etale hd s
    have := finite_pt_etale (D.stratum s.1) f.red
    have : Finite ((D.stratum s.1).space.pt (.id _)) :=
      Finite.of_injective _ (f.red_bijective _ (c := f.red) rfl).injective
    exact Set.finite_range _
  · rw [← edge_field hi]
    refine edge_map _ fun s => ?_
    have : IsProper (D.stratum s.1).space.scheme.hom := (D.sub s.1).proj hp
    exact f.gen_bijective _ _
  · rw [← edge_field hi]
    refine edge_map _ fun s => ?_
    have := stratum_etale hd s
    exact f.red_bijective _ _

private theorem finite_inter_range (p : X ⟶ C) (i : U ⟶ X)
    (h : LocallyQuasiFinite (i.hom ≫ p.hom).scheme.left) (y : C.space.scheme.left) :
    (p.hom.scheme.left ⁻¹' {y} ∩ Set.range i.hom.scheme.left).Finite := by
  have : QuasiCompact (i.hom ≫ p.hom).scheme.left :=
    inferInstanceAs (QuasiCompact (i ≫ p : U ⟶ C).hom.scheme.left)
  refine (((i.hom ≫ p.hom).scheme.left.finite_preimage_singleton y).image
    i.hom.scheme.left).subset ?_
  rw [Sch.scheme_comp, Over.comp_left]
  rintro _ ⟨h, x, rfl⟩
  exact ⟨x, h, rfl⟩

private theorem qf_compact (hi : D.Complement i) (hd : X.Dim 1) (p : X ⟶ C)
    (h : LocallyQuasiFinite (i.hom ≫ p.hom).scheme.left) :
    LocallyQuasiFinite p.hom.scheme.left := by
  refine .of_finite_preimage_singleton _ fun y => ?_
  have g (s : S D) : LocallyQuasiFinite ((D.stratumι s.1).hom ≫ p.hom).scheme.left := by
    have := stratum_etale hd s
    refine @LocallyQuasiFinite.of_comp _ _ _ _ C.space.scheme.hom ?_
    rw [Over.w]
    infer_instance
  have := Set.finite_iUnion fun s : S D => finite_inter_range p (D.stratumι s.1) (g s) y
  refine ((finite_inter_range p i h y).union this).subset ?_
  intro x hx
  obtain ⟨_,_,a,x,rfl⟩ := Sch.exists_support_field x
  by_cases hr : x ∈ Set.range (i.hom.app a)
  · obtain ⟨x,rfl⟩ := hr
    exact .inl ⟨hx,_, (Sch.support_app _ _).symm⟩
  · have hx' : x ∈ edge D a := (edge_field hi a).symm ▸ hr
    obtain ⟨s,x,rfl⟩ := Set.mem_iUnion.mp hx'
    exact .inr (Set.mem_iUnion.mpr ⟨s,hx,_,(Sch.support_app _ _).symm⟩)

/-- Existence of an SNC compactification extending the given map. -/
def Resolves (v : U ⟶ C) :=
  ∃ (X : QP A) (_ : X.Proj) (D : Boundary X) (i : U ⟶ X),
    D.Complement i ∧ ∃ p : X ⟶ C, i ≫ p = v

theorem Resolves.bc {v : U ⟶ C} (h : Resolves v)
    {T : Type} [CommRing T] (a : A →+* T) : Resolves (v.bc a) := by
  obtain ⟨X,hX,D,i,hi,p,rfl⟩ := h
  exact ⟨X.bc a, hX.bc a, D.bc a, i.bc a, hi.baseChange a, p.bc a, rfl⟩

theorem Resolves.compactifies {f : Fr} {U B C : QP f.R} {j : B ⟶ C} {d : U ⟶ B}
    (h : Resolves (d ≫ j))
    [IsOpenImmersion j.hom.scheme.left] (hd : d.hom.IsEtCover) (hB : B.Dim 1) :
    Scalar.Compactifies f.gen f.red j.hom d.hom := by
  obtain ⟨X,hX,D,i,hi,p,e⟩ := h
  have := hi.isOpen
  have := hi.dense
  have := hd.etale
  have := hd.finite
  have hx := dim_of_compact hi (hB.of_etale d)
  refine ⟨X.space,i.hom,p.hom,pb_compact e,punctures_of_compact hi hx hX,hx,
    (IsFinite.iff_isProper_and_locallyQuasiFinite _).mpr
      ⟨hX.proper p,qf_compact hi hx p ?_⟩⟩
  rw [← QP.comp_hom, e, QP.comp_hom, Sch.scheme_comp, Over.comp_left]
  infer_instance

/-!
## Isolating a connected generic piece

Over the valuation ring, any smooth QP scheme is a finite union of
clopen irreducible pieces. Thus if a map admits an SNC compactification,
we can restrict to a piece containing a prescribed complex point. Its
complex points are then connected, and the map still admits an SNC
compactification.
-/

namespace Piece

variable {f : Fr}

theorem gen_open (f : Fr) : IsOpenImmersion (spMap f.gen) :=
  have := f.away_p
  IsOpenImmersion.of_isLocalization (f.p : f.R)

theorem gen_proj_open (X : QP f.R) : IsOpenImmersion (X.space.bcProj f.gen) :=
  MorphismProperty.of_isPullback (X.space.isPullback_bc _).flip (gen_open f)

theorem gen_dense (X : QP f.R) : DenseRange (X.space.bcProj f.gen) := by
  have := gen_open f
  have : IsDominant (spMap f.gen) :=
    ⟨(spMap f.gen).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant (spMap f.gen)
  have := IsSchemeTheoreticallyDominant.of_isPullback (X.space.isPullback_bc f.gen).flip
  have : QuasiCompact (X.space.bcProj f.gen) :=
    MorphismProperty.of_isPullback (X.space.isPullback_bc _).flip inferInstance
  exact Scheme.Hom.denseRange _

theorem stalk (X : QP f.R) (x : X.space.scheme.left) :
    IsDomain (X.space.scheme.left.presheaf.stalk x) := by
  have h : Scalar.DVRApprox f.R := fun s hs => by
    obtain ⟨D,hD,h⟩ := f.DVR s hs
    exact ⟨D,hD,inferInstance,h⟩
  exact (h.stalk X.space x).1

private theorem component_eq_stalk {Y : Scheme.{0}} {s : Set Y}
    (hs : s ∈ irreducibleComponents Y) {x : Y} (hx : x ∈ s)
    (h : IsDomain (Y.presheaf.stalk x)) :
    s = closure (Set.range (Y.fromSpecStalk x)) := by
  have hg := hs.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hs)
  have sub : s ⊆ closure (Set.range (Y.fromSpecStalk x)) := by
    rw [← hg, Scheme.range_fromSpecStalk]
    exact closure_mono (Set.singleton_subset_iff.mpr (hg.specializes hx))
  refine Set.Subset.antisymm sub (hs.2 ?_ sub)
  rw [← Set.image_univ]
  exact ((IrreducibleSpace.isIrreducible_univ _).image _ (Y.fromSpecStalk x).continuous.continuousOn).closure

open TopologicalSpace

private theorem clopen_aux {Z Y : Scheme.{0}} (p : Z ⟶ Y) (hp : DenseRange p)
    [NoetherianSpace Z] (h : ∀ x, IsDomain (Y.presheaf.stalk x))
    {s : Set Y} (hs : s ∈ irreducibleComponents Y) :
    IsClopen s := by
  have := (NoetherianSpace.finite_irreducibleComponents (α := Z)).to_subtype
  choose g hg hgp using fun c : irreducibleComponents Z =>
    exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (c.2.1.image p p.continuous.continuousOn)
  have cl (c) : IsClosed (g c) := isClosed_of_mem_irreducibleComponents _ (hg c)
  have cov : ⋃ c, g c = Set.univ := by
    rw [← (isClosed_iUnion_of_finite cl).closure_eq]
    refine Dense.closure_eq (Dense.mono ?_ hp)
    rintro _ ⟨z,rfl⟩
    exact Set.mem_iUnion.mpr
      ⟨⟨_, irreducibleComponent_mem_irreducibleComponents z⟩, hgp _ ⟨z,mem_irreducibleComponent,rfl⟩⟩
  have e : sᶜ = ⋃ c : {c // g c ≠ s}, g c := by
    ext x
    rw [Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ c, g c by rw [cov]; trivial)
      exact ⟨⟨c, fun e => hx (e ▸ hc)⟩,hc⟩
    · rintro ⟨⟨c,hc⟩,hx⟩ hxs
      exact hc ((component_eq_stalk (hg c) hx (h x)).trans
        (component_eq_stalk hs hxs (h x)).symm)
  refine ⟨isClosed_of_mem_irreducibleComponents _ hs,isClosed_compl_iff.mp ?_⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun _ => cl _

theorem clopen (X : QP f.R) {s : Set X.space.scheme.left}
    (hs : s ∈ irreducibleComponents X.space.scheme.left) :
    IsClopen s := by
  have : AlgebraicGeometry.IsNoetherian (X.bc f.gen).space.scheme.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian
        (X.bc f.gen).space.scheme.hom }
  exact clopen_aux _ (gen_dense X) (stalk X) hs

theorem pick (X : QP f.R) {L : Type} [Field L] {a : f.R →+* L} (x : X.space.pt a) :
    ∃ (Y : QP f.R) (j : Y ⟶ X),
      IsOpenImmersion j.hom.scheme.left ∧ IsClosedImmersion j.hom.scheme.left ∧
      x ∈ Set.range (j.hom.app a) ∧ PreirreducibleSpace Y.space.scheme.left := by
  let c := irreducibleComponent (X.space.support x)
  have hc : c ∈ irreducibleComponents X.space.scheme.left :=
    irreducibleComponent_mem_irreducibleComponents _
  have h := clopen X hc
  let U : X.space.OpenSub := Sch.OpenSub.ofOpens ⟨c,h.isOpen⟩
  have eq : (U.opens : Set X.space.scheme.left) = c := by
    rw [show U = Sch.OpenSub.ofOpens _ from rfl, Sch.OpenSub.opens_ofOpens]; rfl
  have hi : IsClosedImmersion U.ι.scheme.left :=
    ⟨⟨U.ι.scheme.left.isOpenEmbedding.isEmbedding, by rw [U.range_ι, eq]; exact h.isClosed⟩⟩
  refine ⟨_,X.incl U inferInstance, inferInstance, hi, (U.range_ι_app x).mpr ?_, ?_⟩
  · rw [Sch.OpenSub.contains_local, ← SetLike.mem_coe, eq]
    exact mem_irreducibleComponent
  · constructor
    have := hc.1.2.preimage U.ι.scheme.left.isOpenEmbedding
    rw [← eq, ← U.range_ι, Set.preimage_range] at this
    exact this

open scoped Analytic

theorem connected (U : QP f.R) [PreirreducibleSpace U.space.scheme.left]
    (x : U.space.pt (cx.comp f.gen)) :
    ConnectedSpace (U.space.pt (cx.comp f.gen)) := by
  have := gen_proj_open U
  let Y := U.bc f.gen
  have : PreirreducibleSpace Y.space.scheme.left :=
    (U.space.bcProj f.gen).isOpenEmbedding.preirreducibleSpace
  have : Nonempty Y.space.scheme.left := ⟨Y.space.support (f := cx) x⟩
  obtain ⟨s,hs⟩ := Sch.exists_section_ac Y.space.scheme.hom
  have := GeomConn.of_section _ s hs
  exact Y.space.connected_pt cx

end Piece

open scoped Analytic

/-- Pass to a connected piece while retaining an SNC compactification. -/
theorem Resolves.piece {f : Fr} {U C : QP f.R} {v : U ⟶ C}
    (h : Resolves v) (x : U.space.pt (cx.comp f.gen)) :
    ∃ (V : QP f.R) (j : V ⟶ U),
      IsOpenImmersion j.hom.scheme.left ∧ IsClosedImmersion j.hom.scheme.left ∧
      x ∈ Set.range (j.hom.app (cx.comp f.gen)) ∧
      ConnectedSpace (V.space.pt (cx.comp f.gen)) ∧ Resolves (j ≫ v) := by
  obtain ⟨X,hX,D,i,hi,p,rfl⟩ := h
  obtain ⟨Y,k,ho,hc,hx,hy⟩ := Piece.pick X (i.hom.app _ x)
  have g := QP.fiberSmooth' i k inferInstance
  let V := QP.fiberProd i k g
  let j : V ⟶ U := QP.fiberFst g
  let l : V ⟶ Y := QP.fiberSnd g
  have sq : QP.PB j l i k := QP.fiberSquare g
  have := sq.prop @IsOpenImmersion hi.isOpen
  have : PreirreducibleSpace V.space.scheme.left :=
    l.hom.scheme.left.isOpenEmbedding.preirreducibleSpace
  obtain ⟨z,hz⟩ := hx
  obtain ⟨y,hy,-⟩ := sq.lift x z hz.symm
  refine ⟨V,j,sq.flip.prop _ ho,sq.flip.prop _ hc,⟨y,hy⟩,Piece.connected V y,
    Y,hX.of_proper k,D.pull k (D.smooth k),l,hi.of_pb sq,k ≫ p,?_⟩
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ p) (QP.hom_ext sq.w.symm)

end BSD.Weight.Spread

end OAI.NumberTheory.BirchSwinnertonDyer
