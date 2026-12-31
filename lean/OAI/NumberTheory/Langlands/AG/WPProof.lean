module

public import OAI.NumberTheory.Langlands.AG.WP.Global
public import OAI.NumberTheory.Langlands.AG.WP.Geometry
public import OAI.NumberTheory.Langlands.AG.WP.Normal
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Reduced
import OAI.NumberTheory.Langlands.StalkSmooth
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic

/-! Lines in fibers and irreducibility -/

@[expose] public section

open OAI.NumberTheory.Langlands

noncomputable section
open _root_.CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP
open QC Space

variable {k : Type} [CommRing k] {X Y : Space k}
  {A B : CommAlgCat.{0} k}

private def Meet (f : Y ⟶ X) : Prop :=
  ∀ {S T : Set Y.Pt}, IsOpen S → IsOpen T →
    ∀ p ∈ S, ∀ q ∈ T, ptMap f p = ptMap f q → (S ∩ T).Nonempty

private lemma Meet.irred [PreirreducibleSpace X.Pt] {f : Y ⟶ X}
    (h : Meet f) (ho : IsOpenMap (ptMap f)) : PreirreducibleSpace Y.Pt := by
  refine ⟨?_⟩
  intro S T s t
  simp only [Set.univ_inter]
  intro hs ht
  obtain ⟨_,⟨p,hp,rfl⟩,q,hq,e⟩ :=
    nonempty_preirreducible_inter (ho _ s) (ho _ t) (hs.image _) (ht.image _)
  exact h s t p hp q hq e.symm

private lemma meet_of_line (f : Y ⟶ X)
    (h : ∀ (K : Type) [Field K] [Algebra k K] (y z : Y (CommAlgCat.of k K)),
      f.app y = f.app z → ∃ (B : CommAlgCat.{0} k) (_ : IsDomain B) (w : Y B)
        (a b : B ⟶ CommAlgCat.of k K), Y.map a w = y ∧ Y.map b w = z) :
    Meet f := by
  intro S T s t p hp q hq e
  obtain ⟨r,rfl,rfl⟩ := (pb.isPullback f f).exists_pt _ _ e
  induction r using Pt.inductionField with | point K x =>
    rw [ptMap_point] at hp hq
    obtain ⟨B,hB,w,a,b,ha,hb⟩ := h _ _ _ ((pb.isPullback f f).w_app x)
    rw [← ha,point_map] at hp
    rw [← hb,point_map] at hq
    obtain ⟨v,h₁,h₂⟩ := nonempty_preirreducible_inter
      (s.preimage (continuous_point w)) (t.preimage (continuous_point w)) ⟨_,hp⟩ ⟨_,hq⟩
    exact ⟨_,h₁,h₂⟩

variable {I : Type} {E : I → QC X} {x : X A}

private def mix (a b : Vec E x) (t : A) : Vec E x where
  u := t * a.u + (1-t) * b.u
  v i := t • a.v i + (1-t) • b.v i

private lemma mix_map (φ : A ⟶ B) {y : X B} (e : X.map φ x = y)
    (a b : Vec E x) (t : A) :
    (mix a b t).map φ e = mix (a.map φ e) (b.map φ e) (φ t) := by
  rw [Vec.map_eq_iff]
  simp [mix]

private lemma mix_slice {d : Pivot E} {a b : Vec E x}
    (ha : d.coord a = 1) (hb : d.coord b = 1) (t : A) :
    d.coord (mix a b t) = 1 := by
  have : d.coord (mix a b t) = t * d.coord a + (1-t) * d.coord b := by cases d <;> rfl
  rw [this,ha,hb,mul_one,mul_one,add_sub_cancel]

private lemma line_vec [IsDomain A] (a b : Vec E x) :
    ∃ (B : CommAlgCat.{0} k) (_ : IsDomain B) (z : cone E B) (f g : B ⟶ A),
      (cone E).map f z = ⟨x,a⟩ ∧ (cone E).map g z = ⟨x,b⟩ ∧
      ∀ d : Pivot E, d.coord a = 1 → d.coord b = 1 → d.coord z.2 = 1 := by
  let B := CommAlgCat.of k (Polynomial A)
  let i : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Polynomial A))
  let f (t : A) : B ⟶ A := CommAlgCat.ofHom ((Polynomial.aeval t).restrictScalars k)
  let z : cone E B := ⟨_, mix (a.map i rfl) (b.map i rfl) Polynomial.X⟩
  have ev (t) : (cone E).map (f t) z = ⟨x,mix a b t⟩ := by
    have eq : i ≫ f t = 𝟙 _ := by ext a; exact (Polynomial.aeval t).commutes a
    have h : X.map (f t) (X.map i x) = x := by rw [← map_comp,eq,Space.map_id]
    have side (a : Vec E x) : (a.map i rfl).map (f t) h = a := by
      rw [← Vec.map_comp]
      have hcone : (cone E).map (i ≫ f t) ⟨x,a⟩ = ⟨x,a⟩ := by erw [eq,Space.map_id]
      obtain ⟨_,hvec⟩ := (cone_map_eq_iff ..).mp hcone
      exact hvec
    rw [cone_map _ _ h, mix_map, side, side, show f t Polynomial.X = t from Polynomial.aeval_X t]
  refine ⟨_, inferInstanceAs (IsDomain (Polynomial A)), z, f 1, f 0, ?_,?_,?_⟩
  · rw [ev]; congr; ext <;> simp [mix]
  · rw [ev]; congr; ext <;> simp [mix]
  · intro d ha hb
    exact mix_slice (by rw [Pivot.coord_map,ha,map_one]) (by rw [Pivot.coord_map,hb,map_one]) _

private lemma cone_meet : Meet (coneProj E) := by
  apply meet_of_line
  rintro _ _ _ ⟨x,a⟩ ⟨y,b⟩ (e : x = y)
  subst y
  obtain ⟨_,h,_,_,_,ha,hb,_⟩ := line_vec a b
  exact ⟨_,h,_,_,_,ha,hb⟩

variable [Finite I]

lemma Pivot.slice_preirred [Grass.API] [PreirreducibleSpace X.Pt]
    (d : Pivot E) (h : ∀ i, (E i).IsBundle) :
    PreirreducibleSpace d.slice.space.Pt := by
  refine Meet.irred (meet_of_line _ ?_) ((d.slice_smooth h).flat.isOpenMap (d.slice_smooth h).locallyFinitePresentation)
  rintro _ _ _ ⟨⟨x,a⟩,hx⟩ ⟨⟨y,b⟩,hy⟩ (e : x = y)
  subst y
  obtain ⟨_,h,z,f,g,ha,hb,hd⟩ := line_vec a b
  exact ⟨_,h,⟨z,hd d hx hy⟩,f,g,Subtype.ext ha,Subtype.ext hb⟩

variable (w : Weights I)

private lemma wp_meet : Meet (π w E) := by
  intro S T s t p hp q hq e
  obtain ⟨a,rfl⟩ := surj_quotient p
  obtain ⟨b,rfl⟩ := surj_quotient q
  rw [← ptMap_comp,← ptMap_comp,quotient_π,ptMap_comp,ptMap_comp] at e
  have h := openImm_punctured w (E := E)
  have hc := continuous_ptMap (quotient w E)
  obtain ⟨_,⟨x,hx,rfl⟩,y,hy,eq⟩ := cone_meet (h.isOpenMap _ (s.preimage hc))
    (h.isOpenMap _ (t.preimage hc)) _ ⟨a,hp,rfl⟩ _ ⟨b,hq,rfl⟩ e
  cases h.injective eq
  exact ⟨_,hx,hy⟩

lemma exists_u (p : X.Pt) :
    ∃ q ∈ (boundary w E).nonvanishing, ptMap (π w E) q = p := by
  cases p with | point A x p =>
    let z : Vec E x := ⟨1, fun _ => 0⟩
    have hz : z.Regular w := Vec.regular_of_u isUnit_one
    exact ⟨point (z.pt hz) p,
      (Pivot.u.chart_mem w z hz).mpr isUnit_one p,rfl⟩

lemma dense_u : Dense (boundary w E).nonvanishing := by
  intro p
  obtain ⟨q,hq,e⟩ := exists_u w (E := E) (ptMap (π w E) p)
  exact mem_closure_iff.mpr fun _ h hp => wp_meet w h
    ((boundary w E).isOpen_nonvanishing (line w E).isLine.isBundle) p hp q hq e.symm

lemma irred [Grass.API] [AmpleAPI] [IrreducibleSpace X.Pt] (h : ∀ i, (E i).IsBundle) :
    IrreducibleSpace (space w E).Pt := by
  have := Meet.irred (wp_meet w (E := E)) ((flat_π w h).isOpenMap (fp_π w h).locallyFinitePresentation)
  obtain ⟨q,_⟩ := exists_u w (E := E) (Classical.ofNonempty : X.Pt)
  exact ⟨⟨q⟩⟩

end OAI.NumberTheory.Langlands.AG.WP

end

/-! Conclusion of WP geometry -/

public section
noncomputable section
open _root_.CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP
open QC Space

variable {k : Type} [CommRing k] {X : Space k} {I : Type} [Finite I]
    (w : Weights I) {E : I → QC X}
    [Grass.API] [AmpleAPI]

section Dim
variable [Fintype I] {n : I → ℕ}

private lemma dim_spec {A : CommAlgCat.{0} k} {E : I → QC (Spec A)}
    (h : ∀ i, (E i).HasRank (n i)) :
    FibersPureDim (π w E) (∑ i, n i) := by
  have hb := fun i => (h i).isBundle
  have ht := (fp_π w hb).locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion
  refine FibersPureDim.of_etale_cover ht fun p => ?_
  obtain ⟨d,hp⟩ := chart_cover w p
  have he := (openImm_chart w d).etale
  refine ⟨_, _, he, FibersPureDim.of_comp_cover (he.locallyFiniteExpansion.comp ht)
    (fun q => ?_),hp⟩
  have fi := (finite_cover w hb d).integralMap
  refine ⟨_,_,0,fi.locallyFiniteExpansion,fi.fibersPureDim,?_,surj_cover w d q⟩
  have hg := Grass.fibersPureDim_π (rank_linearForms h) 1
  rw [Nat.add_sub_cancel_left,one_mul] at hg
  rw [zero_add]
  exact hg.etale (Grass.smooth_π (rank_linearForms h).isBundle 1).locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion
    ((OpenImm.of_isIso d.row).comp (Row.openImm _)).etale

lemma pure_π (h : ∀ i, (E i).HasRank (n i)) :
    FibersPureDim (π w E) (∑ i, n i) := by
  intro K hK U x p j sq
  have d := dim_spec (E := pulled j E) w (fun i => (h i).pull j)
  have d' : PureDim (space w (pulled j E)) (∑ i, n i) :=
    d hK (IsPullback.of_horiz_isIso (show CommSq (𝟙 _) (π w (pulled j E)) (π w _) (𝟙 _) from ⟨by simp⟩))
  exact d'.of_homeo (ptHomeo (IsPullback.isoIsPullback _ _ (isPullback w j E) sq))

end Dim

omit [Grass.API] [AmpleAPI] in
private lemma reduced_local (h : ∀ x : X.Pt, ∃ (Y : Space k) (f : Y ⟶ X),
    OpenImm f ∧ x ∈ Set.range (ptMap f) ∧ Reduced Y) : Reduced X := by
  intro A z
  refine red_saturated (ZLocal.fpqc ?_)
  intro p
  obtain ⟨Y,f,hf,hh,hr⟩ := h (point z p)
  refine (hf.near hh).mono ?_
  rintro _ _ ⟨y,e⟩
  rw [← e]
  exact (hf.red_iff ..).mp (hr y)

omit [Grass.API] [AmpleAPI] in
private lemma reduced_of_pt {A : CommAlgCat.{0} k} {x : X A}
    (hx : Uni x) (h : Reduced (Spec A)) : Reduced X := by
  unfold Uni at hx
  exact (OpenImm.of_isIso (inv (ofPoint x))).reduced h

lemma reduced_spec {A : CommAlgCat.{0} k} {E : I → QC (Spec A)}
    (h : ∀ i, (E i).IsBundle) (hr : Reduced (Spec A)) :
    Reduced (space w E) := by
  refine reduced_local fun p => ?_
  obtain ⟨d,hd⟩ := chart_cover w p
  obtain ⟨B,C,z,t,i,hz,ht,hi,-⟩ := (d.laws w h).split
  refine ⟨_, _, openImm_chart w d, hd, reduced_of_pt ht (reduced_spec_iff.mpr ?_)⟩
  unfold Uni at hz
  have : IsReduced B := reduced_spec_iff.mp ((OpenImm.of_isIso (ofPoint z)).reduced
    ((d.slice_smooth h).reduced hr))
  exact isReduced_of_injective i.hom hi.injective

lemma reduced [IsScheme X] (h : ∀ i, (E i).IsBundle) (hr : Reduced X) :
    Reduced (space w E) := by
  refine reduced_local fun p => ?_
  obtain ⟨A,z,hz,q,e⟩ := IsScheme.exists_chart (ptMap (π w E) p)
  have ho : OpenImm (ofPoint z) := hz
  refine ⟨_,_,ho.base (isPullback w _ E).flip,?_, reduced_spec w (bundle_pull _ h) (ho.reduced hr)⟩
  rw [(isPullback w _ E).range_ptMap]
  exact ⟨(point (X := Spec A) (𝟙 _) q), by erw [ptMap_point,ofPoint_id,e]⟩

lemma prove_geometry (h : ∀ i, (E i).IsBundle) : Geometry w E where
  cone_affine := cone_affine h
  cone_smooth := cone_smooth h
  openImm_punctured := openImm_punctured w
  surj_quotient := surj_quotient
  proper_π := proper_π w h
  finitePresentation_π := fp_π w h
  relAmple := relAmple w h
  flat_π := flat_π w h
  pure_π := pure_π w
  closedImm := closedImm w h
  scheme := (repr_π w h).scheme
  reduced := reduced w h
  irreducible _hx := irred w h
  finite_cover := finite_cover w h
  surj_cover := surj_cover w
  iso_u := inferInstance
  dense_u := dense_u w
  chart_affine := chart_affine w h
  slice_smooth d := d.slice_smooth h

theorem prove_API : API where
  geometry w _ h := prove_geometry w h

end OAI.NumberTheory.Langlands.AG.WP

end

/-! Normality via direct summands -/

public section
open _root_.CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open scoped nonZeroDivisors

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}

lemma Summand.normal [IsDomain B] [IsIntegrallyClosed B] {φ : A ⟶ B}
    (h : Summand φ) : IsIntegrallyClosed A := by
  have : IsDomain A := h.injective.isDomain φ.hom
  let K := FractionRing A
  let L := FractionRing B
  let g := (algebraMap B L).comp φ.hom.toRingHom
  have hi : Function.Injective g := (IsFractionRing.injective _ _).comp h.injective
  let f : K →+* L := IsFractionRing.lift hi
  have e a : f (algebraMap A K a) = algebraMap B L (φ a) :=
    IsFractionRing.lift_algebraMap hi a
  refine (isIntegrallyClosed_iff K).mpr fun {x} hx => ?_
  obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff L).mp ‹_›
    (hx.map_of_comp_eq φ.hom.toRingHom f (RingHom.ext fun a => (e a).symm))
  obtain ⟨⟨a,d⟩,eq⟩ := IsLocalization.surj A⁰ x
  change x * algebraMap A K d = algebraMap A K a at eq
  have eq' : φ d * b = φ a := by
    apply IsFractionRing.injective B L
    rw [map_mul,hb,← e,← e,mul_comm,← map_mul,eq]
  obtain ⟨r,hr,l⟩ := h
  have ea : (d:A) * r b = a := by rw [← l,eq',hr]
  refine ⟨r b, mul_right_cancel₀ (IsLocalization.map_units K d).ne_zero ?_⟩
  rw [eq,mul_comm,← map_mul,ea]

namespace WP
open Space

variable {X : Space k} {I : Type} [Finite I] [Grass.API] [AmpleAPI] (w : Weights I)

private lemma chart_normal [IsDomain A] [IsIntegrallyClosed A] {E : I → QC (Spec A)}
    (h : ∀ i, (E i).IsBundle) (d : Pivot E) :
    NormalP (d.chart w).space := by
  intro p
  obtain ⟨B,C,z,t,i,hz,ht,hi,-⟩ := (d.laws w h).split
  unfold Uni at hz ht
  have n := NormalP.of_iso (asIso (ofPoint z)) ((NormalP.spec A).smooth (d.slice_smooth h))
  obtain ⟨q,-⟩ := surj_cover w d p
  let e := ptHomeo (asIso (ofPoint z))
  have := d.slice_preirred h
  have : IrreducibleSpace d.slice.space.Pt := ⟨⟨q⟩⟩
  have := e.symm.surjective.irreducibleSpace e.symm.continuous
  have := n.domain inferInstance
  have := n.integrallyClosed
  exact ⟨C, ofPoint t, hi.injective.isDomain i.hom,hi.normal,(OpenImm.of_isIso _).etale,
    (ptHomeo (asIso (ofPoint t))).surjective p⟩

private lemma spec_normal [IsDomain A] [IsIntegrallyClosed A] {E : I → QC (Spec A)}
    (h : ∀ i, (E i).IsBundle) : NormalP (space w E) := by
  refine NormalP.local_of fun p => ?_
  obtain ⟨d,hd⟩ := chart_cover w p
  exact ⟨_, _, (openImm_chart w d).etale, hd, chart_normal w h d⟩

theorem prove_NormalAPI : NormalAPI where
  normal w E h hx := by
    refine NormalP.local_of fun p => ?_
    obtain ⟨A,f,_,_,hf,hp⟩ := hx (ptMap (π w E) p)
    exact ⟨_,_,hf.base (isPullback w f E).flip,(isPullback w f E).range_ptMap.ge hp,
      spec_normal w (bundle_pull _ h)⟩

end WP
end OAI.NumberTheory.Langlands.AG
