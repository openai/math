module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZarDesc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Glue

/-!
# The projective space

Represent the projective points functor by the atlas of standard affine charts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open AlgebraicGeometry CategoryTheory
variable {R S T ι : Type} [CommRing R] [CommRing S] [CommRing T]

namespace PS

/-- Points of the `i`th chart. -/
abbrev ChartPt (i : ι) (S : Type) [CommRing S] :=
  {x : Point ι S // x.InChart i}

namespace ChartPt
variable {i : ι}

def z (x : ChartPt i S) : ι → S := x.property.normed

@[simp] theorem z_self (x : ChartPt i S) : x.z i = 1 := x.property.self

theorem coords (x : ChartPt i S) : x.val.Coords x.z := x.property.coords

def map (x : ChartPt i S) (f : S →+* T) : ChartPt i T :=
  ⟨x.val.map f, x.property.map f⟩

@[simp] theorem z_map (x : ChartPt i S) (f : S →+* T) (j : ι) :
    (x.map f).z j = f (x.z j) := x.property.map_normed f j

theorem ext {x y : ChartPt i S} (h : ∀ j, j ≠ i → x.z j = y.z j) : x = y := by
  have e : x.z = y.z := funext fun j => by
    by_cases hj : j = i
    · subst j; simp
    exact h j hj
  exact Subtype.ext (x.coords.unique (by rw [e]; exact y.coords))

theorem exists_z (v : ι → S) (hi : v i = 1) : ∃ x : ChartPt i S, x.z = v := by
  have h : Ideal.span (Set.range v) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨i,hi⟩)
  have c := Point.coords_mkPts v h
  have hi' := (c.inChart_iff i).mpr (by simp [hi])
  exact ⟨⟨_,hi'⟩, (hi'.coords_iff _ hi).mp c⟩

def of (v : ι → S) (hi : v i = 1) : ChartPt i S := (exists_z v hi).choose

@[simp] theorem z_of (v : ι → S) (hi : v i = 1) : (of v hi).z = v := (exists_z v hi).choose_spec

end ChartPt

abbrev Ring (R : Type) [CommRing R] (i : ι) := MvPolynomial {j // j ≠ i} R

open MvPolynomial

open Classical in
def taut (R : Type) [CommRing R] (i : ι) : ChartPt i (Ring R i) :=
  ChartPt.of (fun j => if h : j ≠ i then X ⟨j,h⟩ else 1) (by simp)

@[simp] theorem z_taut (R : Type) [CommRing R] {i : ι} (j : ι) (h : j ≠ i) :
    (taut R i).z j = X ⟨j,h⟩ := by simp [taut,h]

def chartEquiv (i : ι) (f : R →+* S) :
    ChartPt i S ≃ {g : Ring R i →+* S // g.comp C = f} where
  toFun x := ⟨eval₂Hom f (fun j => x.z j.val), by ext; simp⟩
  invFun g := (taut R i).map g.val
  left_inv x := ChartPt.ext fun j h => by simp [h]
  right_inv g := by
    apply Subtype.ext
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa using congr($g.property.symm a)
    · intro j
      simp [j.property]

def chartModel (R : Type) [CommRing R] (i : ι) :
    SchemeModel (fun {S} _ (_ : R →+* S) => ChartPt i S)
      (fun k _ x => ChartPt.map x k) :=
  .affine C (chartEquiv i) (by
    intro S T _ _ f g k h x
    subst g
    apply MvPolynomial.ringHom_ext <;> simp [chartEquiv])

@[instance_reducible]
def chart (R : Type) [CommRing R] (i : ι) : Sch R where
  pt {S} _ _ := ChartPt i S
  map k _ x := ChartPt.map x k
  representable := ⟨chartModel R i⟩

private abbrev basic (a : S) : (Spec (.of S)).Opens := PrimeSpectrum.basicOpen a

private theorem unit_iff_basicOpen (a : S) (k : S →+* T) :
    IsUnit (k a) ↔ Set.range (spMap k) ⊆ basic a := by
  rw [Set.range_subset_iff]
  change IsUnit (k a) ↔ ∀ p : PrimeSpectrum T, k a ∉ p.asIdeal
  constructor
  · intro h p hp
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp h)
  · intro h
    rw [← Ideal.span_singleton_eq_top]
    by_contra hn
    obtain ⟨m, hm, e⟩ := Ideal.exists_le_maximal _ hn
    exact h ⟨m, hm.isPrime⟩ (e (Ideal.subset_span rfl))

private def atlas (R : Type) [CommRing R] (ι : Type) :
    Sch.AtlasRel (chart R (ι := ι)) where
  rel x y := x.val = y.val
  same := ⟨Subtype.ext, congrArg Subtype.val⟩
  symm := Eq.symm
  trans := Eq.trans
  map e f _ := congrArg (fun a : Point _ _ => a.map f) e
  domain i j := by
    apply Sch.DefinesOpen.of_affine
    intro S _ a x
    change ChartPt i S at x
    refine ⟨basic (x.z j), ?_⟩
    intro T _ k
    change (∃ y : ChartPt j T, (x.map k).val = y.val) ↔ _
    rw [← unit_iff_basicOpen, ← ChartPt.z_map, ← (x.map k).coords.inChart_iff]
    exact ⟨fun ⟨y,e⟩ => e.symm ▸ y.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩

private theorem span_iff (s : Set S) :
    Ideal.span s = ⊤ ↔ ∀ p : Spec (.of S), ∃ r ∈ s, p ∈ basic r := by
  change _ ↔ ∀ p : PrimeSpectrum S, ∃ r ∈ s, p ∈ PrimeSpectrum.basicOpen r
  rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff', eq_top_iff]
  change (∀ ⦃p : PrimeSpectrum S⦄, _ → p ∈ _) ↔ _
  simp

private theorem range_spMap (r : S) :
    Set.range (spMap (algebraMap S (Localization.Away r))) = basic r :=
  PrimeSpectrum.localization_away_comap_range ..

private theorem around_away {A B : Test R} {i : A ⟶ B} {p : A.sp}
    (hi : i.Around p) :
    ∃ r : A, p ∈ basic r ∧
      ∃ j : B ⟶ A.under (Test.of (algebraMap A (Localization.Away r))),
        i ≫ j = A.to _ := by
  have := hi.1
  obtain ⟨_, ⟨r,rfl⟩, hp, hr⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hi.2
      i.sp.isOpenEmbedding.isOpen_range
  let f := algebraMap A (Localization.Away r)
  have h : Set.range (spMap f) ⊆ Set.range i.sp := by rw [range_spMap]; exact hr
  let g := spPreimage (IsOpenImmersion.lift i.sp (spMap f) h)
  have e : g.comp i.φ = f := spMap_injective (by
    rw [spMap_comp, spMap_spPreimage]
    exact IsOpenImmersion.lift_fac ..)
  exact ⟨r,hp,⟨g, by rw [← i.w]; exact congrArg (·.comp A.ι) e⟩, Test.hom_ext e⟩

private def test (R : Type) [CommRing R] (ι : Type) : TestFun R where
  pt A := Point ι A
  map i x := x.map i.φ
  map_id := Point.map_id
  map_map i j x := x.map_map i.φ j.φ

private theorem test_sheaf (R : Type) [CommRing R] (ι : Type) : (test R ι).IsSheaf where
  sep {A} {x y} h := by
    let s : Set A := {r |
      let i := A.to (Test.of (algebraMap A (Localization.Away r)))
      (test R ι).map i x = (test R ι).map i y}
    refine Point.eq_of_away (s := s) ((span_iff _).mpr ?_) _ _ (fun r => r.2)
    intro p
    obtain ⟨_,i,hi,e⟩ := h p
    obtain ⟨r,hp,j,ej⟩ := around_away hi
    exact ⟨r,by simp only [s, _root_.Set.mem_ofPred, ← ej, ← TestFun.map_map, e],hp⟩
  glue {A} F := by
    refine (Point.patch (R := A) (ι := ι)
      (fun i x => F.rel (A.to (Test.of i)) x) ?_ ?_).elim (fun x hx => ⟨x, ?_⟩)
    rotate_left 2
    · intro B i
      induction i using Test.under_induction with
      | _ B => intro y hy; exact hx (i := B.ι) hy
    · intro S T B _ _ _ i j x y h k f g e
      let u : Test.of i ⟶ Test.of (g.comp j) := ⟨f,e⟩
      let v : Test.of j ⟶ Test.of (g.comp j) := ⟨g,rfl⟩
      have hu := F.map h (A.underMap u)
      have hv := F.map k (A.underMap v)
      rw [Test.to_underMap] at hu hv
      exact F.unique hu hv
    · apply (span_iff _).mpr
      intro p
      obtain ⟨_,i,h,x,e⟩ := F.cover p
      obtain ⟨r,hp,j,ej⟩ := around_away h
      have k := F.map e j
      rw [ej] at k
      exact ⟨r,⟨_,k⟩,hp⟩

private theorem compare (R : Type) [CommRing R] (ι : Type) :
    ∃ (X : Sch R) (u : ∀ i : ι, chart R i ⟶ X)
      (e : ∀ {S} [CommRing S] (f : R →+* S), Point ι S ≃ X.pt f),
    Sch.IsCover u ∧
    (∀ {S T} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (k : S →+* T) (h : k.comp f = g) (x : Point ι S),
      e g (x.map k) = X.map k h (e f x)) ∧
    (∀ i {S} [CommRing S] (f : R →+* S) (x : ChartPt i S),
      e f x.val = (u i).app f x) := by
  obtain ⟨X,u,hu,h⟩ := (atlas R ι).exists_glue
  let l : (test R ι).LocalEquiv X.testFun := {
    rel {A} x y := ∃ (i : ι) (z : ChartPt i A), z.val = x ∧ (u i).app _ z = y
    map := by
      rintro A B _ _ ⟨i,z,rfl,rfl⟩ k
      exact ⟨i,z.map k.φ,rfl,(u i).naturality k.φ k.w z⟩
    unique := by
      rintro A _ _ _ ⟨i,z,hz,rfl⟩ ⟨j,w,hw,rfl⟩
      exact h.mp (hz.trans hw.symm)
    unique' := by
      rintro A _ _ _ ⟨i,z,rfl,hz⟩ ⟨j,w,rfl,hw⟩
      exact h.mpr (hz.trans hw.symm)
    cover {A} x p := by
      obtain ⟨r, ⟨i,hi⟩, hp⟩ := (span_iff _).mp (Point.span_chart x) p
      refine ⟨_, A.to (Test.of (algebraMap A (Localization.Away r))), ⟨?_,?_⟩, _, i, ⟨_,hi⟩, rfl, rfl⟩
      · change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r))))
        infer_instance
      · exact (range_spMap r).symm ▸ hp
    cover' {A} y p := by
      obtain ⟨i,hi⟩ := hu.covers (X.probe y p)
      have := hu.openImmersion i
      obtain ⟨_,k,hk,e⟩ := Sch.probe_around (V := (u i).scheme.left.opensRange) hi
      obtain ⟨x,hx⟩ := ((u i).range_app_of_open _).mpr e
      exact ⟨_, k, hk, _, i, x, rfl, hx⟩
  }
  exact ⟨X,u,(fun f => l.equiv X.testFun_isSheaf (test_sheaf ..) (Test.of f)),hu,
    (fun {S T} _ _ {f g} k h x =>
      l.naturality (S := Test.of f) X.testFun_isSheaf x (show Test.of f ⟶ Test.of g from ⟨k,h⟩)),
    (fun i {_} _ f x => l.val_rel (S := Test.of f) X.testFun_isSheaf ⟨i,x,rfl,rfl⟩)⟩

theorem representable (R : Type) [CommRing R] (ι : Type) :
    Nonempty (SchemeModel (fun {S} _ (_ : R →+* S) => Point ι S)
      (fun k _ x => x.map k)) := by
  obtain ⟨X,_,e,_,he,_⟩ := compare R ι
  refine ⟨⟨X.scheme, fun f => (e f).trans (X.model.equiv f), ?_⟩⟩
  intro S T _ _ f g k h x
  rw [Equiv.trans_apply, Equiv.trans_apply, he k h]
  exact X.model.naturality ..

end PS

/-- Projective space with homogeneous coordinates indexed by `ι`. -/
@[instance_reducible]
def PS (R : Type) [CommRing R] (ι : Type) : Sch R where
  pt {S} _ _ := PS.Point ι S
  map k _ x := x.map k
  representable := PS.representable R ι

namespace PS

theorem bc (f : R →+* S) : (PS R ι).bc f = PS S ι := rfl

def incl (R : Type) [CommRing R] (i : ι) : chart R i ⟶ PS R ι where
  app _ x := x.val
  naturality _ _ _ := rfl

instance (R : Type) [CommRing R] (i : ι) : IsOpenImmersion (incl R i).scheme.left := by
  obtain ⟨X,u,e,hu,he,hw⟩ := compare R ι
  let g : PS R ι ⟶ X := ⟨fun f => e f, he⟩
  have hg : IsIso g := (Sch.isIso_iff_app _).mpr (fun f => (e f).bijective)
  have hg' := (Sch.isIso_scheme_iff _).mpr hg
  have w : incl R i ≫ g = u i := by ext S _ f x : 1; exact hw i f x
  have : IsOpenImmersion ((incl R i).scheme.left ≫ g.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, w]
    exact hu.openImmersion i
  exact IsOpenImmersion.of_comp _ g.scheme.left

theorem cover (R : Type) [CommRing R] (ι : Type) :
    Sch.IsCover (incl R (ι := ι)) := by
  refine Sch.IsCover.of_field (fun _ => inferInstance) (fun y => ?_)
  obtain ⟨i,h⟩ := Point.exists_inChart y
  exact ⟨i,⟨_,h⟩,rfl⟩

variable (R) (i : ι)
open MvPolynomial

theorem range_incl (f : R →+* S) (x : (PS R ι).pt f) :
    x ∈ Set.range ((incl R i).app f) ↔ Point.InChart x i :=
  ⟨by rintro ⟨y,rfl⟩; exact y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem probe_taut_isIso :
    IsIso ((chart R i).probe (f := C) (taut R i)) := by
  have : IsIso ((chart R i).ofPt (a := C) (taut R i)) :=
    (Sch.isIso_iff_app _).mpr (fun f => (chartEquiv i f).symm.bijective)
  rw [← Sch.probe_ofPt]
  have := (Sch.isIso_scheme_iff _).mpr this
  infer_instance

@[instance_reducible]
def aff : (PS R ι).AffChart where
  S := Ring R i
  a := C
  pt := (taut R i).val
  openImmersion := by
    change IsOpenImmersion ((PS R ι).probe ((incl R i).app C (taut R i)))
    rw [Sch.probe_app]
    have := probe_taut_isIso R i
    infer_instance

theorem aff_opens : (aff R i).opens = (incl R i).scheme.left.opensRange := by
  apply SetLike.coe_injective
  change Set.range ((PS R ι).probe ((incl R i).app C (taut R i))) =
    Set.range (incl R i).scheme.left
  rw [Sch.probe_app]
  have := probe_taut_isIso R i
  exact Scheme.Hom.surjective _ |>.range_comp _

theorem aff_contains {f : R →+* S} (x : (PS R ι).pt f) :
    (aff R i).contains x ↔ Point.InChart x i := by
  rw [Sch.AffChart.contains, aff_opens, ← range_incl, Sch.NatHom.range_app_of_open]; rfl

theorem isAtlas (R : Type) [CommRing R] (ι : Type) : Sch.IsAtlas (aff R (ι := ι)) :=
  Sch.IsAtlas.of_exists_contains_field (fun x => by
    simp_rw [aff_contains]
    exact Point.exists_inChart x)

end PS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
