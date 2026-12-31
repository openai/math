module

public import OAI.NumberTheory.Langlands.AG.IsoAbove
public import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import OAI.NumberTheory.Langlands.AG.Diagonal

/-!
# Lifting to a locally étale space from a closed locus

Suppose X→Y admits an étale atlas, and is trivial over the complement
of Z closed in Y. Then sections over Z lift uniquely to global sections.
We work with the base-changed version.
-/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] {X Y H : Space k} {f : X ⟶ Y} {g : H ⟶ X}

lemma hits_etale {A} (y : Y A) (et : Etale f)
    (hit : ∀ p, point y p ∈ Set.range (ptMap f)) :
    FLocal A fun a => ∃ x, f.app x = Y.map a y := by
  let b := pb.snd f (ofPoint y)
  have sq := pb.isPullback f (ofPoint y)
  have h := (et.base sq).smooth
  have s : FpqcJoint (fun _ : Unit => b) := .of_flat_lfp
    (fun _ => h.flat) (fun _ => h.locallyFinitePresentation) fun t =>
      ⟨(), by rw [sq.flip.range_ptMap]; simpa [ptMap_ofPoint] using hit (ptSpec A t)⟩
  refine (s (𝟙 A)).mono ?_
  rintro B φ ⟨_, z, e⟩
  exact ⟨_, z.property.trans (congrArg (ofPoint y).app e)⟩

public lemma chart_diag_open [FpqcSheaf X] (hg : Etale g) (h : Etale (g ≫ f))
    (surj : Function.Surjective (ptMap g)) : OpenImm (diagonal f) := by
  let i : pb (g ≫ f) (g ≫ f) ⟶ pb f (g ≫ f) :=
    pb.lift (pb.fst .. ≫ g) (pb.snd ..) (pb.condition (g ≫ f) (g ≫ f))
  let j : pb f (g ≫ f) ⟶ pb f f :=
    pb.lift (pb.fst ..) (pb.snd .. ≫ g) (pb.condition f (g ≫ f))
  have ei : IsPullback (pb.fst ..) i g (pb.fst ..) :=
    .of_bot (pb.isPullback ..) rfl (pb.isPullback ..)
  have ej : IsPullback (pb.snd ..) j g (pb.snd ..) :=
    .of_bot (pb.isPullback ..).flip rfl (pb.isPullback ..).flip
  have et : Etale (g ≫ diagonal f) :=
    show Etale (diagonal (g ≫ f) ≫ i ≫ j) from
      h.etale_diag.etale.comp ((hg.base ei).comp (hg.base ej))
  have eq : Set.range (ptMap (diagonal f)) = Set.range (ptMap (g ≫ diagonal f)) :=
    Set.Subset.antisymm
      (by rintro _ ⟨x,rfl⟩; obtain ⟨y,rfl⟩ := surj x; exact ⟨y,ptMap_comp ..⟩)
      (by rintro _ ⟨x,rfl⟩; exact ⟨_,(ptMap_comp ..).symm⟩)
  refine ⟨(Space.mono_iff_injective _).mpr fun _ => diagonal_injective f, ?_, ?_⟩
  · rw [eq]
    exact (et.smooth.flat.isOpenMap et.smooth.locallyFinitePresentation).isOpen_range
  · intro A y hit
    rw [eq] at hit
    refine ⟨y.val.1,Subtype.ext (Prod.ext rfl ?_)⟩
    refine FpqcSheaf.eq ((hits_etale y et hit).mono ?_)
    rintro B a ⟨x,e⟩
    exact (congrArg (·.val.1) e.symm).trans (congrArg (·.val.2) e)

public lemma open_diag_ext (d : OpenImm (diagonal f)) {A} {x y : X A} (e : f.app x = f.app y)
    (h : ∀ {K} (a : A ⟶ K), IsField K → X.map a x = X.map a y) : x = y := by
  let z : pb f f A := ⟨(x,y),e⟩
  have hit (p) : point z p ∈ Set.range (ptMap (diagonal f)) := by
    rw [← point_toResidue]
    exact ⟨point (X.map (toResidue p) x) ⊥, congrArg (point · ⊥)
      (Subtype.ext (Prod.ext rfl (h _ (Field.toIsField _))))⟩
  obtain ⟨u, eq⟩ := d.exists_lift_point z hit
  exact (congrArg (·.val.1) eq.symm).trans (congrArg (·.val.2) eq)

variable {U Z : Space k} (b : U ⟶ Y) (i : Z ⟶ U) (s : Z ⟶ X)

private def Rel (f : X ⟶ Y) (b : U ⟶ Y) (i : Z ⟶ U) (s : Z ⟶ X) {A} (u : U A) (x : X A) :=
  f.app x = b.app u ∧ ∀ {B} (a : A ⟶ B) (z : Z B), i.app z = U.map a u → X.map a x = s.app z

lemma rel_total (ci : ClosedImm i) (d : OpenImm (diagonal f))
    (et : Etale (g ≫ f)) (surj : Function.Surjective (ptMap g))
    (sq : s ≫ f = i ≫ b)
    (all : ∀ {K : CommAlgCat k}, IsField K → ∀ u : U K,
      (∃ z, i.app z = u) ∨ (∃! x, f.app x = b.app u))
    {A} (u : U A) :
    FLocal A fun a => ∃ x, Rel f b i s (U.map a u) x := by
  let l := pb.fst f b
  let r := pb.snd f b
  let t := pb.fst r i
  let cmp := pb.lift (t ≫ l) (pb.snd .. ≫ s) (f := f) (g := f) (by
    rw [Category.assoc, Category.assoc, pb.condition f b, sq, ← Category.assoc, pb.condition r i,
      Category.assoc])
  let agree := ptMap cmp ⁻¹' Set.range (ptMap (diagonal f))
  have ag : IsOpen agree := d.isOpen.preimage (continuous_ptMap _)
  let good := (ptMap t '' agreeᶜ)ᶜ
  have op : IsOpen good :=
    ((ci.pb_fst r).universallyClosed.isClosedMap _ ag.isClosed_compl).isOpen_compl
  have pts (p : U.Pt) : ∃ x ∈ good, ptMap r x = p := by
    by_cases hp : p ∈ Set.range (ptMap i)
    · obtain ⟨z,rfl⟩ := hp
      cases z with | point B z q =>
      let w : pb r i B := ⟨( (pb.lift s i sq).app z, z), rfl⟩
      refine ⟨ptMap t (point w q), ?_, rfl⟩
      rintro ⟨e, ne, he⟩
      have : Mono t := (ci.pb_fst r).mono
      obtain rfl := injective_ptMap _ he
      exact ne ⟨point (s.app z) q, rfl⟩
    · induction p using Pt.inductionField with | point K v =>
      rcases all (Field.toIsField _) v with (⟨z,rfl⟩|⟨x,e,-⟩)
      · exact (hp ⟨point z ⊥, rfl⟩).elim
      · refine ⟨point ⟨(x,v),e⟩ ⊥, ?_, rfl⟩
        rintro ⟨w, -, hw⟩
        refine hp ⟨ptMap (pb.snd ..) w, ?_⟩
        rw [←ptMap_comp, ←pb.condition, ptMap_comp, hw]
        rfl
  let j : pb (g ≫ f) b ⟶ pb f b :=
    pb.lift (pb.fst .. ≫ g) (pb.snd ..) (pb.condition (g ≫ f) b)
  have cart : IsPullback (pb.fst ..) j g l := .of_bot (pb.isPullback ..) rfl (pb.isPullback ..)
  let G := ptMap j ⁻¹' good
  have eo : IsOpen G := op.preimage (continuous_ptMap _)
  let m := ((pb (g ≫ f) b).onSet G).ι
  have cov : Etale (m ≫ (j ≫ r)) := (openImm_onSet eo).etale.comp (et.pb_snd _)
  have hit (p : PrimeSpectrum A) : point u p ∈ Set.range (ptMap (m ≫ j ≫ r)) := by
    obtain ⟨x,gx,hx⟩ := pts (point u p)
    have h : x ∈ Set.range (ptMap j) := by rw [cart.flip.range_ptMap]; exact surj _
    obtain ⟨y,rfl⟩ := h
    have hy : y ∈ Set.range (ptMap m) := by rw [range_ptMap_onSet]; exact gx
    obtain ⟨z,rfl⟩ := hy
    exact ⟨z, by rw [ptMap_comp, ptMap_comp,hx]⟩
  refine (hits_etale u cov hit).mono ?_
  rintro B a ⟨w,e⟩
  let x := j.app w.val
  rw [←e]
  refine ⟨l.app x,x.2, ?_⟩
  intro C c z he
  let y : pb r i C := ⟨((pb f b).map c x,z),(r.naturality ..).trans he.symm⟩
  have ok (p : PrimeSpectrum C) : point y p ∈ agree := by
    by_contra nh
    exact w.2 (primeMap c p) ⟨point y p, nh, point_map ..⟩
  obtain ⟨v,hv⟩ := d.exists_lift_point (cmp.app y) ok
  exact (congrArg (·.val.1) hv.symm).trans (congrArg (·.val.2) hv)

public lemma chart_lift [FpqcSheaf X] [FpqcSheaf Y] (ci : ClosedImm i)
    (d : OpenImm (diagonal f))
    (et : Etale (g ≫ f)) (surj : Function.Surjective (ptMap g))
    (sq : s ≫ f = i ≫ b)
    (all : ∀ {K : CommAlgCat k}, IsField K → ∀ u : U K,
      (∃ z, i.app z = u) ∨ (∃! x, f.app x = b.app u)) :
    ∃ F : U ⟶ X, F ≫ f = b ∧ i ≫ F = s := by
  have tot {A} (u : U A) := rel_total b i s ci d et surj sq all u
  have map {A B} (a : A ⟶ B) {u x} (h : Rel f b i s u x) :
      Rel f b i s (U.map a u) (X.map a x) :=
    ⟨by rw [f.naturality,h.1,b.naturality],
     fun c z e => (X.map_comp a c x).symm.trans (h.2 _ z (e.trans (U.map_comp a c u).symm))⟩
  have uniq {A} {u : U A} {x y} (h : Rel f b i s u x) (h' : Rel f b i s u y) : x = y := by
    refine open_diag_ext d (h.1.trans h'.1.symm) ?_
    intro K a hk
    rcases all hk (U.map a u) with (⟨z,e⟩ | hx)
    · exact (h.2 a z e).trans (h'.2 a z e).symm
    · exact hx.unique (map a h).1 (map a h').1
  obtain ⟨F,h⟩ := FpqcSheaf.exists_hom _ map uniq tot
  refine ⟨F, ?_, ?_⟩
  · ext A u : 1
    refine FpqcSheaf.eq ((tot u).mono ?_)
    rintro B a ⟨x,hx⟩
    rw [← Hom.naturality, ← b.naturality,comp_app,h _ x hx,hx.1]
  · ext A z : 1
    apply h
    refine ⟨congrArg (fun f => f.app z) sq, ?_⟩
    intro B a y ey
    rw [← s.naturality]
    exact congrArg _ ((Space.mono_iff_injective _).mp ci.mono _ ((i.naturality ..).trans ey.symm))

end OAI.NumberTheory.Langlands.AG
