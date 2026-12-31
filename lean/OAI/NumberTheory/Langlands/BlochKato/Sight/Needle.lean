module

public import OAI.NumberTheory.Langlands.BlochKato.Sight.Vectors
public import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.ProjSpaceOpen
import OAI.NumberTheory.Langlands.AG.DimensionExtension

/-!
# The typical linear system separates tangent directions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sight

open _root_.CategoryTheory AG Space QC AlgebraicGeometry.Langlands.EtaleTheory Filter

set_option autoImplicit false

variable {K : Type} [Field K] {X Y : Space ℤ} {f : X ⟶ spec K}
  {A : CommAlgCat.{0} ℤ}
  {L : Line X} (S : SecModel f L.sheaf)
  {d : ℕ}

def Sharp (a : X ⟶ Y) : Set X.Pt :=
  {z | ∃ (Z : Space ℤ) (i : Z ⟶ X), OpenImm i ∧
    z ∈ Set.range (ptMap i) ∧ FormallyUnramified (i ≫ a)}

lemma coordinates (s : L.sheaf.Sec) (hs : Smooth f) (hd : FibersPureDim f d)
    {z : X.Pt} (hz : z ∈ s.nonvanishing) :
    ∃ (A : CommAlgCat.{0} ℤ) (x : X A) (p : PrimeSpectrum A)
      (u : L.Frame x) (b : Spec A ⟶ AffSpace (spec K) (Fin d)),
      IsChart x ∧ point x p = z ∧ u.coeff (s.eval x) = 1 ∧
      Etale b ∧ ofPoint x ≫ f = b ≫ AffSpace.π _ _ := by
  let i := s.away.ι
  have hi : OpenImm i := openImm_onSet (s.isOpen_nonvanishing L.isLine.isBundle)
  obtain ⟨w,rfl⟩ : z ∈ Set.range (ptMap i) := (range_ptMap_onSet _).symm.subset hz
  obtain ⟨A,y,b,g,⟨p,rfl⟩,e,t⟩ := Smooth.coordinates_dim (hi.etale.smooth.comp hs)
    (hd.etale hs.locallyFiniteExpansion hi.etale) w
  let x := i.app y
  obtain ⟨u,k⟩ := (s.away_mem_line x).mp y.2
  have r : ofPoint x = ofPoint y ≫ i := (ofPoint_comp ..).symm
  exact ⟨A,x,p,u,b,by rw [IsChart,r]; exact g.comp hi,
    (ptMap_point i _ _).symm,by rw [← k,u.coeff_vec],e,by rw [r,Category.assoc,t]⟩

section

variable {x : X A} [Algebra (aff K) A]
    (he : (poly f x).hom.toRingHom = algebraMap (aff K) A)

include he in
lemma detecting_tuple {b : Spec A ⟶ AffSpace (spec K) (Fin d)} (hb : Etale b)
    (e : ofPoint x ≫ f = b ≫ AffSpace.π _ _)
    (p : PrimeSpectrum A) :
    ∃ t : Fin d → A, Detect (aff K) p t := by
  let z := (b.app (𝟙 A)).2
  have w : b = ofPoint ((poly f x,z) : AffSpace (spec K) _ A) := by
    rw [ofPoint_comp] at e
    refine (ofPoint_app_id b).symm.trans (congrArg ofPoint (Prod.ext ?_ rfl))
    exact (congrArg (fun a => a.app (𝟙 A)) e).symm
  rw [w,from_poly (poly f x) he z] at hb
  let j := AffSpace.ofSpec (aff K) (Fin d)
  have hp := hb.comp (BaseStable.of_iso Etale (inv j))
  rw [Category.assoc,IsIso.hom_inv_id,Category.comp_id] at hp
  exact ⟨_,detects_X p (MvPolynomial.aeval z) hp.formallyUnramified.spec⟩

include he in
lemma fin (hx : IsChart x) (hs : Smooth f) :
    Algebra.FiniteType (aff K) A := by
  have h : Smooth (ofPoint x ≫ f) := hx.etale.smooth.comp hs
  rw [ofPoint_comp] at h
  rw [← RingHom.finiteType_algebraMap,← he]
  change Smooth (Spec.map (poly f x)) at h
  exact h.locallyFinitePresentation.locallyFiniteType.spec

lemma sharp {ι : Type} (i : ι) (t : ι → S.P) (g : Generates (fun j => S.sec (t j)))
    [Algebra.FiniteType (aff K) A]
    (hx : IsChart x) (u : L.Frame x) (hi : ratio S he u (t i) = 1)
    (p : PrimeSpectrum A)
    (hd : Detect (aff K) p (fun j : {j // j ≠ i} => ratio S he u (t j.val))) :
    point x p ∈ Sharp (pencil S t g) := by
  let z (j : {j // j ≠ i}) := ratio S he u (t j.val)
  obtain ⟨a,ha,h⟩ := Detect.away (p := p) MvPolynomial.X (MvPolynomial.aeval z)
    (by simpa using hd)
  obtain ⟨q,rfl⟩ := exists_primeMap_toAway ha
  refine ⟨_,_, (openImm_toAway a).comp hx, ?_,?_⟩
  · rw [← ofPoint_map, range_ptMap_ofPoint]
    exact ⟨q,point_map ..⟩
  · rw [Category.assoc,chart_pencil S he u i t g hi,← Category.assoc,
        ← Category.assoc,← Spec.map_comp]
    exact ((locally_spec.mpr h).comp
      (BaseStable.of_iso FormallyUnramified _)).comp ((ProjSpace.openImm_chart ..).locally _)

end

lemma sharp_run (h : VeryAmple f L) (hs : Smooth f) (hd : FibersPureDim f d)
    (z : X.Pt) :
    ∀ᶠ t in run (aff K) S.P (d+1), ∀ g, z ∈ Sharp (pencil S t g) := by
  rw [run_succ]
  apply (avoid S h z).mono
  intro v hv
  obtain ⟨A,x,p,u,b,hx,rfl,hu,hb,e⟩ := coordinates (S.sec v) hs hd hv
  let := (poly f x).hom.toRingHom.toAlgebra
  have := fin rfl hx hs
  obtain ⟨a,ha⟩ := detecting_tuple rfl hb e p
  refine (detect_run _ (ratio_detect S rfl u h hx p) a ha).mono ?_
  intro t ht g
  apply sharp S rfl 0 (Fin.cons v t) g hx u hu p
  intro δ hδ
  apply ht δ
  intro j
  simpa using hδ ⟨j.succ,Fin.succ_ne_zero _⟩

end OAI.NumberTheory.Langlands.BlochKato.Sight
