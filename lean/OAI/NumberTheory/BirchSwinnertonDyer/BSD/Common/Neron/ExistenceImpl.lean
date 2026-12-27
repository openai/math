module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Combined
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Translate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Closed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FormalBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

/-!
# Existence of finite type Néron models

We prove existence here over a complete DVR with perfect residue field,
for smooth proper integral commutative group schemes over the fraction field.
In particular this gives Néron models for our abelian varieties over local
fields.

## Outline

Our argument is influenced by Bosch–Lütkebohmert–Raynaud. The key is
constructing an affine dense piece of the model and controlling rational maps
to it.

* We work with "probes" (`J`), essentially affine schemes with a point of
  the group over their generic fibre. Our criterion (`Glue`) asks to show
  that every smooth probe factors locally through one of a finite family
  of "patches". These are smooth and satisfy two rigidity properties
  (thin and sticky) which allow them to be glued into a separated scheme.
* Frames are smooth probes generically open, with irreducible nonempty
  special fibre and a system of parameters. Smoothening says they cover,
  in a suitable sense, points over unramified valuation rings. They have an
  order (of a chosen invariant volume); when comparing two frames of equal
  order, one gets a sort of inverse function theorem. By compactness of
  a valuation space and properness we see the order attains a minimum,
  with finitely many valuations over the special point.
* We build a smooth probe W generically open combining all these optimal
  frames (`Combined`). The inverse function theorem then implies the
  stable translation property: given a smooth probe B, translation on W
  by the point B is defined and dominant at the generic points of the
  special fibre of B × W.
* Then W is a patch. Crucial is studying a ternary operation on B × B × W:
  translate on W then translate back using the second copy of B. This is
  defined on the diagonal, by the translation property plus a local UFD
  argument (`Diagonal`).
* W need not suffice to cover. We use a combination of translation and
  descent to construct new patches (`Translate`). Then we reach this file:
  using closed points and lifts, we show there are enough patches. Finiteness
  follows by testing on differences W − W.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open IsLocalRing
open scoped TensorProduct

variable {R K A B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {G : GS K}
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

omit [IsFractionRing R K] in
lemma J.Open.sticky_unit {x : J R G A} (hx : x.Open) (ha : IsUnit (varpi R A)) :
    x.Sticky := by
  rintro B _ _ _ y q _ T _ _ _ _ g _ ⟨f,hf⟩
  exact hx.generic (IsUnit.of_map g _ (by rw [map_varpi]; exact unit_of_map f ha))
    g _ ⟨f,hf⟩

section Generic

variable (R G)
variable [AlgebraicGeometry.Smooth G.space.scheme.hom]

def affinePatch (c : G.space.AffChart) : Patch R G :=
  letI := affAlg R c
  ⟨_,smooth_aff R c,_,(open_aff R c).thin,(open_aff R c).sticky_unit (affBase R c).unit⟩

lemma generic_cover [CompactSpace G.space.scheme.left] :
    ∃ t : Finset (Patch R G), ∀ {A} [CommRing A] [Algebra R A] [IsLocalRing A],
      IsUnit (varpi R A) → ∀ x : J R G A, ∃ P ∈ t, x.Fits P.pt := by
  classical
  let U : G.space.AffChart → Set G.space.scheme.left := fun c => c.opens
  have hc : Set.univ ⊆ ⋃ c, U c := fun p _ => Set.mem_iUnion.mpr (G.space.exists_affChart p)
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover U (fun c => c.opens.isOpen) hc
  refine ⟨s.image (affinePatch R G),?_⟩
  intro A _ _ _ ha x
  obtain ⟨k⟩ := GBase.of_unit K ha
  obtain ⟨c,cs,hx⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ (G.space.support (k.value x))))
  exact ⟨_,Finset.mem_image_of_mem _ cs,(fits_aff c k _).mpr ((c.contains_iff _).mpr hx)⟩

end Generic

lemma snd_finite (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Finite R A] : (snd R A B).toRingHom.Finite := by
  unfold snd
  rw [← Algebra.TensorProduct.comm_comp_includeLeft]
  exact (RingHom.Finite.of_surjective _ (Algebra.TensorProduct.comm R B A).surjective).comp
    (show (algebraMap B (B ⊗[R] A)).Finite from RingHom.finite_algebraMap.mpr inferInstance)

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma center_of_finite {T : Type} [CommRing T] [Algebra R T] [IsLocalRing T]
    (a : A →ₐ[R] T) (i : T →ₐ[R] B) (hi : i.toRingHom.Finite) (m : Ideal B) [m.IsMaximal] :
    center ((alg R B (Localization.AtPrime m)).comp (i.comp a)) = center a := by
  let := i.toRingHom.toAlgebra
  have : Module.Finite T B := hi
  change ((center (alg R B _)).under T).comap a.toRingHom = _
  rw [center_at,eq_maximalIdeal (inferInstance : (m.under T).IsMaximal)]

namespace J

variable [G.Separated] {W : Patch R G} (h : W.pt.Translates)
    (hn : ¬ IsUnit (varpi R W.A))
    [PerfectField (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

include h hn

/-- Translate a given section into W by a point of W over a new
auxiliary ring. -/
lemma shift_aux (a : Aux R) (x : J R G a.S) :
    ∃ (b : Aux R) (f : W.A →ₐ[R] b.S), (x.shift (map f W.pt)).Fits W.pt := by
  let T := a.S ⊗[R] W.A
  have : Algebra.Smooth R T := .comp R a.S _
  have := Algebra.FiniteType.isNoetherianRing R T
  let y := x.shift W.pt
  obtain ⟨b,f,hf⟩ := lift_good _ (snd_finite R a.S W.A) hn (isOpen_fits y W.pt) (by
    intro q hq
    have := tf_at (R := R) q.asIdeal
    let i := alg R T (Localization.AtPrime q.asIdeal)
    obtain ⟨g,hg,-⟩ := h x (i.comp (fst R _ _)) (i.comp (snd R _ _)) (by
      have : pair (i.comp (fst R _ _)) (i.comp (snd R _ _)) = i :=
        tensor_ext (pair_fst ..) (pair_snd ..)
      rw [this]; exact .loc hq)
    exact ⟨g,show map g W.pt = map i (x.shift W.pt) from by rw [hg,shift,map_add]; rfl⟩)
  have := tf_tensor R a.S b.S
  refine ⟨b,f,Thin.fits W.thin ?_⟩
  intro m _
  let i := alg R (a.S ⊗[R] b.S) (Localization.AtPrime m)
  let g := pair (i.comp (fst R _ _)) (i.comp ((snd R _ _).comp f))
  have hq := hf ⟨center g,inferInstance⟩ (by
    change center (g.comp (snd R _ _)) = _
    rw [pair_snd]
    exact center_of_finite f _ (snd_finite ..) m)
  change (y.extend (Localization.AtPrime (center g))).Fits W.pt at hq
  have hg : (map g y).Fits W.pt := by
    rw [← atLift_comp (center g) g rfl]
    exact hq.map (atLift _ g rfl)
  unfold y at hg
  rw [shift,map_add,← map_comp,← map_comp,pair_fst,pair_snd] at hg
  rw [extend,shift,map_add]
  exact hg

variable [Algebra.Smooth R A]

/-- Coverage of a special point. -/
lemma special (x : J R G A) (q : Ideal A) [q.IsMaximal] (hq : varpi R A ∈ q) :
    ∃ P : Patch R G, (x.extend (Localization.AtPrime q)).Fits P.pt := by
  obtain ⟨a,g,hg⟩ := lift_special q hq
  obtain ⟨b,f,hf⟩ := shift_aux h hn a (map g x)
  obtain ⟨P,hP⟩ := W.translate (map f W.pt)
  exact ⟨P,Sticky.detect P.sticky x (alg R A _) g (hg.trans (center_at R q).symm)
    ((hP _).mpr hf)⟩

open PrimeSpectrum

variable [AlgebraicGeometry.Smooth G.space.scheme.hom] [CompactSpace G.space.scheme.left]

lemma subcover (x : J R G A) :
    ∃ t : Finset (Patch R G), ∀ {C} [CommRing C] [Algebra R C] [IsLocalRing C]
      (f : A →ₐ[R] C), ∃ P ∈ t, (map f x).Fits P.pt := by
  have := Algebra.FiniteType.isNoetherianRing R A
  let U (P : Patch R G) : Set (PrimeSpectrum A) :=
    {q | (x.extend (Localization.AtPrime q.asIdeal)).Fits P.pt}
  have ho (P) : IsOpen (U P) := isOpen_fits _ _
  have hc : Set.univ ⊆ ⋃ P, U P := by
    intro q _
    obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ q.isPrime.ne_top
    have sp : q ⤳ (⟨m,inferInstance⟩ : PrimeSpectrum A) := (le_iff_specializes ..).mp hle
    rw [Set.mem_iUnion]
    by_cases e : varpi R A ∈ m
    · obtain ⟨P,hP⟩ := special h hn x m e
      exact ⟨P,sp.mem_open (ho P) hP⟩
    · obtain ⟨s,hs⟩ := generic_cover R G
      obtain ⟨P,_,hP⟩ := hs ((varpi_at_unit_iff m).mpr e) (x.extend _)
      exact ⟨P,sp.mem_open (ho P) hP⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨t,?_⟩
  intro C _ _ _ f
  obtain ⟨P,hP,hf⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ ⟨center f,inferInstance⟩))
  rw [← atLift_comp (center f) f rfl]
  exact ⟨P,hP,Fits.map hf (atLift _ f rfl)⟩

/-- A single finite family covers everything. -/
lemma finite_cover :
    ∃ t : Finset (Patch R G),
      ∀ {B} [CommRing B] [Algebra R B] [Algebra.Smooth R B] (x : J R G B)
        (q : Ideal B) [q.IsMaximal],
        ∃ P ∈ t, (x.extend (Localization.AtPrime q)).Fits P.pt := by
  classical
  obtain ⟨s,hs⟩ := generic_cover R G
  have : Algebra.Smooth R (W.A ⊗[R] W.A) := .comp R W.A _
  obtain ⟨t,ht⟩ := subcover h hn (W.pt.shift (-W.pt))
  refine ⟨s ∪ t,?_⟩
  intro B _ _ _ x q _
  by_cases e : varpi R B ∉ q
  · obtain ⟨P,hP,hx⟩ := hs ((varpi_at_unit_iff q).mpr e) (x.extend _)
    exact ⟨P,Finset.mem_union_left t hP,hx⟩
  obtain ⟨a,g,hg⟩ := lift_special q (not_not.mp e)
  obtain ⟨b,f,z,hz⟩ := shift_aux h hn a (map g x)
  let C := a.S ⊗[R] b.S
  have : Nontrivial C := (fst_ff R a.S b.S).injective.nontrivial
  obtain ⟨m,hm⟩ := Ideal.exists_maximal C
  have := tf_tensor R a.S b.S
  have := tf_at (R := R) m
  let i := alg R C (Localization.AtPrime m)
  let d := (fst R a.S b.S).comp g
  let v := pair z ((snd R a.S b.S).comp f)
  have : map v (W.pt.shift (-W.pt)) = map d x := by
    rw [shift,map_add,← map_comp,← map_comp,pair_fst,pair_snd,hz,shift,map_neg,
      map_comp,add_neg_cancel_right]
    rfl
  obtain ⟨P,hP,hf⟩ := ht (i.comp v)
  rw [map_comp,this] at hf
  refine ⟨P,Finset.mem_union_right _ hP,Sticky.detect P.sticky x (alg R B _) (i.comp d) ?_ hf⟩
  rw [center_of_finite g _ (RingHom.finite_algebraMap.mpr inferInstance) m,hg,center_at]

end J

variable (R G)
    [PerfectField (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

open AlgebraicGeometry

lemma exists_model [G.Separated] [G.IsSmooth] [IsProper G.scheme.hom]
    [AlgebraicGeometry.IsIntegral G.scheme.left] :
    ∃ M : GroupModel R G, M.IsNeron ∧ M.scheme.FiniteType := by
  have : Smooth G.space.scheme.hom := inferInstanceAs (Smooth G.scheme.hom)
  have : IsProper G.space.scheme.hom := inferInstanceAs (IsProper G.scheme.hom)
  have : AlgebraicGeometry.IsIntegral G.space.scheme.left := inferInstanceAs
    (AlgebraicGeometry.IsIntegral G.scheme.left)
  have := QuasiCompact.compactSpace_of_compactSpace G.space.scheme.hom
  have := smooth_fraction R K
  obtain ⟨W,hn,h⟩ := exists_dense R G
  obtain ⟨t,ht⟩ := J.finite_cover h hn
  let e := Fintype.equivFin ↥t
  let p (i : Fin (Fintype.card ↥t)) := (e.symm i).val
  have : Covering p := by
    intro B _ _ _ x q _
    obtain ⟨P,hP,hx⟩ := ht x q
    exact ⟨e ⟨P,hP⟩,by unfold p; rw [e.symm_apply_apply]; exact hx⟩
  obtain ⟨M,hM,hft,-⟩ := this.exists_neron
  exact ⟨M,hM,hft inferInstance⟩

public theorem Impl.exists_neron_local {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (A : AV F) :
    ∃ M : GroupModel (LocalInt F) A.toGS, M.IsNeron ∧ M.scheme.FiniteType := by
  have : IsAdicComplete (maximalIdeal (LocalInt F)) (LocalInt F) := by
    let R := LocalInt F
    have : maximalIdeal R = Ideal.span {uniformizer R} := by
      simpa [varpi_self] using map_maximalIdeal R R
    rw [this]
    have hp := irreducible_uniformizer R
    exact isAdicComplete_principal_localInt _ (fun h => hp.ne_zero (Subtype.ext h))
      (LocalInt.mem_maximalIdeal_iff.mp hp.not_isUnit)
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.toGS.scheme.hom
  exact exists_model (LocalInt F) A.toGS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
