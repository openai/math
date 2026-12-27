module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Graph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# The graph is open in the source

If the target probe is a patch and the source is smooth, projection from
the graph to the source is an open immersion. At each point of the graph,
stickiness of the target produces a section over the local ring at its image,
and spreading and uniqueness make this a local inverse in the Zariski topology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open CategoryTheory AlgebraicGeometry

variable {R A B P : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing P]
    [Algebra R A] [Algebra R B] [Algebra R P]

section Criterion

variable [Algebra A P]

lemma away_of_section (r : A) (g : P →ₐ[A] Localization.Away r)
    (hu : ∀ a b : P →ₐ[A] Localization.Away (algebraMap A P r), a = b) :
    IsLocalization.Away r (Localization.Away (algebraMap A P r)) := by
  let f := algebraMap A P r
  let a : Localization.Away r →ₐ[A] Localization.Away f :=
    awayLift (by rw [IsScalarTower.algebraMap_apply A P]; exact IsLocalization.Away.algebraMap_isUnit f)
  let b : Localization.Away f →ₐ[A] Localization.Away r :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := g) (by
      rintro ⟨_,n,rfl⟩
      change IsUnit (g ((algebraMap A P r)^n))
      rw [map_pow, g.commutes]
      exact (IsLocalization.Away.algebraMap_isUnit r).pow _)
  refine IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofAlgHom a b ?_ ?_)
  · exact IsLocalization.algHom_ext (Submonoid.powers f) (hu _ _)
  · exact IsLocalization.algHom_ext (Submonoid.powers r) (Subsingleton.elim _ _)

/-- Open-immersion criterion with sections over inverse images of points. -/
private lemma open_of_saturated {X Y : Scheme.{0}} (f : X ⟶ Y)
    (h : ∀ x : X, ∃ (U : Scheme) (i : U ⟶ X),
      IsOpenImmersion i ∧ IsOpenImmersion (i ≫ f) ∧
      ∀ z, f z = f x → z ∈ Set.range i) :
    IsOpenImmersion f := by
  apply IsOpenImmersion.of_forall_source_exists
  · intro x y e
    obtain ⟨U,i,_,_,hi⟩ := h x
    obtain ⟨x,rfl⟩ := hi x rfl
    obtain ⟨y,rfl⟩ := hi y e.symm
    exact congrArg i ((i ≫ f).isOpenEmbedding.injective e)
  · intro x
    obtain ⟨U,i,a,b,c⟩ := h x
    exact ⟨U,i,a,c x rfl,b⟩

lemma open_of_sections [Algebra.FinitePresentation A P]
    (hs : ∀ (q : Ideal P) [q.IsPrime], Nonempty (P →ₐ[A] Localization.AtPrime (q.under A)))
    (hu : ∀ f : P, ∀ a b : P →ₐ[A] Localization.Away f, a = b) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A P))) := by
  refine open_of_saturated _ (fun x => ?_)
  change PrimeSpectrum P at x
  obtain ⟨g⟩ := hs x.asIdeal
  obtain ⟨r,hr,g',_⟩ := exists_spread (x.asIdeal.under A).primeCompl g
  let f := algebraMap A P r
  let L := Localization.Away f
  let : IsLocalization.Away r L := away_of_section r g' (hu f)
  refine ⟨_,Spec.map (CommRingCat.ofHom (algebraMap P L)),
    IsOpenImmersion.of_isLocalization f, ?_, fun z hz => ?_⟩
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    exact IsOpenImmersion.of_isLocalization r
  · change z ∈ Set.range (PrimeSpectrum.comap (algebraMap P L))
    rw [PrimeSpectrum.localization_away_comap_range _ f]
    change Spec.map (CommRingCat.ofHom (algebraMap A P)) z ∈ PrimeSpectrum.basicOpen r
    rw [hz]
    exact hr

end Criterion


lemma local_square {p : Ideal A} {q : Ideal B} [p.IsPrime] [q.IsPrime]
    (f : A →ₐ[R] B) (h : p = q.comap f) :
    (Localization.localAlgHom p q f h).comp (alg R A _) =
    (alg R B (Localization.AtPrime q)).comp f :=
  AlgHom.ext (Localization.localRingHom_to_map _ _ _ h)

variable {K : Type} [Field K] [Algebra R K] {G : GS K}
    {x : J R G A} {y : J R G B}

namespace J

lemma Sticky.at_prime [Algebra.Smooth R A]
    (hy : y.Sticky) (f : A →ₐ[R] P)
    {p : Ideal A} {q : Ideal P} [p.IsPrime] [q.IsPrime]
    [Module.IsTorsionFree R (Localization.AtPrime q)]
    (h : p = q.comap f)
    (hx : ((map f x).extend (Localization.AtPrime q)).Fits y) :
    (x.extend (Localization.AtPrime p)).Fits y := by
  have : IsLocalHom (Localization.localAlgHom p q f h) :=
    ⟨(Localization.isLocalHom_localRingHom p q f.toRingHom h).map_nonunit⟩
  apply hy x p (Localization.localAlgHom p q f h)
  change (map ((Localization.localAlgHom p q f h).comp (alg R A _)) x).Fits y
  rw [local_square]
  exact hx

namespace Graph

variable [Algebra.Smooth R A] (H : Graph x y)

lemma section_at (hy : y.Sticky) (q : Ideal H.P) [q.IsPrime] :
    Nonempty (H.P →ₐ[A] Localization.AtPrime (q.under A)) := by
  let := tf_at (R := R) (q.under A)
  let := tf_at (R := R) q
  exact H.section_of_fits (hy.at_prime H.a (q := q) rfl (H.fits_map.map _))

variable [IsNoetherianRing A] [Algebra.FiniteType R B]

lemma open_spec (ht : y.Thin) (hs : y.Sticky) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A H.P))) := by
  refine open_of_sections (H.section_at hs) (fun f => ?_)
  let := tf_localization (R := R) (Submonoid.powers f)
  exact H.ext_of_thin ht

lemma flat (ht : y.Thin) (hs : y.Sticky) : Module.Flat A H.P := by
  have := H.open_spec ht hs
  exact RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat)
      (φ := CommRingCat.ofHom (algebraMap A H.P))).mp inferInstance)

end Graph

variable {C : Type} [CommRing C] [Algebra R C]

open scoped TensorProduct

lemma Related.trans [Algebra.Smooth R B] [IsNoetherianRing B] [Algebra.FiniteType R C]
    [IsFractionRing R K] [G.Separated]
    {z : J R G C}
    {a : A →ₐ[R] P} {b : B →ₐ[R] P} {c : C →ₐ[R] P}
    (h₁ : x.Related y a b) (h₂ : y.Related z b c) (ht : z.Thin) (hs : z.Sticky) :
    x.Related z a c := by
  let H := y.graph x
  let I := y.graph z
  let D := H.P ⊗[B] I.P
  let l : H.P →ₐ[B] D := fst ..
  let r : I.P →ₐ[B] D := snd ..
  let := I.flat ht hs
  let : Module.IsTorsionFree R D := Module.IsTorsionFree.trans H.P
  have h : x.Related z ((l.restrictScalars R).comp H.b) ((r.restrictScalars R).comp I.b) :=
    related_of_agree ((H.agree_section l).trans (I.agree_section r).symm)
  obtain ⟨f, hf, ha⟩ := H.related_iff.mp h₁.symm
  obtain ⟨g, hg, hc⟩ := I.related_iff.mp h₂
  let := b.toRingHom.toAlgebra
  let : IsScalarTower R B P :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext b.commutes).symm
  let u : D →ₐ[B] P := pair (overAlg (A := B) f hf) (overAlg (A := B) g hg)
  have hl : (u.restrictScalars R).comp (l.restrictScalars R) = f :=
    congrArg (fun x => x.restrictScalars R) (show u.comp l = _ from pair_fst ..)
  have hr : (u.restrictScalars R).comp (r.restrictScalars R) = g :=
    congrArg (fun x => x.restrictScalars R) (show u.comp r = _ from pair_snd ..)
  rw [← ha, ← hc, ← hl, ← hr]
  exact h.map (u.restrictScalars R)

end J

omit [Algebra R A] in
lemma prop_sp (Q : MorphismProperty Scheme.{0}) [Q.RespectsIso]
    (f : R →+* A) :
    Q (Sch.spec f).scheme.hom ↔ Q (spMap f) :=
  Sch.prop_model_iff Q (Sch.spec f).model (Sch.specModel f)

lemma smooth_sp : Smooth (sp R A).scheme.hom ↔ Algebra.Smooth R A :=
  (prop_sp @Smooth _).trans
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).trans RingHom.smooth_algebraMap)

lemma prop_spHom (Q : MorphismProperty Scheme.{0}) [Q.RespectsIso]
    (f : A →ₐ[R] B) :
    Q (spHom f).scheme.left ↔ Q (spMap f.toRingHom) := by
  rw [spHom, ← Sch.prop_probe_iff Q,
    show spPt f = (sp R A).map _ (RingHom.ext f.commutes) (Sch.specId _) from rfl,
    Sch.probe_map, Q.cancel_right_of_respectsIso]

namespace J

lemma Graph.openImmersion [Algebra.Smooth R A] [IsNoetherianRing A] [Algebra.FiniteType R B]
    (H : Graph x y) (ht : y.Thin) (hs : y.Sticky) :
    IsOpenImmersion (spHom H.a).scheme.left :=
  (prop_spHom @IsOpenImmersion _).mpr (H.open_spec ht hs)

variable {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}

/-- Relation in point notation: overlap between probes. -/
def PtRelated (x : J R G A) (y : J R G B)
    (a : (sp R A).pt f) (b : (sp R B).pt f) : Prop :=
  ∃ (t : Test x y) (p : (sp R t.ring).pt f),
    (spHom t.a).app _ p = a ∧ (spHom t.b).app _ p = b

lemma ptRelated_iff {a : (sp R A).pt (algebraMap R P)} {b : (sp R B).pt (algebraMap R P)} :
    x.PtRelated y a b ↔ x.Related y (spPt.symm a) (spPt.symm b) := by
  constructor
  · rintro ⟨t,p,rfl,rfl⟩
    exact ⟨t,spPt.symm p,rfl,rfl⟩
  · rintro ⟨t,p,h₁,h₂⟩
    exact ⟨t,spPt p, congrArg spPt h₁, congrArg spPt h₂⟩

variable {a : (sp R A).pt f} {b : (sp R B).pt f}

lemma Graph.ptRelated_iff (H : Graph x y) :
    x.PtRelated y a b ↔ ∃ p, (spHom H.a).app _ p = a ∧ (spHom H.b).app _ p = b := by
  let := f.toAlgebra
  refine (J.ptRelated_iff (P := S)).trans (H.related_iff.trans ?_)
  constructor
  · rintro ⟨p,h₁,h₂⟩
    exact ⟨spPt p, congrArg spPt h₁, congrArg spPt h₂⟩
  · rintro ⟨p,rfl,rfl⟩
    exact ⟨spPt.symm p,rfl,rfl⟩

lemma PtRelated.map (h : x.PtRelated y a b) (i : S →+* T) (hi : i.comp f = g) :
    x.PtRelated y ((sp R A).map i hi a) ((sp R B).map i hi b) := by
  obtain ⟨t,p,rfl,rfl⟩ := h
  exact ⟨t,(sp R t.ring).map i hi p,rfl,rfl⟩

variable [IsFractionRing R K] [G.Separated]

lemma PtRelated.of_map (i : S →+* T) (hi : i.comp f = g) (hinj : Function.Injective i)
    (h : x.PtRelated y ((sp R A).map i hi a) ((sp R B).map i hi b)) :
    x.PtRelated y a b := by
  let := f.toAlgebra
  let := g.toAlgebra
  let j : S →ₐ[R] T := { i with commutes' := RingHom.congr_fun hi }
  exact (ptRelated_iff (P := S)).mpr (Related.of_map j hinj ((ptRelated_iff (P := T)).mp h))

lemma domain [Algebra.Smooth R A] [IsNoetherianRing A] [Algebra.FiniteType R B]
    (ht : y.Thin) (hs : y.Sticky) :
    Sch.DefinesOpen (X := sp R A) (fun a => ∃ b, x.PtRelated y a b) := by
  let H := x.graph y
  have := H.openImmersion ht hs
  refine ⟨(spHom H.a).scheme.left.opensRange, ?_⟩
  intro S _ f a
  refine Iff.trans ?_ ((spHom H.a).range_app_of_open a)
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨p,rfl,_⟩ := H.ptRelated_iff.mp h
    exact ⟨p,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,H.ptRelated_iff.mpr ⟨p,rfl,rfl⟩⟩

end J

section Generic
variable [IsFractionRing R K]

lemma tf_generic (k : K →+* A) (hk : k.comp (algebraMap R K) = algebraMap R A) :
    Module.IsTorsionFree R A := by
  constructor
  intro r hr a b h
  dsimp only at h
  rw [Algebra.smul_def, Algebra.smul_def, ← hk] at h
  exact (generic_unit k (isRegular_iff_mem_nonZeroDivisors.mp hr)).mul_right_inj.mp h

lemma J.ptRelated_generic {S : Type} [CommRing S] {k : K →+* S}
    {a : (sp R A).pt (k.comp (algebraMap R K))}
    {b : (sp R B).pt (k.comp (algebraMap R K))} :
    x.PtRelated y a b ↔ x.hom.app k a = y.hom.app k b := by
  let := (k.comp (algebraMap R K)).toAlgebra
  let := tf_generic (R := R) k rfl
  refine (J.ptRelated_iff (P := S)).trans ?_
  constructor
  · intro h
    exact congrArg (eval (R := R) k (.id S) rfl) h.agree
  · intro h
    exact related_of_agree ((eval_self k rfl).injective h)

end Generic

variable [IsNoetherianRing R]

instance Patch.noeth (i : Patch R G) : IsNoetherianRing i.A := Algebra.FiniteType.isNoetherianRing R _

variable {ι : Type} (p : ι → Patch R G) [IsFractionRing R K] [G.Separated]

/-- Gluing data from a family of patches. -/
def atlasRel : Sch.AtlasRel (fun i => (p i).sch) where
  rel {i j _} _ {_} := (p i).pt.PtRelated (p j).pt
  same := by
    intro i S _ f a b
    let := f.toAlgebra
    refine (J.ptRelated_iff (P := S)).trans ⟨fun h => spPt.symm.injective (h.eq (p i).thin), ?_⟩
    rintro rfl
    exact .refl _ _
  symm := by
    intro i j S _ f a b h
    let := f.toAlgebra
    exact (J.ptRelated_iff (P := S)).mpr ((J.ptRelated_iff (P := S)).mp h).symm
  trans := by
    intro i j k S _ f a b c h h'
    let := f.toAlgebra
    exact (J.ptRelated_iff (P := S)).mpr (((J.ptRelated_iff (P := S)).mp h).trans
      ((J.ptRelated_iff (P := S)).mp h') (p k).thin (p k).sticky)
  map h f hf := h.map f hf
  domain _ j := J.domain (p j).thin (p j).sticky

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
