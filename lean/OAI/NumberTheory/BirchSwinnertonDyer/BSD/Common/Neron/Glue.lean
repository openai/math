module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.GraphOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadGroup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Gluing patches

We glue to get a smooth separated scheme. Under a covering condition on
the patches, this represents the generic-point functor on smooth schemes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open CategoryTheory AlgebraicGeometry

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {G : GS K} {M X Y : Sch R}

/-- Generic fibre. -/
abbrev gen (X : Sch R) (K : Type) [Field K] [Algebra R K] :=
  X.bc (algebraMap R K)

/-- Generic map induced by a morphism. -/
abbrev overGen {Z : Sch K} (g : gen M K ⟶ Z) (f : X ⟶ M) : gen X K ⟶ Z :=
  f.bc (algebraMap R K) ≫ g

lemma overGen_comp {Z : Sch K} (g : gen M K ⟶ Z) (f : X ⟶ M) (i : Y ⟶ X) :
    overGen g (i ≫ f) = i.bc _ ≫ overGen g f := rfl

/-- Scheme properties for having uniqueness in the mapping property. -/
structure Good (G : GS K) (g : gen M K ⟶ G.space) : Prop where
  sep : IsSeparated M.scheme.hom
  inj : ∀ {S} [CommRing S] (k : K →+* S), Function.Injective (g.app k)

section Glue

lemma sep_of_inj [IsNoetherianRing R] [LocallyOfFiniteType M.scheme.hom]
    (h : ∀ {S T} [CommRing S] [CommRing T] [IsLocalRing S] (f : R →+* S)
      (i : S →+* T), Function.Injective i → Function.Injective (M.map i (rfl : i.comp f = _))) :
    IsSeparated M.scheme.hom := by
  have := LocallyOfFiniteType.isLocallyNoetherian M.scheme.hom
  have := QuasiSeparated.of_quasiSeparatedSpace M.scheme.hom
  refine IsSeparated.of_valuativeCriterion _ (fun d => ⟨fun a b => CommSq.LiftStruct.ext ?_⟩)
  obtain ⟨f,x,hx⟩ := Sch.exists_probe a.l
  have : b.l ≫ M.scheme.hom = spMap f :=
    b.fac_right.trans (a.fac_right.symm.trans (hx ▸ Sch.probe_over x))
  obtain ⟨y,hy⟩ := Sch.exists_probe_of_over _ this
  rw [← hx, ← hy]
  congr 1
  apply h f (algebraMap d.R d.K) (IsFractionRing.injective ..)
  apply M.probe_injective
  rw [Sch.probe_map, Sch.probe_map, hx, hy]
  exact a.fac_left.trans b.fac_left.symm

variable [IsNoetherianRing R] [IsFractionRing R K] [G.Separated]

lemma exists_good {ι : Type} (p : ι → Patch R G) :
    ∃ (M : Sch R) (g : gen M K ⟶ G.space) (u : ∀ i, (p i).sch ⟶ M),
      Smooth M.scheme.hom ∧ Good G g ∧ Sch.IsCover u ∧ ∀ i, overGen g (u i) = (p i).pt.hom := by
  obtain ⟨M,u,hc,hr⟩ := (atlasRel p).exists_glue
  change ∀ {i j S} [CommRing S] {a : R →+* S} {x y},
    (p i).pt.PtRelated (p j).pt (f := a) x y ↔ (u i).app a x = (u j).app a y at hr
  have hs : Smooth M.scheme.hom := by
    refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) hc.cover).mpr (fun i => ?_)
    change Smooth ((u i).scheme.left ≫ _)
    rw [Over.w]
    exact smooth_sp.mpr (p i).smooth
  have ht : IsSeparated M.scheme.hom := by
    apply sep_of_inj
    intro S T _ _ _ f h hinj x y he
    obtain ⟨i,x,rfl⟩ := hc.exists_lift x
    obtain ⟨j,y,rfl⟩ := hc.exists_lift y
    rw [← (u i).naturality, ← (u j).naturality] at he
    exact hr.mp (J.PtRelated.of_map h rfl hinj (hr.mpr he))
  let hc' := hc.bc (algebraMap R K)
  obtain ⟨g,hg⟩ := hc'.exists_glue (fun i => (p i).pt.hom)
    (by intro i j S _ k x y h; exact J.ptRelated_generic.mp (hr.mpr h))
  refine ⟨M,g,u,hs,⟨ht,?_⟩,hc,hg⟩
  suffices hl : ∀ {S} [CommRing S] [IsLocalRing S] (k : K →+* S), Function.Injective (g.app k) by
    intro S _ k x y h
    apply Sch.pt_ext_local
    intro T _ _ i
    exact hl _ (by rw [g.naturality, g.naturality, h])
  intro S _ _ k x y h
  obtain ⟨i,x,rfl⟩ := hc'.exists_lift x
  obtain ⟨j,y,rfl⟩ := hc'.exists_lift y
  refine hr.mp ((J.ptRelated_generic (k := k)).mpr ?_)
  rw [← hg, ← hg]
  exact h

end Glue

lemma aff_cover (X : Sch R) : Sch.IsCover (fun c : X.AffChart => c.hom) := by
  refine ⟨fun _ => inferInstance, fun p => ?_⟩
  obtain ⟨c,h⟩ := X.exists_affChart p
  exact ⟨c,c.range_hom.symm ▸ (show p ∈ (c.opens : Set _) from h)⟩

lemma qc_patch {ι : Type} [Finite ι] {p : ι → Patch R G} {u : ∀ i, (p i).sch ⟶ M}
    (hc : Sch.IsCover u) : QuasiCompact M.scheme.hom := by
  have : Finite hc.cover.I₀ := ‹Finite ι›
  have (i : hc.cover.I₀) : CompactSpace (hc.cover.X i) := by
    change CompactSpace (p i).sch.scheme.left
    rw [← quasiCompact_iff_compactSpace (f := (p i).sch.scheme.hom)]
    refine (prop_sp @QuasiCompact _).mpr ?_
    change QuasiCompact (Spec.map _)
    infer_instance
  rw [quasiCompact_iff_compactSpace]
  exact hc.cover.compactSpace

variable {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

namespace J

/-- Image of a point. -/
def ofPt (G : GS K) (g : gen M K ⟶ G.space) (x : M.pt (algebraMap R A)) : J R G A :=
  ⟨overGen g (M.ofPt x)⟩

variable {g : gen M K ⟶ G.space}

lemma eval_ofPt (x : M.pt (algebraMap R A)) {S : Type} [CommRing S]
    (k : K →+* S) (f : A →+* S) (h : f.comp (algebraMap R A) = k.comp (algebraMap R K)) :
    eval k f h (ofPt G g x) = g.app k (M.map f h x) := rfl

lemma map_ofPt (x : M.pt (algebraMap R A)) (f : A →ₐ[R] B) :
    map f (ofPt G g x) = ofPt G g (M.map _ (RingHom.ext f.commutes) x) :=
  congrArg (fun u : sp R B ⟶ M => (⟨overGen g u⟩ : J R G B))
    (Sch.specMap_ofPt M x _ (RingHom.ext f.commutes))

lemma ofPt_injective [IsFractionRing R K] [Module.IsTorsionFree R A]
    (h : Good G g) : Function.Injective (ofPt (A := A) G g) := by
  intro x y he
  have := h.sep
  refine M.maps_ext (fun _ : Unit => _) (fun _ => FF.base_sq (R := R) (K := K))
    (fun _ _ h => toFF_injective (h ())) ?_
  intro _
  exact h.inj _ (congrArg J.val he)

end J

variable {g : gen M K ⟶ G.space}

section
variable [IsFractionRing R K]

lemma Good.injective [Smooth X.scheme.hom] (h : Good G g) :
    Function.Injective (overGen g (X := X)) := by
  intro f i e
  refine (aff_cover X).hom_ext (fun c => ?_)
  let := c.a.toAlgebra
  let : Algebra.Smooth R c.S := c.smooth
  let E := M.ofPtEquiv (algebraMap R c.S)
  suffices ∀ u v : sp R c.S ⟶ M, overGen g u = overGen g v → u = v from
    this _ _ (congrArg (fun z => c.hom.bc _ ≫ z) e)
  intro u v
  obtain ⟨u,rfl⟩ := E.surjective u
  obtain ⟨v,rfl⟩ := E.surjective v
  exact fun he => congrArg E (J.ofPt_injective h (congrArg J.mk he))

lemma smooth_open (i : Y ⟶ X) [IsOpenImmersion i.scheme.left]
    [Smooth X.scheme.hom] : Smooth Y.scheme.hom := by
  rw [← Over.w i.scheme]
  infer_instance

lemma Good.glue [Smooth X.scheme.hom] (h : Good G g) (x : gen X K ⟶ G.space)
    {ι : Type*} {W : ι → Sch R} {u : ∀ i, W i ⟶ X} (hc : Sch.IsCover u)
    (hl : ∀ i, ∃ f, overGen g f = (u i).bc _ ≫ x) :
    ∃ f, overGen g f = x := by
  choose f hf using hl
  have := hc.openImmersion
  have he i j : Sch.fiberFst (u i) (u j) ≫ f i = Sch.fiberSnd (u i) (u j) ≫ f j := by
    have sq := Sch.fiberSquare (u i) (u j)
    have : IsOpenImmersion (Sch.fiberFst (u i) (u j)).scheme.left :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.scheme.flip (hc.openImmersion j)
    have := smooth_open (u i)
    have := smooth_open (Sch.fiberFst (u i) (u j))
    apply h.injective
    rw [overGen_comp, overGen_comp, hf, hf]
    exact Sch.hom_ext fun _ z => congrArg (x.app _) z.property
  obtain ⟨l,hl⟩ := hc.exists_glue f (by
    intro i j S _ a w z hw
    exact congrArg (fun t => t.app a ⟨(w,z),hw⟩) (he i j))
  refine ⟨l,(hc.bc _).hom_ext (fun i => ?_)⟩
  exact (congrArg (overGen g) (hl i)).trans (hf i)

section Covering

variable {ι : Type} {p : ι → Patch R G}

omit [IsFractionRing R K] in
lemma Covering.graph_cover [IsNoetherianRing A] [Algebra.Smooth R A]
    (hp : Covering p) (x : J R G A) (H : ∀ i, J.Graph x (p i).pt) :
    Sch.IsCover (fun i => spHom (H i).a) := by
  refine Sch.IsCover.of_field (fun i => (H i).openImmersion (p i).thin (p i).sticky) ?_
  intro L _ f q
  let := f.toAlgebra
  let t : A →ₐ[R] L := spPt.symm q
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal (RingHom.ker t) (RingHom.ker_isPrime t).ne_top
  obtain ⟨i,hi⟩ := hp x m
  have := tf_at (R := R) m
  obtain ⟨s⟩ := (H i).section_of_fits hi
  have unit (r : m.primeCompl) : IsUnit (t r) :=
    isUnit_iff_ne_zero.mpr (fun h => r.property (le (RingHom.mem_ker.mpr h)))
  let j : Localization.AtPrime m →ₐ[R] L := IsLocalization.liftAlgHom unit
  let z := j.comp (s.restrictScalars R)
  have hz : z.comp (H i).a = t := by
    ext r
    change j (s (algebraMap A _ r)) = _
    rw [s.commutes]
    exact IsLocalization.lift_eq _ r
  exact ⟨i,spPt z,congrArg spPt hz⟩

variable [IsNoetherianRing R] [G.Separated]

lemma Covering.lift_affine (hp : Covering p) (h : Good G g)
    (u : ∀ i, (p i).sch ⟶ M) (hu : ∀ i, overGen g (u i) = (p i).pt.hom)
    [Algebra.Smooth R A] (x : J R G A) :
    ∃ f : sp R A ⟶ M, overGen g f = x.hom := by
  let H i := x.graph (p i).pt
  have : Smooth (sp R A).scheme.hom := smooth_sp.mpr inferInstance
  have := Algebra.FiniteType.isNoetherianRing R A
  refine h.glue _ (hp.graph_cover x H) (fun i => ⟨spHom (H i).b ≫ u i, ?_⟩)
  rw [overGen_comp, hu]
  exact congrArg J.hom (H i).agree.symm

end Covering

/-- Representing generic-fibre points on smooth schemes. -/
def Rep (G : GS K) (g : gen M K ⟶ G.space) : Prop :=
  ∀ (X : Sch R) [Smooth X.scheme.hom], Function.Bijective (overGen g (X := X))

lemma Covering.rep [IsNoetherianRing R] [G.Separated]
    {ι : Type} {p : ι → Patch R G} (hp : Covering p) (h : Good G g)
    (u : ∀ i, (p i).sch ⟶ M) (hu : ∀ i, overGen g (u i) = (p i).pt.hom) : Rep G g := by
  intro X _
  refine ⟨h.injective, fun x => h.glue _ (aff_cover X) (fun c => ?_)⟩
  let := c.a.toAlgebra
  have : Algebra.Smooth R c.S := c.smooth
  exact hp.lift_affine h u hu (A := c.S) ⟨_⟩

omit [IsFractionRing R K] in
lemma Rep.ofPt_bijective [Algebra.Smooth R A] (h : Rep G g) :
    Function.Bijective (J.ofPt (A := A) G g) := by
  have : Smooth (sp R A).scheme.hom := smooth_sp.mpr inferInstance
  constructor
  · intro x y he
    exact (M.ofPtEquiv _).injective ((h (sp R A)).injective (congrArg J.hom he))
  · rintro ⟨x⟩
    obtain ⟨f,rfl⟩ := (h (sp R A)).surjective x
    obtain ⟨p,rfl⟩ := (M.ofPtEquiv _).surjective f
    exact ⟨p,rfl⟩

lemma Rep.iso [Algebra.Smooth R K] [G.IsSmooth] (h : Rep G g) (hs : Good G g) : IsIso g := by
  have lift (c : G.space.AffChart) : ∃ f, f ≫ g = c.hom := by
    let := (c.a.comp (algebraMap R K)).toAlgebra
    have s : (algebraMap R K).Smooth := RingHom.smooth_algebraMap.mpr inferInstance
    have : Algebra.Smooth R c.S := s.comp c.smooth
    obtain ⟨x,hx⟩ := (J.eval_self (R := R) (G := G) c.a rfl).surjective c.pt
    obtain ⟨y,rfl⟩ := h.ofPt_bijective.surjective x
    rw [J.eval_ofPt] at hx
    exact ⟨(gen M K).ofPt _, (Sch.ofPt_comp g _).trans (congrArg _ hx)⟩
  choose f hf using lift
  let hc := aff_cover G.space
  obtain ⟨i,hi⟩ := hc.exists_glue f (by
    intro a b S _ k x y e
    apply hs.inj
    change (f a ≫ g).app k x = (f b ≫ g).app k y
    rw [hf,hf,e])
  have e : i ≫ g = 𝟙 _ := hc.hom_ext (fun c => by rw [← Category.assoc, hi, hf, Category.comp_id])
  refine ⟨i, Sch.hom_ext (fun k x => hs.inj k ?_), e⟩
  exact congrArg (fun z => z.app k (g.app k x)) e

end

lemma smooth_prod (X Y : Sch R) [Smooth X.scheme.hom] [Smooth Y.scheme.hom] :
    Smooth (X.prod Y).scheme.hom := by
  refine (Sch.prop_model_iff @Smooth (X.prod Y).model (Sch.prodModel X.model Y.model)).mpr ?_
  change Smooth (Limits.pullback.fst X.scheme.hom Y.scheme.hom ≫ _)
  infer_instance

namespace Rep

variable (h : Rep G g)

include h

lemma bc_bijective [Smooth X.scheme.hom] [IsIso g] :
    Function.Bijective (fun f : X ⟶ M => f.bc (algebraMap R K)) := by
  constructor
  · intro f i he
    exact (h X).injective (congrArg (· ≫ g) he)
  · intro i
    obtain ⟨f,hf⟩ := (h X).surjective (i ≫ g)
    exact ⟨f,(cancel_mono g).mp hf⟩

lemma test [Smooth X.scheme.hom] [IsIso g] {S : Type} [CommRing S] {a : R →+* S}
    (x : X.pt a) (f₁ f₂ : X ⟶ M)
    (he : ∀ {T} [CommRing T] (k : K →+* T) (y : X.pt (k.comp (algebraMap R K))),
      f₁.app _ y = f₂.app _ y) :
    f₁.app _ x = f₂.app _ x := by
  rw [h.bc_bijective.injective (Sch.hom_ext (fun k y => he k y))]

variable [Smooth M.scheme.hom] [IsIso g]

open Sch

private lemma valid_of_bc (L : M.GroupLaw) (hv : (L.bc (algebraMap R K)).Valid) : L.Valid := by
  have := smooth_prod M M
  have := smooth_prod (M.prod M) M
  let z : M ⟶ M :=
    (⟨fun _ _ => (),fun _ _ _ => rfl⟩ : M ⟶ Sch.trivial R) ≫ L.zero
  let a := prodFst M M
  let b := prodSnd M M
  let p := prodFst (M.prod M) M
  let q := prodSnd (M.prod M) M
  constructor
  · intro _ _ _ x
    exact h.test x (prodLift z (𝟙 M) ≫ L.add) (𝟙 M) (fun _ w => hv.unit w)
  · intro _ _ _ x
    exact h.test x (prodLift L.neg (𝟙 M) ≫ L.add) z (fun _ w => hv.inverse w)
  · intro _ _ _ x y
    exact h.test (X := M.prod M) (x,y) L.add (prodLift b a ≫ L.add)
      (fun _ w => hv.comm w.1 w.2)
  · intro _ _ _ x y t
    exact h.test (X := (M.prod M).prod M) ((x,y),t)
      (prodLift (p ≫ L.add) q ≫ L.add)
      (prodLift (p ≫ a) (prodLift (p ≫ b) q ≫ L.add) ≫ L.add)
      (fun _ w => hv.assoc w.1.1 w.1.2 w.2)

private lemma lift_law (N : (gen M K).GroupLaw) (hv : N.Valid) :
    ∃ L : M.GroupLaw, L.Valid ∧ L.bc (algebraMap R K) = N := by
  have := smooth_prod M M
  have : Smooth (Sch.trivial R).scheme.hom :=
    (Sch.prop_model_iff @Smooth (Sch.trivial R).model (Sch.trivialModel R)).mpr
      (by change Smooth (𝟙 _); infer_instance)
  obtain ⟨a,b,c⟩ := N
  obtain ⟨a,rfl⟩ := (h.bc_bijective (X := Sch.trivial R)).surjective a
  obtain ⟨b,rfl⟩ := (h.bc_bijective (X := M.prod M)).surjective b
  obtain ⟨c,rfl⟩ := (h.bc_bijective (X := M)).surjective c
  exact ⟨⟨a,b,c⟩,h.valid_of_bc _ hv,rfl⟩

private lemma lift_group :
    ∃ (L : M.GroupLaw) (hv : L.Valid)
      (u : hv.toGS.bc (algebraMap R K) ⟶ G), u.space = g := by
  let C := GroupLaw.canonical G
  let e := asIso g
  obtain ⟨L,hv,hL⟩ := h.lift_law (C.transport e) ((GroupLaw.valid_canonical G).transport e)
  refine ⟨L,hv,GS.homOfAdd g ?_,rfl⟩
  intro S _ k x y
  change g.app k ((L.bc (algebraMap R K)).plus x y) = _
  rw [hL]
  exact C.transport_plus e x y

end Rep

lemma good_of_iso [IsIso g] [h : IsSeparated M.scheme.hom] : Good G g :=
  ⟨h,fun k => ((Sch.isIso_iff_app _).mp ‹IsIso g› k).injective⟩

lemma iso_space_iff {X Y : GS R} (f : X ⟶ Y) : IsIso f.space ↔ IsIso f :=
  (Sch.isIso_iff_app _).trans (GS.isIso_iff_app _).symm

/-- Mapping property for a given model from a covering by patches on which
the generic map has lifts. -/
theorem Covering.isNeron [IsNoetherianRing R] [IsFractionRing R K] [G.Separated]
    {ι : Type} {p : ι → Patch R G} (hp : Covering p)
    (M : GroupModel R G) [hs : M.scheme.IsSmooth] [ht : M.scheme.Separated]
    [hi : IsIso M.generic] (u : ∀ i, (p i).sch ⟶ M.scheme.space)
    (hu : ∀ i, overGen M.generic.space (u i) = (p i).pt.hom) :
    M.IsNeron := by
  have : IsIso M.generic.space := (iso_space_iff _).mpr hi
  have : IsSeparated M.scheme.space.scheme.hom := inferInstanceAs (IsSeparated M.scheme.scheme.hom)
  have h := hp.rep good_of_iso u hu
  refine ⟨hs,ht,hi,?_⟩
  rintro X ⟨m,hm⟩
  have : Smooth X.scheme.hom := (Sch.prop_model_iff @Smooth m X.model).mp hm
  exact h.bc_bijective

/-- Patch existence criterion for Néron models. -/
theorem Covering.exists_neron [IsNoetherianRing R] [IsFractionRing R K]
    [Algebra.Smooth R K] [G.Separated] [G.IsSmooth]
    {ι : Type} {p : ι → Patch R G} (hp : Covering p) :
    ∃ M : GroupModel R G, M.IsNeron ∧ (Finite ι → M.scheme.FiniteType) ∧
      ∃ u : ∀ i, (p i).sch ⟶ M.scheme.space,
        Sch.IsCover u ∧ ∀ i, overGen M.generic.space (u i) = (p i).pt.hom := by
  obtain ⟨M,g,u,hs,hg,hc,hu⟩ := exists_good p
  have h := hp.rep hg u hu
  have hi := h.iso hg
  obtain ⟨L,hv,g',he⟩ := h.lift_group
  let D : GroupModel R G := ⟨hv.toGS,g'⟩
  change (D.generic.space : gen M K ⟶ G.space) = g at he
  have : IsIso D.generic.space := he.symm ▸ hi
  have : IsIso D.generic := (iso_space_iff _).mp this
  have : D.scheme.IsSmooth := ⟨M.model,hs⟩
  have : D.scheme.Separated := ⟨M.model,hg.sep⟩
  have hu' (i : ι) : overGen D.generic.space (u i) = (p i).pt.hom :=
    (congrArg (fun f => overGen f (u i)) he).trans (hu i)
  refine ⟨D,hp.isNeron D u hu',?_,u,hc,hu'⟩
  intro _
  exact ⟨M.model,inferInstanceAs (LocallyOfFiniteType M.scheme.hom),qc_patch hc⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
