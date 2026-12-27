module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GroupModel.Lifting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread

/-!
# Charts of models

Relating open immersions of a model to probes.
Also an auxiliary spreading-out lemma for lifting a probe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {G : GS K}

namespace Neron

/-- Like `Sch.AffChart`, using algebra instances. -/
structure Chart (X : Sch R) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra R A]
  hom : sp R A ⟶ X
  openImmersion : IsOpenImmersion hom.scheme.left

attribute [instance] Chart.ring Chart.algebra Chart.openImmersion

namespace Chart

variable {X : Sch R}

def ofAff (c : X.AffChart) : Chart X where
  A := c.S
  algebra := c.a.toAlgebra
  hom := c.hom
  openImmersion := inferInstanceAs (IsOpenImmersion c.hom.scheme.left)

lemma smooth (c : Chart X) [Smooth X.scheme.hom] : Algebra.Smooth R c.A :=
  smooth_sp.mp (smooth_open c.hom)

variable (c : Chart X)

lemma comp_open {Y : Sch R} (f : Y ⟶ sp R c.A) [IsOpenImmersion f.scheme.left] :
    IsOpenImmersion (f ≫ c.hom).scheme.left := by
  rw [Sch.scheme_comp, Over.comp_left]
  infer_instance

def away (r : c.A) : Chart X where
  A := Localization.Away r
  hom := spHom (alg R c.A (Localization.Away r)) ≫ c.hom
  openImmersion := by
    have : IsOpenImmersion (spHom (alg R c.A (Localization.Away r))).scheme.left :=
      (prop_spHom @IsOpenImmersion _).mpr (IsOpenImmersion.of_isLocalization r)
    exact c.comp_open _

/-- Refining charts to seek a condition on an atlas.
A condition which can be achieved always locally by shrinking a chart can
be achieved on a whole (small) atlas. -/
lemma exists_cover_of_away (P : Chart X → Prop)
    (h : ∀ (c : Chart X) (q : Ideal c.A) [q.IsPrime], ∃ r ∉ q, P (c.away r)) :
    ∃ (ι : Type) (U : ι → Chart X), Sch.IsCover (fun i => (U i).hom) ∧ ∀ i, P (U i) := by
  have key (p : X.scheme.left) : ∃ c : Chart X, P c ∧ p ∈ Set.range c.hom.scheme.left := by
    obtain ⟨k,_,f,x,rfl⟩ := Sch.exists_support_field p
    obtain ⟨a,y,e⟩ := (aff_cover X).exists_lift x
    let c := ofAff a
    change (sp R c.A).pt f at y
    change c.hom.app f y = x at e
    have := RingHom.ker_isPrime y.val
    obtain ⟨r,hr,hP⟩ := h c (RingHom.ker y.val)
    have unit : IsUnit (y.val r) := isUnit_iff_ne_zero.mpr hr
    let z : Localization.Away r →+* k := IsLocalization.Away.lift r unit
    have hz : z.comp (algebraMap c.A _) = y.val :=
      RingHom.ext (IsLocalization.Away.lift_eq r unit)
    have hov : z.comp (algebraMap R _) = f := by
      rw [IsScalarTower.algebraMap_eq R c.A, ← RingHom.comp_assoc, hz, y.property]
    have : (c.away r).hom.app f ⟨z,hov⟩ = x :=
      (congrArg (c.hom.app f) (Subtype.ext hz)).trans e
    refine ⟨_,hP,?_⟩
    rw [← this, Sch.support_app]
    exact ⟨_,rfl⟩
  choose U hU hcov using key
  exact ⟨_,U,⟨fun _ => inferInstance, fun p => ⟨p,hcov p⟩⟩,hU⟩

end Chart
end Neron

open Neron

namespace GroupModel

variable {M : GroupModel R G}

abbrev genHom (M : GroupModel R G) : gen M.scheme.space K ⟶ G.space :=
  M.generic.space

lemma IsNeron.good (h : M.IsNeron) : Good G M.genHom :=
  letI := (iso_space_iff _).mpr h.iso
  letI := h.separated
  letI : IsSeparated M.scheme.space.scheme.hom :=
    inferInstanceAs (IsSeparated M.scheme.scheme.hom)
  good_of_iso

lemma IsNeron.rep (h : M.IsNeron) : Rep G M.genHom := by
  intro X _
  exact h.ump_scheme X ⟨X.model,inferInstanceAs (Smooth X.scheme.hom)⟩

variable (M)

/-- Probe of an open affine chart of a model. -/
def probe (c : Chart M.scheme.space) : J R G c.A :=
  ⟨overGen M.genHom c.hom⟩

lemma probe_away (c : Chart M.scheme.space) (r : c.A) :
    M.probe (c.away r) = (M.probe c).extend (Localization.Away r) := rfl

variable {M}

variable {S : Type} [CommRing S] [Algebra R S]

lemma probe_map (c : Chart M.scheme.space) (f : c.A →ₐ[R] S) :
    J.map f (M.probe c) = J.ofPt G M.genHom (c.hom.app _ (spPt f)) :=
  congrArg (fun i => (⟨overGen M.genHom i⟩ : J R G S))
    (Sch.ofPt_comp c.hom (spPt f))

variable (c : Chart M.scheme.space)

lemma fits_of_mem {x : M.scheme.space.pt (algebraMap R S)}
    (hx : x ∈ Set.range (c.hom.app (algebraMap R S))) :
    (J.ofPt G M.genHom x).Fits (M.probe c) := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨spPt.symm y,probe_map ..⟩

variable [IsFractionRing R K]

lemma fits_iff [Module.IsTorsionFree R S] (h : Good G M.genHom)
    (x : M.scheme.space.pt (algebraMap R S)) :
    (J.ofPt G M.genHom x).Fits (M.probe c) ↔ x ∈ Set.range (c.hom.app (algebraMap R S)) := by
  refine ⟨?_,fits_of_mem c⟩
  rintro ⟨f,e⟩
  rw [probe_map] at e
  exact ⟨_,J.ofPt_injective h e⟩

lemma thin (h : Good G M.genHom) : (M.probe c).Thin := by
  intro T _ _ _ f g e
  rw [probe_map,probe_map] at e
  exact spPt.injective (c.hom.app_injective_of_mono _ (J.ofPt_injective h e))

lemma fits_of_map [IsLocalRing S] {T : Type} [CommRing T] [Algebra R T] [IsLocalRing T]
    [Module.IsTorsionFree R T] (h : Good G M.genHom)
    (f : S →ₐ[R] T) [hf : IsLocalHom f]
    {x : M.scheme.space.pt (algebraMap R S)}
    (hx : (J.map f (J.ofPt G M.genHom x)).Fits (M.probe c)) :
    (J.ofPt G M.genHom x).Fits (M.probe c) := by
  let : IsLocalHom f.toRingHom := ⟨hf.map_nonunit⟩
  rw [J.map_ofPt, fits_iff c h, c.hom.range_app_local, Sch.support_map] at hx
  exact fits_of_mem c ((c.hom.range_app_local _).mpr hx)

lemma IsNeron.sticky (h : M.IsNeron) : (M.probe c).Sticky := by
  intro B _ _ _ x q _ T _ _ _ _ g _
  obtain ⟨x,rfl⟩ := h.rep.ofPt_bijective.surjective x
  unfold J.extend
  rw [J.map_ofPt]
  exact fits_of_map c h.good g

omit [IsFractionRing R K] in
lemma IsNeron.chart_smooth (h : M.IsNeron) : Algebra.Smooth R c.A :=
  letI := h.smooth
  letI : Smooth M.scheme.space.scheme.hom := inferInstanceAs (Smooth M.scheme.scheme.hom)
  c.smooth

variable {c}

/-- Each chart of a Néron model gives a patch. -/
def IsNeron.patch (h : M.IsNeron) (c : Chart M.scheme.space) : Patch R G where
  A := c.A
  smooth := h.chart_smooth c
  pt := M.probe c
  thin := thin c h.good
  sticky := h.sticky c

lemma IsNeron.covering (h : M.IsNeron) {ι : Type} {c : ι → Chart M.scheme.space}
    (hc : Sch.IsCover (fun i => (c i).hom)) : Covering (fun i => h.patch (c i)) := by
  intro B _ _ _ x q _
  obtain ⟨x,rfl⟩ := h.rep.ofPt_bijective.surjective x
  unfold J.extend
  rw [J.map_ofPt]
  exact (hc.exists_lift _).imp (fun i => fits_of_mem (c i))

end GroupModel

namespace Neron
namespace J

private lemma exists_stage {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {S : Type} [CommRing S] {a : R →+* S}
    {D : RingNet I S} (b : D.Base a)
    {X Y : Sch R} [LocallyOfFinitePresentation X.scheme.hom] [LocallyOfFiniteType Y.scheme.hom]
    (u : X ⟶ Y) (x : X.pt a)
    (y : ∀ i, Y.pt (b.of i))
    (hy : ∀ i, Y.map _ (b.ι_of i) (y i) = u.app a x)
    (hy' : ∀ {i j} (h : i ≤ j), Y.map _ (b.map_of h) (y i) = y j) :
    ∃ i, y i ∈ Set.range (u.app _) := by
  obtain ⟨i,w,rfl⟩ := b.exists_pt x
  obtain ⟨j,h,e⟩ := b.exists_pt_eq ((u.naturality _ (b.ι_of i) w).symm.trans (hy i).symm)
  exact ⟨j,_,(u.naturality _ (b.map_of h) w).trans (e.trans (hy' h))⟩

lemma exists_away_pt {A : Type} [CommRing A] {f : R →+* A}
    {X Y : Sch R} [LocallyOfFinitePresentation X.scheme.hom] [LocallyOfFiniteType Y.scheme.hom]
    (u : X ⟶ Y) (y : Y.pt f) (M : Submonoid A)
    (hy : Y.map (algebraMap A (Localization M)) rfl y ∈ Set.range (u.app _)) :
    ∃ r ∈ M, Y.map (algebraMap A (Localization.Away r)) rfl y ∈ Set.range (u.app _) := by
  let D := RingNet.locNet (Localization M) M
  let b := RingNet.locBase (Localization M) M
  let b' : D.Base ((algebraMap A (Localization M)).comp f) := {
    of i := (b.of i).comp f
    map_of h := congrArg (·.comp f) (b.map_of h)
    ι_of i := congrArg (·.comp f) (b.ι_of i)
  }
  obtain ⟨x,hx⟩ := hy
  obtain ⟨i,hi⟩ := exists_stage b' u x (fun i => Y.map (b.of i) rfl y)
    (fun i => (Y.map_map _ _ _ _ y).trans ((Y.map_congr (b.ι_of i) y).trans hx.symm))
    (fun h => (Y.map_map _ _ _ _ y).trans (Y.map_congr (b.map_of h) y))
  exact ⟨i.val,i.mem,hi⟩

variable {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsFractionRing R K] {H : GS K}

lemma val_post (u : G ⟶ H) (x : J R G A) :
    val (post u x) = u.app _ (val x) := rfl

lemma in_post_iff_val (u : G ⟶ H) (y : J R H A) :
    y ∈ Set.range (post u) ↔ val y ∈ Set.range (u.app _) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨v,h⟩
    obtain ⟨x,rfl⟩ := val_bijective.surjective v
    exact ⟨x,val_bijective.injective h⟩

variable {T : Type} [CommRing T]

lemma in_post_loc_specialize (u : G ⟶ H) (y : J R H A) (M : Submonoid A)
    (hy : y.extend (Localization M) ∈ Set.range (post u))
    (f : FF R A →+* T)
    (hf : ∀ m : M, IsUnit (f (toFF R A m))) :
    H.map f rfl (val y) ∈ Set.range (u.app _) := by
  obtain ⟨x,hx⟩ := hy
  let k := f.comp (FF.base R K A)
  let l : Localization M →+* T :=
    IsLocalization.lift (g := f.comp (toFF R A).toRingHom) hf
  have hl : l.comp (algebraMap A _) = f.comp (algebraMap A (FF R A)) :=
    IsLocalization.lift_comp (g := f.comp (toFF R A).toRingHom) hf
  have hov : l.comp (algebraMap R _) = k.comp (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R A, ← RingHom.comp_assoc, hl,
      RingHom.comp_assoc, FF.base_sq (K := K)]
    rfl
  refine ⟨eval _ _ hov x, ?_⟩
  change eval _ _ hov (post u x) = _
  rw [hx,extend,eval_map,val,naturality]
  exact congrArg (y.app _) (Subtype.ext hl)

lemma in_post_of_away (u : G ⟶ H) (y : J R H A) (f : A →ₐ[R] B) (s : FF R A)
    (hy : H.map (algebraMap _ (Localization.Away s)) rfl (val y) ∈ Set.range (u.app _))
    (hf : IsUnit (FF.map f s)) :
    map f y ∈ Set.range (post u) := by
  let l : Localization.Away s →+* FF R B :=
    IsLocalization.Away.lift s (g := (FF.map f).toRingHom) hf
  have hl : l.comp (algebraMap _ _) = (FF.map f).toRingHom :=
    RingHom.ext (IsLocalization.Away.lift_eq (S := Localization.Away s) s (g := (FF.map f).toRingHom) hf)
  have hov : l.comp ((algebraMap _ _).comp (FF.base R K A)) = FF.base R K B := by
    rw [← RingHom.comp_assoc,hl,FF.map_base]
  obtain ⟨x,hx⟩ := hy
  rw [in_post_iff_val, ← val_map]
  refine ⟨G.map l hov x, ?_⟩
  rw [u.naturality, hx, H.map_map]
  exact H.map_congr hl _

/-- Spreading a lift of a generic point from a localization. -/
lemma exists_in_post_away [G.IsSmooth] [H.IsSmooth]
    (u : G ⟶ H) (y : J R H A) (M : Submonoid A)
    (hy : y.extend (Localization M) ∈ Set.range (post u)) :
    ∃ r ∈ M, y.extend (Localization.Away r) ∈ Set.range (post u) := by
  have : Smooth G.space.scheme.hom := inferInstanceAs (Smooth G.scheme.hom)
  have : Smooth H.space.scheme.hom := inferInstanceAs (Smooth H.scheme.hom)
  let S := M.map (toFF R A)
  have e := in_post_loc_specialize u y M hy (algebraMap (FF R A) (Localization S))
    (fun m => IsLocalization.map_units (Localization S) (⟨_,m,m.property,rfl⟩ : S))
  obtain ⟨s,hs,h⟩ := exists_away_pt u.space (val y) S e
  obtain ⟨r,hr,rfl⟩ := hs
  refine ⟨r,hr,in_post_of_away u y _ _ h ?_⟩
  rw [FF.map_toFF]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r).map _

end J
end Neron
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
