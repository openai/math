module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Projective embeddings via equations

Characterize `LineBundle.Presents` as closed immersion into projective space.
On proper schemes it suffices that the sections generate and separate
framed points (it suffices to test this over local rings).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory AlgebraicGeometry
variable {R S T ι : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y : Sch R} {f : R →+* S}

namespace Sch
open Limits

lemma factor_mono_scheme {P Q Z : Scheme.{0}} (u : P ⟶ Z) (v : Q ⟶ Z) [Mono v]
    (h : ∀ {S : Type} [CommRing S] (x : Spec (.of S) ⟶ P),
      ∃ y, y ≫ v = x ≫ u) :
    ∃ w, w ≫ v = u := by
  let C := P.affineCover
  have k (i : C.I₀) : ∃ y, y ≫ v = C.f i ≫ u := h (C.f i)
  choose y hy using k
  refine ⟨C.glueMorphisms y (fun i j => by
    rw [← cancel_mono v, Category.assoc, Category.assoc, hy, hy, pullback.condition_assoc]), ?_⟩
  exact C.hom_ext _ _ fun i => by rw [← Category.assoc, C.ι_glueMorphisms, hy]

lemma closed_of_ideal_factor {P : Scheme} (u : P ⟶ Spec (.of S)) [Mono u] (I : Ideal S)
    (h : ∀ {T : Type} [CommRing T] (i : S →+* T), (∃ x, x ≫ u = spMap i) ↔ I ≤ RingHom.ker i) :
    IsClosedImmersion u := by
  let v := spMap (Ideal.Quotient.mk I)
  have : IsClosedImmersion v :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨a,ha⟩ : ∃ a, a ≫ u = v :=
    (h _).mpr Ideal.mk_ker.ge
  obtain ⟨b,hb⟩ : ∃ b, b ≫ v = u := by
    refine factor_mono_scheme u v (fun x => ?_)
    have hi := (h _).mp ⟨x,(spMap_spPreimage _).symm⟩
    exact ⟨spMap (Ideal.Quotient.lift I _ hi), (spMap_comp ..).symm.trans (spMap_spPreimage _)⟩
  have : IsIso b := ⟨a,
    (cancel_mono u).mp (by rw [Category.assoc, ha, hb, Category.id_comp]),
    (cancel_mono v).mp (by rw [Category.assoc, hb, ha, Category.id_comp])⟩
  rw [← hb]
  infer_instance

def NatHom.HasEquations (u : X ⟶ Y) (y : Y.pt f) : Prop :=
  ∃ I : Ideal S, ∀ {T : Type} [CommRing T] {g : R →+* T} (i : S →+* T) (h : i.comp f = g),
    Y.map i h y ∈ Set.range (u.app g) ↔ I ≤ RingHom.ker i

theorem NatHom.closed_of_hasEquations (u : X ⟶ Y) (hm : Mono u)
    {ι : Type*} {c : ι → Y.AffChart} (hc : IsAtlas c) (h : ∀ i, u.HasEquations (c i).pt) :
    IsClosedImmersion u.scheme.left := by
  have := (mono_scheme_iff u).mpr hm
  apply IsZariskiLocalAtTarget.of_openCover hc.cover
  intro i
  obtain ⟨I,hI⟩ := h i
  change IsClosedImmersion (pullback.snd u.scheme.left (Y.probe (c i).pt))
  refine closed_of_ideal_factor _ I (fun k => ?_)
  rw [← hI k rfl, u.mem_range_app, probe_map]
  constructor
  · rintro ⟨q,e⟩
    exact ⟨q ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, ← e, Category.assoc]⟩
  · rintro ⟨p,e⟩
    exact ⟨pullback.lift _ _ e, pullback.lift_snd _ _ e⟩

end Sch

namespace LineBundle

variable {L : LineBundle X}

/-- The sections generate and separate points over local rings.
Equivalently (small family), they give a monomorphism into projective space. -/
structure Separates {ι : Type*} (s : ι → L.Section) : Prop where
  generated : Generated s
  separate {S : Type} [CommRing S] [IsLocalRing S] {f : R →+* S}
    (u v : L.Total f) (h : ∀ i, u.coord (s i) = v.coord (s i)) : u.point = v.point

theorem Separates.point {ι : Type*} {s : ι → L.Section} (h : Separates s)
    (u v : L.Total f) (e : ∀ i, u.coord (s i) = v.coord (s i)) : u.point = v.point :=
  Sch.pt_ext_local fun k => h.separate (L.mapTotal k rfl u) (L.mapTotal k rfl v) fun i => by
    simp [e]

variable {s : ι → L.Section} {E : Set (MvPolynomial ι R)}

theorem Separates.ext (h : Separates s) (u v : L.Total f)
    (e : ∀ i, u.coord (s i) = v.coord (s i)) : u = v :=
  Generated.total_ext h.generated (h.point u v e) e

theorem Generated.exists_total (h : Generated s) (x : X.pt f) (v : ι → S)
    (hv : PS.Point.Coords (h.toPS.app _ x) v) :
    ∃ u : L.Total f, u.point = x ∧ ∀ i, u.coord (s i) = v i := by
  refine ⟨⟨x,hv.frame.map (h.rep x).equiv⟩, rfl, fun i => ?_⟩
  let e := (h.rep x).equiv
  change (hv.frame.map e).coord ((s i).app x) = _
  rw [← (h.rep x).equiv_coord, show (h.rep x).equiv = e from rfl,
    LineMod.Frame.coord_map, hv.frame_coord]

theorem Generated.separates_iff_mono (h : Generated s) : Separates s ↔ Mono h.toPS := by
  rw [Sch.mono_iff_app]
  constructor
  · intro H S _ f x y e
    apply Sch.pt_ext_local
    intro T _ _ k
    have e' : h.toPS.app _ (X.map k rfl x) = h.toPS.app _ (X.map k rfl y) := by
      rw [h.toPS.naturality, h.toPS.naturality, e]
    let u : L.Total (k.comp f) := ⟨X.map k rfl x, Classical.ofNonempty⟩
    obtain ⟨v,ev,hv⟩ := h.exists_total _ _ (e' ▸ h.coords_toPS u)
    exact (H.separate u v fun i => (hv i).symm).trans ev
  · intro H
    refine ⟨h, fun u v e => H _ ((h.coords_toPS u).unique ?_)⟩
    simp_rw [e]
    exact h.coords_toPS v

theorem Presents.ext (h : Presents s E) (u v : L.Total f)
    (e : ∀ i, u.coord (s i) = v.coord (s i)) : u = v :=
  (h.lift _ (Generated.coords h.generated v) (h.vanishes v)).unique (funext e) rfl

theorem Presents.separates (h : Presents s E) : Separates s :=
  ⟨h.generated, fun u v e => congrArg TotalRaw.point (h.ext u v e)⟩

open MvPolynomial hiding X

theorem Generated.mem_range_of_coords (h : Generated s) {y : (PS R ι).pt f} {v : ι → S}
    (hv : PS.Point.Coords y v) :
    y ∈ Set.range (h.toPS.app f) ↔ ∃ u : L.Total f, (fun i => u.coord (s i)) = v := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨u,-,e⟩ := h.exists_total x v hv
    exact ⟨u, funext e⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_, (h.coords_toPS u).unique hv⟩

theorem Presents.mem_range (h : Presents s E) {y : (PS R ι).pt f} {v : ι → S}
    (hv : PS.Point.Coords y v) :
    y ∈ Set.range ((Generated.toPS h.generated).app f) ↔ ∀ p ∈ E, eval₂Hom f v p = 0 := by
  rw [Generated.mem_range_of_coords _ hv]
  constructor
  · rintro ⟨u,rfl⟩
    exact h.vanishes u
  · intro a; exact (h.lift v hv.span a).exists

theorem Presents.hasEquations (h : Presents s E) {y : (PS R ι).pt f} {v : ι → S}
    (hv : PS.Point.Coords y v) :
    (Generated.toPS h.generated).HasEquations y := by
  refine ⟨Ideal.span (eval₂Hom f v '' E), ?_⟩
  intro T _ g k e
  subst g
  rw [h.mem_range (y := (PS R ι).map k rfl y) (hv.map k), Ideal.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_preimage, SetLike.mem_coe, RingHom.mem_ker, map_eval₂Hom]

theorem Presents.closed (h : Presents s E) :
    IsClosedImmersion (Generated.toPS h.generated).scheme.left :=
  Sch.NatHom.closed_of_hasEquations _ ((Generated.separates_iff_mono _).mp h.separates)
    (PS.isAtlas R ι) (fun i => h.hasEquations (PS.taut R i).coords)

def equations (s : ι → L.Section) : Set (MvPolynomial ι R) :=
  {p | ∀ {S : Type} [CommRing S] {f : R →+* S} (u : L.Total f),
    eval₂Hom f (fun i => u.coord (s i)) p = 0}

namespace Generated

variable (h : Generated s) [IsClosedImmersion h.toPS.scheme.left]
include h

/-- Equations locally in the punctured affine cone, over the locus where
one coordinate is invertible. -/
theorem equations_chart (i : ι) :
    ∃ I : Ideal (MvPolynomial ι R),
    ∀ {S : Type} [CommRing S] {f : R →+* S} (y : (PS R ι).pt f) (v : ι → S),
      PS.Point.Coords y v → IsUnit (v i) →
      (y ∈ Set.range (h.toPS.app f) ↔ I ≤ RingHom.ker (eval₂Hom f v)) := by
  let r : MvPolynomial ι R := MvPolynomial.X i
  let A := Localization.Away r
  let a := algebraMap (MvPolynomial ι R) A
  let w : ι → A := fun j => a (MvPolynomial.X j)
  have hu : IsUnit (w i) := IsLocalization.Away.algebraMap_isUnit r
  have hw : Ideal.span (Set.range w) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i,rfl⟩) hu
  obtain ⟨J,hJ⟩ := h.toPS.exists_ideal (f := a.comp C) (PS.Point.mkPts w hw)
  refine ⟨J.comap a, ?_⟩
  intro S _ f y v hv hi
  have hr : IsUnit (eval₂Hom f v r) := by simpa [r]
  let k : A →+* S := IsLocalization.Away.lift r hr
  have hk : k.comp a = eval₂Hom f v := IsLocalization.Away.lift_comp r hr
  have he : k.comp (a.comp C) = f := by rw [← RingHom.comp_assoc, hk, eval₂Hom_comp_C]
  have hy : (PS R ι).map k he (PS.Point.mkPts w hw) = y := by
    apply ((PS.Point.coords_mkPts w hw).map k).unique
    have e : (fun j => k (w j)) = v := funext fun j => by
      simpa [w] using RingHom.congr_fun hk (MvPolynomial.X j)
    rwa [e]
  rw [← hy, hJ, ← hk]
  change J ≤ _ ↔ J.comap a ≤ (RingHom.ker k).comap a
  rw [← Ideal.map_le_iff_le_comap, show (J.comap a).map a = J from
    IsLocalization.map_under (Submonoid.powers r) A J]

variable [Finite ι]

private theorem exists_pi_total {κ : Type} {A : κ → Type} [∀ j, CommRing (A j)]
    {f : ∀ j, R →+* A j} (u : ∀ j, L.Total (f j)) :
    ∃ x : L.Total (RingHom.pi f), ∀ i j, x.coord (s i) j = (u j).coord (s i) := by
  let v : ι → (∀ j, A j) := fun i j => (u j).coord (s i)
  let := Fintype.ofFinite ι
  have hv : Ideal.span (Set.range v) = ⊤ := by
    have a := fun j => h.coords (u j)
    simp only [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at a ⊢
    choose c hc using a
    exact ⟨fun i j => c j i, funext fun j => by simpa [Finset.sum_apply,v] using hc j⟩
  let y : (PS R ι).pt (RingHom.pi f) := PS.Point.mkPts v hv
  have c := PS.Point.coords_mkPts v hv
  have hy : y ∈ Set.range (h.toPS.app _) := by
    apply h.toPS.range_app_joint y (g := f) (Pi.evalRingHom A) (fun j => rfl)
      (fun _ e => funext e)
    exact fun j => ⟨(u j).point, (h.coords_toPS (u j)).unique (c.map _)⟩
  obtain ⟨x,hx⟩ := (h.mem_range_of_coords c).mp hy
  exact ⟨x, fun i j => congrFun (congrFun hx i) j⟩

/-- Clearing denominators: if p vanishes whenever Xi invertible,
then Xi^n p vanishes identically for some n. -/
theorem exists_pow_equations (i : ι) (p : MvPolynomial ι R)
    (hp : ∀ {S : Type} [CommRing S] {f : R →+* S} (u : L.Total f),
      IsUnit (u.coord (s i)) → eval₂Hom f (fun j => u.coord (s j)) p = 0) :
    ∃ n : ℕ, MvPolynomial.X i ^ n * p ∈ equations s := by
  simp only [equations, _root_.Set.mem_ofPred_eq, map_mul, map_pow, eval₂Hom_X']
  by_contra! hn
  choose A inst f u hu using hn
  -- All putative counterexamples coalesce to a single point over the product ring.
  obtain ⟨x,hx⟩ := exists_pi_total h u
  let r := x.coord (s i)
  let k := algebraMap (∀ n, A n) (Localization.Away r)
  have hv := hp (L.mapTotal k rfl x) (by
    rw [mapTotal_coord]
    exact IsLocalization.Away.algebraMap_isUnit r)
  simp only [mapTotal_coord, ← map_eval₂Hom] at hv
  obtain ⟨n,en⟩ := IsLocalization.Away.exists_of_eq r (hv.trans (map_zero k).symm)
  have e := congrArg (Pi.evalRingHom A n) en
  have e' (j : ι) : Pi.evalRingHom A n (x.coord (s j)) = (u n).coord (s j) := hx j n
  simp only [mul_zero, map_zero, map_mul, map_pow, map_eval₂Hom, r, e'] at e
  exact hu n e

private theorem of_equations_unit (i : ι)
    (y : (PS R ι).pt f) (v : ι → S) (hv : PS.Point.Coords y v) (hi : IsUnit (v i))
    (ev : ∀ p ∈ equations s, eval₂Hom f v p = 0) :
    y ∈ Set.range (h.toPS.app f) := by
  obtain ⟨I,hI⟩ := h.equations_chart i
  apply (hI _ _ hv hi).mpr
  intro p hp
  obtain ⟨n,hn⟩ := h.exists_pow_equations i p fun u hu =>
    ((hI _ _ (h.coords_toPS u) hu).mp ⟨_,rfl⟩) hp
  have e := ev _ hn
  rw [map_mul, map_pow, eval₂Hom_X'] at e
  exact (hi.pow n).mul_right_eq_zero.mp e

theorem of_equations (y : (PS R ι).pt f) (v : ι → S) (hv : PS.Point.Coords y v)
    (ev : ∀ p ∈ equations s, eval₂Hom f v p = 0) :
    y ∈ Set.range (h.toPS.app f) := by
  refine h.toPS.range_app_joint y (fun i => algebraMap S (Localization.Away (v i)))
    (fun _ => rfl) ?_ (fun i => h.of_equations_unit i _ _ (hv.map _)
      (IsLocalization.Away.algebraMap_isUnit _) (fun p hp => ?_))
  · intro x e
    refine Module.eq_zero_of_isLocalized_span _ hv.span _
      (fun r => Algebra.linearMap S (Localization.Away r.1)) x ?_
    rintro ⟨_,i,rfl⟩
    exact e i
  · rw [← map_eval₂Hom, ev _ hp, map_zero]

omit [Finite ι] in
theorem separates_of_closed : Separates s :=
  h.separates_iff_mono.mpr ((Sch.mono_scheme_iff _).mp inferInstance)

theorem presents : Presents s (equations s) where
  generated := h
  vanishes u _ hp := hp u
  lift v hv ev := by
    have c := PS.Point.coords_mkPts v hv
    obtain ⟨x,hx⟩ := (h.mem_range_of_coords c).mp (h.of_equations _ _ c ev)
    exact ⟨x,hx, fun y hy => h.separates_of_closed.ext _ _ (congrFun (hy.trans hx.symm))⟩

end Generated

theorem Generated.presents_iff [Finite ι] (h : Generated s) :
    (∃ E, Presents s E) ↔ IsClosedImmersion h.toPS.scheme.left :=
  ⟨fun ⟨_,a⟩ => a.closed, fun _ => ⟨_, h.presents⟩⟩

theorem Separates.closed [Finite ι] [hx : IsProper X.scheme.hom] (h : Separates s) :
    IsClosedImmersion (Generated.toPS h.generated).scheme.left := by
  let a := (Generated.toPS h.generated).scheme
  have : IsProper (a.left ≫ (PS R ι).scheme.hom) := by rw [Over.w]; exact hx
  rw [IsClosedImmersion.iff_isProper_and_mono, Sch.mono_scheme_iff,
    ← Generated.separates_iff_mono]
  exact ⟨IsProper.of_comp a.left (PS R ι).scheme.hom, h⟩

theorem Separates.presents [Finite ι] [IsProper X.scheme.hom] (h : Separates s) :
    Presents s (equations s) := by
  have := h.closed
  exact Generated.presents h.generated

theorem Presents.isProper [Finite ι] (h : Presents s E) :
    IsProper X.scheme.hom := by
  have := h.closed
  rw [← Over.w (Generated.toPS h.generated).scheme]
  infer_instance

section

variable {ι κ : Type*} {s : ι → L.Section}

theorem Generated.of_subset (h : Generated s) (t : κ → L.Section)
    (ht : ∀ i, ∃ j, t j = s i) : Generated t :=
  Generated.of_field t fun x => by
    obtain ⟨i,hi⟩ := h.field x
    obtain ⟨j,e⟩ := ht i
    exact ⟨j, e.symm ▸ hi⟩

theorem Separates.of_subset (h : Separates s) (t : κ → L.Section)
    (ht : ∀ i, ∃ j, t j = s i) : Separates t where
  generated := Generated.of_subset h.generated t ht
  separate u v e := h.separate u v fun i => by
    obtain ⟨j,hj⟩ := ht i
    rw [← hj]
    exact e j

theorem Separates.isVeryAmpleClosed [Finite ι] [IsProper X.scheme.hom]
    (h : Separates s) : L.IsVeryAmpleClosed := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨n, _, _, (h.of_subset (s ∘ e.symm) fun i => ⟨e i, by simp⟩).presents⟩

end

theorem Presents.isVeryAmpleClosed [Finite ι] (h : Presents s E) :
    L.IsVeryAmpleClosed := by
  have := h.isProper
  exact h.separates.isVeryAmpleClosed

theorem Generated.isVeryAmpleClosed [Finite ι] (h : Generated s)
    (hc : IsClosedImmersion h.toPS.scheme.left) : L.IsVeryAmpleClosed :=
  h.presents.isVeryAmpleClosed

theorem IsVeryAmpleClosed.isProper (h : L.IsVeryAmpleClosed) : IsProper X.scheme.hom := by
  obtain ⟨_,_,_,a⟩ := h
  exact a.isProper

theorem IsVeryAmpleClosed.exists_separates (h : L.IsVeryAmpleClosed) :
    ∃ (n : ℕ) (s : Fin n → L.Section), Separates s := by
  obtain ⟨n,s,_,a⟩ := h
  exact ⟨n,s,a.separates⟩

theorem IsVeryAmpleClosed.separates (h : L.IsVeryAmpleClosed) : Separates (L := L) id := by
  obtain ⟨_,_,a⟩ := h.exists_separates
  exact a.of_subset id fun _ => ⟨_,rfl⟩

end LineBundle

theorem PS.isVeryAmpleClosed (R : Type) [CommRing R] (ι : Type) [Finite ι] :
    (hyperplane R ι).IsVeryAmpleClosed :=
  (presents R ι).isVeryAmpleClosed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
