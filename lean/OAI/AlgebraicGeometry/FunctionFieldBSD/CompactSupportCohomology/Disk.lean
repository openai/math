module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.SeriesCompare
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
import OAI.NumberTheory.Transcendence.Deep.Et.LocRegular
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Comparing the disk with the strict localization

`Disk.Relates` encodes a factorization of the completed disk and tube
through a strict localization and its puncture. Two facts will let us
pass to the complete local disk version of excision:

* both disks are strictly local and the comparison is local;
* on the punctures (spectra of fields), `SeriesCompare` applies.
-/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

universe u

variable {P U D E : Scheme.{0}}

def Compares (j : U ⟶ P) : Prop :=
  ∀ A : CxSh.{_,u} (EtSite P), A.BoundedBelow → (EtSite.map j).Compare A

/-- `U → P` is the open immersion. Disk and punctured disk
`D` and `E`, with maps `a` and `v` to `P` and `U`.
Relate them to the strict localization at boundary point `x`. -/
def Disk.Relates (j : U ⟶ P) (x : P.GeomPt) (a : D ⟶ P) (b : E ⟶ D) (v : E ⟶ U) : Prop :=
  ∃ (T : Scheme.{0}) (t : T ⟶ U) (h : T ⟶ x.loc) (e : E ⟶ T) (d : D ⟶ x.loc),
   IsPullback t h j x.locMap ∧ d ≫ x.locMap = a ∧
   e ≫ t = v ∧ e ≫ h = b ≫ d ∧ Compares.{u} d ∧ Compares.{u} e


theorem compares_strict (d : D ⟶ P) {q : D.GeomPt} (hq : IsStrictCenter q.center)
    (h : IsStrictCenter (d q.center)) : Compares.{u} d := by
  intro A hA
  let f := EtSite.map d
  let B := f.pullCx A
  let v := f.pullCxArrow A
  have hB : B.BoundedBelow := hA.imp (fun _ hh p => hh _)
  have qi : v.Qiso := fun _ => Cx.Hom.qiso_of_bijective _ (fun _ => Function.bijective_id)
  have gv : v.god.Qiso := by
    apply (A.augment_qiso hA).arrow.cancel_right
    rw [← CxSh.Arrow.augment]
    exact (B.augment_qiso hB).arrow.comp qi
  change v.god.global.Qiso
  apply (B.god.globalEval_qiso hq.etCenter).cancel_left
  rw [CxSh.Arrow.globalEval]
  exact (gv q).comp (A.god.globalEval_qiso (IsStrictCenter.etCenter h))

namespace Disk

variable {k : Type} [Field k]

open IsLocalRing

private lemma dvr (π : P ⟶ Sp k) [SmoothOfRelativeDimension 1 π] (x : P.GeomPt)
    (hx : IsClosed ({x.center} : Set P)) :
    ∃ _ : IsDomain x.O, IsDiscreteValuationRing x.O := by
  obtain ⟨_, hdim⟩ := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 π))
  have hm : IsMin x.center := by
    intro y h
    have hz : y = x.center := (show x.center ⤳ y from h).mem_closed hx rfl
    exact hz.ge
  have hc : Order.coheight x.center = 1 := by
    simpa [hdim, Order.height_eq_zero.mpr hm] using (π.rdim_eq x.center).symm
  have : IsRegularLocalRing (P.Os x.center) := (π.smoothAt _).isRegularLocalRing
  have := x.regular_O
  have := IsRegularLocalRing.isDomain x.O
  refine ⟨this, finrank_CotangentSpace_eq_one_iff.mp ?_⟩
  change embeddingDim x.O = 1
  rw [← Nat.cast_inj (R := WithBot ℕ∞), ← IsRegularLocalRing.dim_eq,
    x.ringKrullDim_O, IsRegularLocalRing.dim_eq, Nat.cast_inj, ← Nat.cast_inj (R := ℕ∞),
    ← Scheme.coheight_of_regular, hc, Nat.cast_one]

section DVR
variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]


private lemma dvr_away {t : R} (ht : Irreducible t) : IsLocalization.Away t K := by
  refine IsLocalization.Away.mk _ ?_ (fun s => ?_) (fun a b e =>
    ⟨0,by rw [IsFractionRing.injective R K e]⟩)
  · exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht.ne_zero)
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (nonZeroDivisors R) s
  obtain ⟨n,h⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero b.2) ht
  obtain ⟨c,hc⟩ := h.dvd
  exact ⟨n,a*c,by rw [← map_pow,hc,map_mul,← mul_assoc, e,map_mul]⟩

private lemma dvr_open : IsOpenImmersion (Sp.map (algebraMap R K)) := by
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have : IsLocalization.Away t K := dvr_away ht
  exact IsOpenImmersion.of_isLocalization t

private lemma dvr_ext (y z : Sp R) (hy : y ≠ closedPoint R) (hz : z ≠ closedPoint R) :
    y = z := by
  have h (x : PrimeSpectrum R) (hx : x ≠ closedPoint R) : x.asIdeal = ⊥ :=
    by_contra fun hn => hx (PrimeSpectrum.ext (eq_maximalIdeal (x.isPrime.isMaximal hn)))
  exact PrimeSpectrum.ext ((h y hy).trans (h z hz).symm)


/-- The restriction of an open immersion to a DVR: if it misses
the closed point but is nonempty, it's the generic point. -/
theorem dvr_pb (j : U ⟶ P) [IsOpenImmersion j] (a : Sp R ⟶ P)
    (hz : a (closedPoint R) ∉ Set.range j)
    (b : E ⟶ Sp R) (v : E ⟶ U) [Nonempty E] (sq : b ≫ a = v ≫ j) :
    ∃ t : Sp K ⟶ U, IsPullback t (Sp.map (algebraMap R K)) j a := by
  let g := Sp.map (algebraMap R K)
  have : IsOpenImmersion g := dvr_open
  have gen (x : Sp K) : g x ≠ closedPoint R := by
    intro e
    obtain ⟨s,hs⟩ := IsDiscreteValuationRing.exists_irreducible R
    have m : s ∈ (g x).asIdeal := by
      rw [e]
      exact hs.not_isUnit
    change algebraMap R K s ∈ x.asIdeal at m
    exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem m
      (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hs.ne_zero)))
  have h (x : Sp R) (hx : a x ∈ Set.range j) : x ≠ closedPoint R := by
    rintro rfl
    exact hz hx
  have member (x : Sp K) : a (g x) ∈ Set.range j := by
    obtain ⟨y⟩ := ‹Nonempty E›
    have hby : a (b y) ∈ Set.range j :=
      ⟨v y, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq]⟩
    rwa [dvr_ext _ _ (gen x) (h _ hby)]

  have range : Set.range (g ≫ a) ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    exact member x
  refine ⟨IsOpenImmersion.lift j _ range,
    IsOpenImmersion.isPullback _ g j a (IsOpenImmersion.lift_fac ..).symm ?_⟩
  ext x
  refine ⟨fun hx => ⟨default, dvr_ext _ _ (gen default) (h _ hx)⟩, ?_⟩
  rintro ⟨y,rfl⟩
  exact member y

end DVR

lemma center_ps [IsSepClosed k] : IsStrictCenter (X := Sp (PowerSeries k)) (closedPoint (PowerSeries k)) := by
  have : IsAdicComplete (maximalIdeal (PowerSeries k)) (PowerSeries k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have : StrictHenselian (PowerSeries k) :=
    { is_henselian := fun f m a va u => HenselianRing.is_henselian f m a va (u.map _)
      sepClosed := isSepClosed_transfer PowerSeries.residueFieldOfPowerSeries }
  exact isStrictCenter_closedPoint _

open Polynomial
open scoped PowerSeries LaurentSeries
variable {Y : Scheme.{0}}

abbrev puncture (k : Type) [Field k] : Sp k⸨X⸩ ⟶ Sp k⟦X⟧ :=
  Sp.map (algebraMap k⟦X⟧ k⸨X⸩)

abbrev diskPoly (k : Type) [Field k] : Sp k⟦X⟧ ⟶ Sp k[X] :=
  Sp.map Polynomial.coeToPowerSeries.ringHom

private lemma sp_inj {R S : Type} [CommRing R] [CommRing S] {f g : R →+* S}
    (h : Sp.map f = Sp.map g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private lemma compare_puncture [EtLocalBC.{max u 1}]
    {R : Type} [CommRing R] [IsDedekindDomain R] [HenselianLocalRing R]
    (d : Sp k⟦X⟧ ⟶ Sp R) (e : Sp k⸨X⸩ ⟶ Sp (FractionRing R))
    (he : e ≫ Sp.map (algebraMap R (FractionRing R)) = puncture k ≫ d)
    (l : Sp R ⟶ Sp k[X]) (hl : d ≫ l = diskPoly k) :
    Compares.{u} e := by
  obtain ⟨i, rfl⟩ := Spec.map_surjective e
  obtain ⟨f, rfl⟩ := Spec.map_surjective d
  obtain ⟨g, rfl⟩ := Spec.map_surjective l
  change Sp.map f.hom ≫ Sp.map g.hom = _ at hl
  rw [← Sp.map_comp] at hl
  change Sp.map i.hom ≫ Sp.map _ =
    Sp.map (algebraMap k⟦X⟧ k⸨X⸩) ≫ Sp.map f.hom at he
  rw [← Sp.map_comp, ← Sp.map_comp] at he

  intro A hA
  exact compare_frac i.hom f.hom (RingHom.congr_fun (sp_inj he))
    (fun x => ⟨_, RingHom.congr_fun (sp_inj hl) x⟩) hA

/-- Full disk comparison. The final hypothesis is a polynomial
chart compatibility (allowing an ambient curve `Y` containing `P`). -/
theorem relates_disk [EtLocalBC.{max u 1}] [IsSepClosed k]
    (π : P ⟶ Sp k) [SmoothOfRelativeDimension 1 π]
    (j : U ⟶ P) [IsOpenImmersion j] (x : P.GeomPt)
    (hx : IsClosed ({x.center} : Set P)) (hz : x.center ∉ Set.range j)
    (a : Sp k⟦X⟧ ⟶ P) (q : (Sp k⟦X⟧).GeomPt)
    (hq : q.center = closedPoint k⟦X⟧) (hqa : q.push a = x)
    (v : Sp k⸨X⸩ ⟶ U) (hv : v ≫ j = puncture k ≫ a)
    (f : P ⟶ Y) (c : Sp k[X] ⟶ Y) [IsOpenImmersion c] (hc : a ≫ f = diskPoly k ≫ c) :
    Relates.{u} j x a (puncture k) v := by
  obtain ⟨d, hd, hdq⟩ : ∃ d : Sp k⟦X⟧ ⟶ x.loc,
      d ≫ x.locMap = a ∧ d q.center = x.locPt.center := by
    subst x
    have : IsStrictCenter q.center := hq.symm ▸ center_ps
    obtain ⟨d, hd, hdq⟩ := (q.push a).factor_loc q.hom this a (𝟙 _) (Category.id_comp _)
    rw [Category.id_comp] at hdq
    exact ⟨d, hd, congrArg (fun z => z default) hdq⟩
  have xq : a q.center = x.center := congrArg OverPoint.center hqa

  have xz : x.locMap (closedPoint x.O) = x.center := by
    rw [← x.center_locPt, ← hdq, ← Scheme.Hom.comp_apply, hd, xq]
  have range : Set.range (x.locMap ≫ f) ⊆ Set.range c := by
    rintro _ ⟨y,rfl⟩
    refine ((specializes_closedPoint y).map (x.locMap ≫ f).continuous).mem_open
      c.opensRange.isOpen ?_
    let x₀ : x.loc := closedPoint x.O
    change (x.locMap ≫ f) x₀ ∈ Set.range c
    rw [Scheme.Hom.comp_apply, show x.locMap x₀ = x.center from xz, ← xq,
      ← Scheme.Hom.comp_apply, hc]
    exact ⟨diskPoly k q.center,rfl⟩
  let l := IsOpenImmersion.lift c _ range
  have hl : d ≫ l = diskPoly k := by
    rw [← cancel_mono c, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc, hd, hc]

  obtain ⟨_, _⟩ := dvr π x hx
  have sq : v ≫ j = (puncture k ≫ d) ≫ x.locMap := by rw [Category.assoc, hd, hv]
  obtain ⟨t,hpb⟩ := dvr_pb (K := FractionRing x.O) j x.locMap (by rwa [xz]) _ _ sq.symm
  let e := hpb.lift _ _ sq
  have qS : IsStrictCenter q.center := hq.symm ▸ center_ps
  exact ⟨_,t,_,e,d,hpb,hd,hpb.lift_fst ..,hpb.lift_snd ..,
    compares_strict d qS (hdq.symm ▸ x.strict_loc),
    compare_puncture d e (hpb.lift_snd ..) l hl⟩

end Disk
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
