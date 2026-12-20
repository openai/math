module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Chart
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Lift
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-! # Local field compatibility at zero and infinity -/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry ProjectiveLine CategoryTheory Function IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Line
variable (p : ℕ) [Fact p.Prime] (v : Bool)

local instance ps_complete {k : Type} [Field k] :
    IsAdicComplete (maximalIdeal (PowerSeries k)) (PowerSeries k) := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

lemma _root_.OAI.AlgebraicGeometry.FunctionFieldBSD.dvr_powerSeries_bijective {R : Type} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R]
    {k : Type} [Field k] (f : R →+* PowerSeries k)
    (local_map : (maximalIdeal R).map f ≤ maximalIdeal (PowerSeries k))
    (t : R) (ht : f t = PowerSeries.X)
    (surj : Surjective (PowerSeries.constantCoeff.comp f)) :
    Bijective f := by
  have tm : t ∈ maximalIdeal R := by
    by_contra hm
    have u := ((notMem_maximalIdeal.mp hm).map f).map PowerSeries.constantCoeff
    rw [ht, PowerSeries.constantCoeff_X] at u
    exact not_isUnit_zero u
  constructor
  · rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hn
    have e := eq_maximalIdeal ((RingHom.ker_isPrime f).isMaximal hn)
    have : f t = 0 := show t ∈ RingHom.ker f from e.symm ▸ tm
    exact PowerSeries.X_ne_zero (ht.symm.trans this)
  · have e : (maximalIdeal R).map f = maximalIdeal (PowerSeries k) := by
      apply le_antisymm local_map
      rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_le, Set.singleton_subset_iff, ← ht]
      exact Ideal.mem_map_of_mem _ tm
    have : IsHausdorff ((maximalIdeal R).map f) (PowerSeries k) := e ▸ by infer_instance
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal R)
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a,ha⟩ := surj (PowerSeries.constantCoeff y)
    refine ⟨a,Ideal.Quotient.eq.mpr ?_⟩
    rw [e, ← PowerSeries.ker_coeff_eq_max_ideal,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact ha

abbrev PS := PowerSeries (ZMod p)

def seriesPt : (B p).X.pt (PS p) :=
  mkPt (idx v) (Sp.pt PowerSeries.C) PowerSeries.X

lemma seriesPt_chart :
    (seriesPt p v).hom =
      Sp.map Polynomial.coeToPowerSeries.ringHom ≫ ofPoly (ZMod p) (idx v) := by
  rw [map_comp_ofPoly, show Polynomial.coeToPowerSeries.ringHom Polynomial.X =
    (PowerSeries.X : PS p) from Polynomial.coe_X, Subsingleton.elim
    (Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C)
    (PowerSeries.C (R := ZMod p))]
  rfl

lemma series_support : (seriesPt p v).support = (endpt p v).x := by
  apply (notMem_chart ..).mp
  intro h
  have u : IsUnit (PowerSeries.X : PS p) :=
    (support_mkPt_iff (rev_ne _).symm ..).mp h
  have := u.map PowerSeries.constantCoeff
  rw [PowerSeries.constantCoeff_X] at this
  exact not_isUnit_zero this

lemma completion_exists :
    ∃ e : (endpt p v).Ô ≃+* PS p,
      (endpt p v).localPt.map (e.toRingHom.comp (endpt p v).completion) = seriesPt p v := by
  let w := endpt p v
  let f : w.O →+* PS p := (seriesPt p v).evalOs' w.x (series_support p v)
  have : IsLocalHom f := inferInstanceAs
    (IsLocalHom ((seriesPt p v).evalOs' w.x (series_support p v)))
  have eq : w.localPt.map f = seriesPt p v := Scheme.pt.ptOs_map_evalOs' ..
  obtain ⟨g,hg⟩ := w.lift_completion f
  have bij : Bijective g := by
    have mem : w.localPt.support ∈ chart (Sp (ZMod p)) (idx v) := by
      have : w.localPt.support = w.x := Scheme.pt.support_ptOs _
      exact this ▸ endpt_mem ..
    obtain ⟨t, ht⟩ := (support_mem_chart_iff w.localPt (idx v)).mp mem
    apply dvr_powerSeries_bijective _ _ (w.completion t)
    · rw [ht, mkPt_map] at eq
      exact (RingHom.congr_fun hg t).trans ((mkPt_inj ..).mp eq).2
    · intro x
      let c : ZMod p →+* w.Ô := w.completion.comp w.constO
      exact ⟨c x, RingHom.congr_fun
        (Subsingleton.elim ((PowerSeries.constantCoeff.comp g).comp c) (RingHom.id _)) x⟩
    · rw [w.completion_maximal, Ideal.map_map, hg]
      exact map_maximalIdeal_le f
  exact ⟨RingEquiv.ofBijective g bij,
    show w.localPt.map (g.comp w.completion) = _ from hg ▸ eq⟩

def completeEquiv : (endpt p v).Ô ≃+* PS p := (completion_exists p v).choose

lemma completeEquiv_pt :
    (endpt p v).localPt.map
      ((completeEquiv p v).toRingHom.comp (endpt p v).completion) = seriesPt p v :=
  (completion_exists p v).choose_spec

def localEquiv : (endpt p v).K ≃+* La.L p :=
  IsFractionRing.ringEquivOfRingEquiv (completeEquiv p v)

lemma localEquiv_cincl :
    (localEquiv p v).toRingHom.comp (endpt p v).cincl =
      (algebraMap _ _).comp (completeEquiv p v).toRingHom :=
  RingHom.ext fun x => IsFractionRing.ringEquivOfRingEquiv_algebraMap (completeEquiv p v) x

lemma localEquiv_generic :
    (localEquiv p v).toRingHom.comp ((endpt p v).loc.comp (generic p)) =
      La.ι v := by
  let w := endpt p v
  let f := (localEquiv p v).toRingHom.comp w.loc
  let a := algebraMap (PS p) (La.L p)
  have e : (B p).η.map f = (seriesPt p v).map a := by
    rw [← w.localPt_incl, ← completeEquiv_pt,
      Scheme.pt.map_map, Scheme.pt.map_map]
    congr 1
    unfold f
    rw [RingHom.comp_assoc,w.loc_incl, ← RingHom.comp_assoc, localEquiv_cincl,
      RingHom.comp_assoc]
  have eq : Sp.map (f.comp (generic p)) = Sp.map (La.ι v) := by
    rw [← cancel_mono (j p), Sp.map_comp, Category.assoc, generic_j]
    have e' : Sp.map f ≫ (B p).η.hom = Sp.map a ≫ (seriesPt p v).hom :=
      congrArg Scheme.pt.hom e
    have ej : j p = Sp.map (toLaur (ZMod p) v) ≫ ofPoly (ZMod p) (idx v) :=
      (chart_j ..).symm
    rw [e',ej,seriesPt_chart, ← Category.assoc, ← Sp.map_comp, ← Category.assoc (Sp.map (La.ι v)),
      ← Sp.map_comp, iota_toLaur]
  rw [← RingHom.comp_assoc]
  change f.comp (generic p) = La.ι v
  rw [← Sp.toRingHom_pt (f.comp _), ← Sp.toRingHom_pt (La.ι v)]
  exact congrArg Scheme.pt.toRingHom (Scheme.pt.ext eq)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Line
