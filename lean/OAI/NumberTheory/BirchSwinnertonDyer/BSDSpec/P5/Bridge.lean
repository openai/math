module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5.P5
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Realizes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps

/-!
# Bridge for proof of the absolute comparison specification
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5

open Abelian BSD BSD.Common
open CategoryTheory Filter Set Metric
open scoped Topology unitInterval

attribute [local instance high] AlgebraicClosure.instAlgebra in
lemma descends (G : Geometric) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (i : K →+* AlgebraicClosure ℚ) (A : Points K), A.IsAV ∧
      ∃ e : (A.bc i).Hom G.val,
        ∀ {S} [CommRing S] (f), Function.Bijective (e.app (S:=S) f) := by
  obtain ⟨K,_,A,_,⟨e⟩⟩ := G.property.av.toGS.descend_finite ℚ

  let i := algebraMap (↥K) (AlgebraicClosure ℚ)
  have : (A.bc i).IsAV := GS.IsAV.of_iso e
  have : A.IsAV := GS.IsAV.of_bc A i
  let A' : AV K := ⟨A,inferInstance⟩
  exact ⟨K,inferInstance,NumberField.of_module_finite ℚ _,i,A'.spec,A'.spec_isAV,
    (Points.homEquiv _ _).symm e.hom,fun f => (GS.isoPt e f).bijective⟩

section
open BSD.P5
variable {L : ℂ → ℂ} {r : ℕ} {B : ℝ}

lemma branch_iff {a b : ℂ} (γ : Path a b) (F : I → ℂ → ℂ) :
    Branch L γ F ↔ Behavior.Branch L γ F :=
  ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

lemma arrives_iff : Arrives L r B ↔ Behavior.Arriving L (1/2) r B := by
  constructor
  · rintro ⟨c,⟨a,hi,γ,hγ,F,hf⟩,d⟩
    simp only [branch_iff] at c hf d
    exact ⟨c,⟨a,γ,F,hi,hγ,hf⟩,d⟩
  · rintro ⟨c,⟨a,γ,F,hi,hγ,hf⟩,d⟩
    simp only [← branch_iff] at c hf d
    exact ⟨c,⟨a,hi,γ,hγ,F,hf⟩,d⟩

lemma Arrives.rule_iff {d} (h : Arrives L r B) (hB : B ≠ 0) :
    Rule L r B d ↔ d = 0 := by
  simp only [Rule,branch_iff]
  change Behavior.Rule L r B d ↔ _
  rw [(arrives_iff.mp h).rule_iff,div_self hB,Real.log_one]

end

lemma absolute_of_outcome
    (h : ∀ (K : Type) [Field K] [NumberField K] (A : Points K), A.IsAV →
      Footing A ∧ ∀ (X : Arithmetic A) D, IsEuler A D →
        Outcome (centered D) A.rank X.B) :
    Absolute := by
  have hzero : Discrepancy 0 := by
    intro G K _ _ i A ha e _ X D hd
    obtain ⟨hA,h⟩ := h K A ha
    exact ((h X D hd).arrives.rule_iff (hA.positive X).ne').mpr (mul_zero _)
  refine ⟨h,fun δ => ⟨fun hd => ?_, by rintro rfl; exact hzero⟩⟩
  funext G
  obtain ⟨K,_,_,i,A,ha,e,he⟩ := descends G
  obtain ⟨hA,h⟩ := h K A ha
  obtain ⟨X⟩ := hA.data
  obtain ⟨D,hD⟩ := hA.euler.euler.exists
  have hz := ((h X D hD).arrives.rule_iff (hA.positive X).ne').mp
    (hd G i A ha e he X D hD)
  exact (mul_eq_zero.mp hz).resolve_left (by
    have : 0 < Module.finrank ℚ K := Module.finrank_pos
    positivity)

section Match
open BSD.P5 Behavior P3.Potential MeasureTheory

variable {P : ℂ → ℝ} {L : ℂ → ℂ} {r : ℕ} {B : ℝ} (h : Global P L (1/2) r B)
include h

lemma realizes : Realizes P L (1/2) :=
  ⟨h.atomic,h.match_ae,h.analytic,h.nonzero⟩

lemma arrives : Arrives L r B := arrives_iff.mpr h.toArriving

lemma unique_potential (R m : ℂ → ℝ) (hr : Ports.Sparks R m)
    (he : R =ᵐ[volume.restrict initial] (fun z => Real.log ‖L z‖)) :
    R =ᵐ[volume] regular P ∧ m = residue P := by
  have hat (z) : AtomicAt R z ∧ residue R z = m z := by
    obtain ⟨_,g,hg,-,he⟩ := hr z
    exact (AtomicAt.of_model hg he).imp_right And.left
  have heq := (realizes h).unique (Q:=R) ⟨fun z _ => (hat z).1,he,h.analytic,h.nonzero⟩
  exact ⟨heq.symm.trans h.atomic.ae_regular_univ, by
    rw [h.atomic.residue_eq heq]
    exact (funext (fun z => (hat z).2)).symm⟩

lemma spectrum : Spectrum L r B (regular P) (residue P) (Q P) where
  singularities z := by
    obtain ⟨g,hg,hv,he⟩ := (h.atomic.at_point z).exists_model
    exact ⟨g,hg,hv,
      (h.atomic.ae_regular_univ.symm.filter_mono inf_le_right).trans he⟩
  harmonic z hz := (h.atomic.at_point z).harmonic_regular_iff.mpr (by
    change z ∉ Behavior.poles P at hz
    simpa [h.poles_eq] using hz)
  matches_log _ hz := (realizes h).regular_eq hz
  center := ⟨h.residue_zero,h.regular_zero⟩
  unique := unique_potential h
  extends_derivative := ⟨h.meromorphic,h.eq_logDeriv⟩
  wirtinger z hz := Q_of_zero (by
    change z ∉ Behavior.poles P at hz
    simpa [h.poles_eq] using hz)
  support := h.poles_eq
  simple := h.simple
  residue := h.limit
  analytic := h.analytic_off
  avoids := disjoint_left.mpr (fun z hz => (h.re_le z hz).not_gt)
  sparse := h.finite_translate
  characteristic := h.characteristic
  finite _ := h.cubic.finite_inter (isCompact_closedBall ..)
  count := h.cubic.count
  mass := h.mass
  integrable := h.integrable
  mean := h.mean
  continues := by simp only [branch_iff]; exact h.continues_plane
  modulus := by simp only [branch_iff]; exact h.modulus
  criterion := h.powers
  quotient := h.quotient

lemma outcome
    (hp : ZeroFree L → HasLead L r B) :
    Outcome L r B where
  analytic := h.analytic
  nonvanishing := h.nonzero
  arrives := arrives h
  spectrum := ⟨_,_,_,spectrum h⟩
  positive f hf hfn hfe := by
    obtain ⟨u,hu,hue,h0⟩ := hp ⟨f,hf,hfn,hfe⟩
    have hua : AnalyticOnNhd ℂ u (insert 0 right) := fun z hz => (hu z (Or.symm hz)).1
    refine ⟨u,hua,h0,?_⟩
    have ha : AnalyticOnNhd ℂ (fun z => z^r * u z) right :=
      (analyticOnNhd_id.pow _).mul (hua.mono (subset_insert _ _))
    refine hf.eqOn_of_preconnected_of_eventuallyEq ha
      (Chart.isPathConnected_half _).isConnected.isPreconnected
      (show (1:ℂ) ∈ right by simp [right]) ?_
    filter_upwards [(Chart.isOpen_half (1/2)).mem_nhds (by simp; norm_num)]
      with z hz
    rw [hfe hz,hue z hz,zpow_natCast]

end Match


public theorem absolute_of_global
    (input : ∀ {K : Type} [Field K] [NumberField K] [Places K] (A : AV K),
      (∃ P, BSD.P5.Behavior.Global P A.euler.L (1/2) A.rank A.B) ∧
      (BSD.P5.ZeroFree A.euler.L → HasLead A.euler.L A.rank A.B)) :
    Absolute := by
  apply absolute_of_outcome
  intro K _ _ A h
  let := Places.canonical K
  let V := h.av
  have := V.sha_finite
  refine ⟨footing V, ?_⟩
  change ∀ (X : Arithmetic V.spec) D, IsEuler V.spec D →
    Outcome (centered D) V.rank X.B
  intro X D hd
  have he : centered D = V.euler.L := by
    funext z
    rw [centered,hd.L_eq V,AV.L,add_sub_cancel_left]
  rw [he,X.B_eq V]
  obtain ⟨⟨P,hg⟩,hp⟩ := input V
  exact outcome hg hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5
