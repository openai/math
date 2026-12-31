module

public import OAI.NumberTheory.Langlands.Carta.Maps
public import OAI.NumberTheory.Langlands.SpectralConvention.Dictionary
public import OAI.NumberTheory.Langlands.AutVolume
public import OAI.NumberTheory.Langlands.UnipPeriodAPI
public import OAI.NumberTheory.Langlands.Flath
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.AdelicRational
import OAI.NumberTheory.Langlands.HaarDiscrete
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.GNS

/-!
# Cusp spectrum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Carta

open Analysis.Langlands

open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace

set_option autoImplicit false


variable (F : Type) [Field F] [NumberField F] (n : ℕ)
local notation "A" => atlas F n

open MGL


theorem quotient [NeZero n] [HasFiniteVolume] : (A).QuotientModel where
  borel := inferInstance
  haar := inferInstanceAs (adelHaar n F).IsHaarMeasure
  split _ ha := let ⟨_, h⟩ := split F n _ ha; ⟨_, h⟩
  center := center F n
  closed := closed_ratSplit
  quotientBorel := inferInstanceAs (BorelSpace (AutoSpace n F))
  invariant g := measurePreserving_smul g (spaceMeasure n F)
  finite := inferInstanceAs (IsFiniteMeasure (spaceMeasure n F))
  nonzero := NeZero.ne (spaceMeasure n F)

private lemma avg {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
    (p : s.unipotent (Adele F) → ENNReal) (hp : Measurable p)
    (inv : ∀ x, x.val ∈ Atlas.rational.range → ∀ y, p (x * y) = p y)
    (u : s.unipotent (Adele F)) :
    ∫⁻ y, p (y * u) ∂s.unipotentDHaar F = ∫⁻ y, p y ∂s.unipotentDHaar F := by
  have : SecondCountableTopology (s.unipotent (Adele F)) :=
    IsInducing.secondCountableTopology IsInducing.subtypeVal
  have hd := s.discreteEmbedding_unipotent F
  have hq := isDQHaar_dQHaar hd (s.unipotentHaar (Adele.haar F))
  exact (hq.right_unimodular hd hp.stronglyMeasurable
    (fun a => inv _ ⟨a.val, rfl⟩) u).lintegral_eq

open SpectralConvention

theorem periods [HaveUnipotentDHaar F] (sp : Specification F n) : (A).Periods where
  unip := unip F n
  prob _ _ _ := (Blocks.isPeriod_unipotent F _).prob
  period _ _ _ := avg F n _
  regular := sp.period_ae


lemma isoCusp {π : Global F n} (hc : (A).Cusp π) (σ : Global F n)
    (e : σ.IsIso π) : (A).Cusp σ := by
  refine ⟨e.symm.unitary hc.unitary, e.symm.irred hc.irred, ?_⟩
  obtain ⟨t, T, step, cusp⟩ := hc.spectral
  obtain ⟨w, hw⟩ := e
  refine ⟨t, T.comp w.toLinearIsometry, ?_, fun x => cusp (w x)⟩
  intro g x
  change T (w _) =ᵐ[_] _
  rw [map_smul, hw]
  exact step g _

private lemma amp (s : ℂ) (g : MGL n (Adele F)) :
    (HeckeChar.normPow F s (classDet n F g) : ℂ) = ((A).norm g : ℂ) ^ s := by
  rw [HeckeChar.coe_normPow]
  have hp : 0 < (IdeleClass.modulus F (classDet n F g) : ℝ) := Units.coe_nnreal_pos _
  have e : (A).norm g = IdeleClass.modulus F (classDet n F g) :=
    congrArg (fun (u : NNRealˣ) => (u : ℝ)) (IdeleClass.modulus_mk (MGL.det g)).symm
  rw [e, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le, mul_comm]

lemma cusp_base (sp : Specification F n) (τ : HilbDual (MGL n (Adele F))) :
    (A).Cusp τ.rep ↔ ∃ P : UCusp F n, P.base = τ := by
  rw [sp.all_iff]
  constructor
  · intro hc
    obtain ⟨t, T, step, cusp⟩ := hc.spectral
    refine ⟨t, T, ?_, cusp⟩
    intro g x
    specialize step g x
    rw [← amp] at step
    exact step
  · rintro ⟨t, T, step, cusp⟩
    refine ⟨τ.unitary, τ.irred, t, T, ?_, cusp⟩
    intro g x
    rw [← amp]
    exact step g x

theorem cusp_iff (sp : Specification F n) (π : Global F n) :
    (A).Cusp π ↔ ∃ P : UCusp F n, π.IsIso P.rep := by
  constructor
  · intro hc
    have e := HilbRep.isIso_rep_mkDual hc.unitary hc.irred
    obtain ⟨P, h⟩ := (cusp_base F n sp _).mp (isoCusp F n hc _ e.symm)
    rw [← h] at e
    exact ⟨P, e⟩
  · rintro ⟨P, e⟩
    exact isoCusp F n ((cusp_base F n sp _).mpr ⟨P, rfl⟩) _ e


theorem component [HasFlath] (P : UCusp F n) {π : Global F n} (e : π.IsIso P.rep)
    (v : Place F) (σ : Local n v) :
    (A).Component π v σ ↔ σ.IsIso (P.loc v).rep := by
  constructor
  · intro h
    have s := HilbRep.isIso_rep_mkDual h.unitary h.irred
    have contain : π.Contains (MGL.single v) σ := h.embeds
    rw [P.base.eq_loc_of_contains _ _ ((contain.of_left_iso e).of_right_iso s)] at s
    exact s
  · intro s
    exact ⟨s.symm.unitary (P.loc v).unitary, s.symm.irred (P.loc v).irred,
      ((P.base.contains_loc v).of_left_iso e.symm).of_right_iso s.symm⟩

end OAI.NumberTheory.Langlands.Carta
