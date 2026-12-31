module

public import OAI.NumberTheory.Langlands.ED.Scalar.Calibration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ED.ChartAccurate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPrices
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory

/-! # Arithmetic calibration from exact pricing -/

namespace OAI.NumberTheory.Langlands.ED.Scalar.Valid

open ArithmeticIntersections FundamentalCurve Forms

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {k : Type} [Field k] [Algebra K0 k] [Points k] [Points.FramesAPI k]
variable [HaveDiffuse] [Uncountable k] [Points.HeightAPI k]
variable {R : Arith} [R.Coherent] {s : Scalar R} {t : k →+* R.k} {ℓ : Arith.TorsionLength R}

lemma calibrate_local (hs : s.Valid) (hℓ : ℓ.FullTariff)
    {d : Type} [Fintype d] {A : Diagram d R.B} {X : R.Bundle}
    {B : CommAlgCat.{0} k} {p : Framed k d B} {ρ : B →ₐ[k] R.End t X.gen}
    (ha : s.Horizontal A) (hρ : (X.meter t).Rational ρ)
    (hg : Presents A X p (fun a => KEnd.hom (ρ a)))
    (hm : Trop.ManyUnits k B) (x) :
    (X.meter t).q ρ (p.phi x) =
      (gram A (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x)).re := by
  have hp := hℓ.priced t X.form
  have := hp.regular
  have := hp.carries
  have h : X.form.On ρ := ⟨hρ,hm⟩
  obtain ⟨g,hb,hr⟩ := hg
  have hc := Gauge.charted h hr hb
  have eq := hc.accurate ha hs h hr hℓ 0 x
  have he := h.beta_fixed hℓ.toTariff hρ.ok (fee := (X.meter t).height)
    (by rw [hℓ.fee]; intro; rfl)
  erw [Meter.q,hρ.ok.q_lift (p.lift_system 0 x),he,map_rat_smul,eq.2,
    hc.deg_sub ha hs h hℓ]
  norm_num [Rat.smul_def, ← mul_assoc]

public theorem calibration (hs : s.Valid) (hℓ : ℓ.FullTariff)
    (t : k →+* R.k) : s.Calibration t := by
  intro d _ A X B p ρ ha hρ hg x
  have hp := hℓ.priced t X.form
  have := hp.regular
  have := hp.carries
  let r := Reading.fixed ρ
  let σ : (r.localAlg) →ₐ[k] R.End t X.gen := r.localize.eval 0
  have hσ : (X.meter t).Rational σ := hρ.ok.localize.rat _
  have hi (b) : σ (r.inc b) = ρ b := r.localize_inc ..
  obtain ⟨g,hb,hr⟩ := hg
  have h := calibrate_local hs hℓ (p := p.map r.inc) ha hσ
    ⟨g,hb,fun a => (hr a).trans (congrArg _ (hi _).symm)⟩ hρ.ok.manyUnits x
  rw [Framed.phi_map] at h
  change r.localize.q (X.meter t) (Phi.map r.toLocal (p.phi x)) = _ at h
  exact (hρ.ok.q_inc (p.phi x)).symm.trans h

end OAI.NumberTheory.Langlands.ED.Scalar.Valid
