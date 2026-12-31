module

public import OAI.NumberTheory.Langlands.ED.Tile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ED.ChartAccurate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPrices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleSeq
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta

/-!
# Tiles from gauges
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Scalar.Valid
open FundamentalCurve ArithmeticIntersections
open scoped Ac

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {k : Type} [Field k] [Algebra K0 k] [HaveDiffuse] [Uncountable k]
variable {R : Arith} [R.Coherent] {u : Scalar R} {ℓ : Arith.TorsionLength R}

/-- Tiles by localized exactness of system prices. -/
public theorem tileLaw (hu : u.Valid) (t : ℓ.FullTariff) (s : k →+* R.k) :
    u.TileLaw s := by
  intro d _ A X g B _ _ ρ p ha hb hg hρ
  obtain ⟨reg,carr⟩ := t.priced s X.form
  let r := Reading.fixed ρ
  have hr : r.OK (X.meter s) :=
    { rat := fun _ => hρ
      pos := fun _ => zero_lt_one
      bound := fun b => ⟨_, fun _ => (mul_one ((X.meter s).height (ρ b))).symm.le⟩ }
  let σ := r.localize.eval 0
  have h : X.form.On σ := ⟨hr.localize.rat _, hr.manyUnits⟩
  have hσ : (Reading.fixed σ).OK (X.meter s) :=
    { rat := fun _ => h.rat
      pos := fun _ => zero_lt_one
      bound := fun b => ⟨_, fun _ => (mul_one ((X.meter s).height (σ b))).symm.le⟩ }
  have hi (b) : σ (r.inc b) = ρ b := r.localize_inc ..
  have hh : g.Reads (p.map r.inc) (fun b => KEnd.hom (σ b)) :=
    fun a => (hg a).trans (congrArg _ (hi _).symm)
  have hc := Gauge.charted h hh hb
  have he := h.beta_fixed t.toTariff hσ (fee := (X.meter s).height)
    (by rw [t.fee]; intro; rfl)
  refine ⟨hρ,fun W x => ?_⟩
  have hex := hc.accurate ha hu h hh t W x
  rw [Framed.system_map] at hex
  refine ⟨hc _, hc _, ?_,?_⟩
  · intro b hb
    rw [← hi]
    have a := hex.binds
    rw [h.binds,Trop.System.sub_map] at a
    exact a (show r.inc b ∈ _ from ⟨b,hb,rfl⟩)
  · have e' : (Reading.fixed σ).comp r.inc = Reading.fixed ρ := by
      change Reading.fixed (σ.comp r.inc) = _
      rw [show σ.comp r.inc = ρ from AlgHom.ext hi]
    rw [← e', hσ.beta_comp, he, ← Trop.System.term_map, hex.2, h.full_deg t, h.full_deg t,
      Gauge.Charted.chart, Gauge.Charted.chart]
    ring

end OAI.NumberTheory.Langlands.ED.Scalar.Valid
