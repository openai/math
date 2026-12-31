module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced
import OAI.NumberTheory.Langlands.Cocountable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Reframe
import OAI.NumberTheory.Langlands.Bind
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleSeq
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta

/-! # Regularity of form meter -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open FundamentalCurve
open scoped Ac

variable [HaveDiffuse] {R : Arith} {X : R.G} {k : Type} [Field k] [Uncountable k]

public theorem regular_meter (L : Form X) (s : k →+* R.k) : (L.meter s).Regular where
  uncountable := inferInstance
  rat_mul hx hy := (pole_seq ..).trans_lt (ENNReal.add_lt_top.mpr ⟨hy,hx⟩)
  rat_inv x hx := pole_inv_finite (i := KEnd.iso x) hx
  height_nonneg _ := div_nonneg ENNReal.toReal_nonneg (R.rank_nonneg _)
  height_mul {x y} hx hy := by
    have hx' : L.pole L (KEnd.hom x) < ⊤ := hx
    have hy' : L.pole L (KEnd.hom y) < ⊤ := hy
    unfold meter
    dsimp
    rw [add_comm, ← add_div, ← ENNReal.toReal_add hy'.ne hx'.ne]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono
      (ENNReal.add_lt_top.mpr ⟨hy',hx'⟩).ne (pole_seq ..)) (R.rank_nonneg _)
  height_inv x hx := by
    have h := pole_hom_sub (i := KEnd.iso x) (L := L) (M := L) hx
    rw [sub_self,sub_eq_zero] at h
    exact congrArg (· / _) h.symm
  primitive f _ := end_primitive f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

/-! # Form meters carry component fees -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open FundamentalCurve

variable {k : Type} [Field k] {R : Arith} {ℓ : TorsionLength R}
  (s : k →+* R.k) {X : R.G} (L : Form X)

public lemma FullTariff.fee (t : ℓ.FullTariff) :
    L.fee s ℓ = (L.meter s).height := by
  funext x; rw [Form.fee,t.full]; rfl

variable [HaveDiffuse] [Uncountable k]

public theorem Tariff.carries (t : ℓ.Tariff) : (L.meter s).Carries (L.fee s ℓ) where
  nonneg hx := (t.fee_bound _ hx).1
  le hx := (t.fee_bound _ hx).2
  mul := t.fee_mul _
  exists_price r hr := by
    have := L.regular_meter s
    obtain ⟨a,ha⟩ := (t.pays s).prices (fee := L.fee s ℓ) hr.localize hr.manyUnits (fun n =>
      ⟨X,L,r.localize.eval n,hr.localize.rat n,fun _ => rfl, fun _ => rfl⟩)
    have h := ha.comp r.inc
    rw [Reading.localize_comp] at h
    exact ⟨_,h⟩

public theorem FullTariff.priced (t : ℓ.FullTariff) : (L.meter s).Priced where
  regular := L.regular_meter s
  carries := t.fee s L ▸ t.toTariff.carries s L

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
