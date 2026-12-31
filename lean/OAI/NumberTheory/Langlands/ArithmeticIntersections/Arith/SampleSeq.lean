module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.On.FormLat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Alpha
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData.Sequence
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-! # Matching lattice prices through a single action -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.On

open FundamentalCurve

variable {k B D : Type} [Field k] [CommRing B] [Algebra k B] [Ring D] [Algebra k D]
variable {R : Arith} {X : R.G} {s : k →+* R.k} {ℓ : TorsionLength R}
variable {L : Form X} {ρ : B →ₐ[k] R.End s X}
variable {m : Meter k D} {fee : D → ℝ} {f : B →ₐ[k] D}

public theorem beta_fixed [m.Regular] [m.Carries fee] (h : L.On ρ) (t : ℓ.Tariff)
    (hr : (Reading.fixed f).OK m) (hf : ∀ x, fee (f x) = L.fee s ℓ (ρ x)) :
    (Reading.fixed f).beta fee = (h.lat t).alpha := by
  refine (hr.prices_beta fee).unique ?_ h.many
  rintro _ ⟨u,rfl⟩
  refine ((h.lat t).tendsto_alpha u L.base).congr ?_
  intro j
  rw [Reading.dyadic,Reading.cost_fixed,hf,← Units.val_pow_eq_pow_val,← h.delta_base t]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.On

/-! # Sampled lattice sequences -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open FundamentalCurve Trop

variable {R : Arith} {ℓ : TorsionLength R} (t : ℓ.Tariff)
variable {k : Type} [Field k] {s : k →+* R.k}

namespace Tariff

variable {X : R.G} (A : Form X)
include t

lemma fee_bound {x} (hx : (A.meter s).rat x) :
    0 ≤ A.fee s ℓ x ∧ A.fee s ℓ x ≤ (A.meter s).height x := by
  constructor
  · exact div_nonneg ENNReal.toReal_nonneg (R.rank_nonneg _)
  · exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_of_lt hx) (t.le ..))
      (R.rank_nonneg _)

lemma fee_mul {x y} (hx : (A.meter s).rat x) (hy : (A.meter s).rat y) :
    A.fee s ℓ (x * y) ≤ A.fee s ℓ x + A.fee s ℓ y := by
  have hx' : ℓ.pole A A (KEnd.hom x) < ⊤ := (t.le ..).trans_lt hx
  have hy' : ℓ.pole A A (KEnd.hom y) < ⊤ := (t.le ..).trans_lt hy
  rw [add_comm, Form.fee, Form.fee, Form.fee, KEnd.hom_mul,
    ← add_div, ← ENNReal.toReal_add hy'.ne hx'.ne]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono
    (ENNReal.add_lt_top.mpr ⟨hy',hx'⟩).ne (t.seq ..)) (R.rank_nonneg _)

end Tariff

variable {L B : Type} [Ring L] [Algebra k L] [CommRing B] [Algebra k B]
variable {m : Meter k L} {fee : L → ℝ} {r : Reading k L B}

lemma Sample.onForm {ρ : B →ₐ[k] L} (p : ℓ.Sample s m fee ρ) (hm : ManyUnits k B) :
    p.form.On p.action := ⟨p.rat,hm⟩

namespace Tariff

variable (hr : r.OK m) (hm : ManyUnits k B) (p : ∀ n, ℓ.Sample s m fee (r.eval n))

def sampleSeq :
    LatticeData.Sequence k B (fun n => (p n).form.Component) where
  lat n := ((p n).onForm hm).lat t
  base n := (p n).form.base
  scale n := (r.weight n)⁻¹
  nonneg n := inv_nonneg.mpr (hr.pos n).le
  bound u := by
    obtain ⟨c,hc⟩ := hr.bound u
    refine ⟨c, fun n => ?_⟩
    rw [Form.On.delta_base, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (hr.pos n)]
    exact (t.fee_bound _ ((p n).rat u)).2.trans (by rw [← (p n).height]; exact hc n)

theorem sampleSeq_prices : r.Prices fee (t.sampleSeq hr hm p).data.alpha := by
  apply LatticeData.Sequence.prices
  intro u n
  dsimp only [sampleSeq]
  rw [(p n).cost,Form.On.delta_base,div_eq_inv_mul]

include t in
theorem pays (s : k →+* R.k) : ℓ.Pays s where
  bound := t.fee_bound
  mul := t.fee_mul
  prices hr hm p := ⟨_, t.sampleSeq_prices hr hm p⟩

end Tariff
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
