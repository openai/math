module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Pencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.RR
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTail
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Projection

/-!
# High-width consequences of Riemann–Roch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

open ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {c : Cohom i t}

namespace RR

variable (hr : c.RR)

include hr

theorem length0 (w X) :
    length H (c.H0 w X) = ENNReal.ofReal (R.capacity w X) := by
  rw [← hr.capacity, ENNReal.ofReal_toReal (hr.finite0 w X)]

theorem length1 (w X) :
    length H (c.H1 w X) = ENNReal.ofReal (R.capacity w X - R.chi w X) := by
  rw [← hr.capacity, ← hr.chi, sub_sub_cancel, ENNReal.ofReal_toReal (hr.finite1 w X)]

variable [Coherent R]

theorem tail (X) :
    Tendsto (fun w => length H (c.H1 w X)) atTop (𝓝 0) := by
  simpa [hr.length1, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 0).comp (R.tendsto_capacity_sub_chi X)

theorem length0_torsion (w) (X : R.C) [IsTorsion X] :
    length H (c.H0 w X) = ENNReal.ofReal (R.deg X) := by
  rw [hr.length0,R.capacity_torsion]

theorem zero1_torsion (w) (X : R.C) [IsTorsion X] :
    IsZeroA (c.H1 w X) := by
  apply (faithful H).eq_zero.mp
  simp [hr.length1,R.capacity_torsion,Arith.chi]


theorem length0_lower (X : R.C) (h : ¬ IsZeroA X) :
    ∃ r, 0 < r ∧ ∀ᶠ w in atTop, r ≤ length H (c.H0 w X) := by
  obtain ⟨w,hw⟩ : ∃ w, 0 < R.chi w X := by
    by_cases hz : IsZeroA (R.η X)
    · exact ⟨0, by simpa [Arith.chi] using R.deg_pos' X hz h⟩
    · have hp : 0 < R.rk X := R.rank_pos hz
      exact ⟨(1 - R.deg X) / R.rk X, by
        rw [Arith.chi,div_mul_cancel₀ _ hp.ne',
          add_sub_cancel]; exact zero_lt_one⟩
  refine ⟨_, ENNReal.ofReal_pos.mpr hw, (eventually_ge_atTop w).mono fun v hv => ?_⟩
  rw [hr.length0]
  exact ENNReal.ofReal_le_ofReal ((R.chi_le_capacity w X).trans (R.capacity_monotone X hv))

variable {used : Set Nat.Primes} (hc : c.Good used)
include hc

theorem sheafExact : c.SheafExact := by
  refine ⟨hc.leftExact,fun Y Z g hg => tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (hr.tail g.ker.obj) (fun _ => zero_le) fun w => ?_⟩
  have h := ker_map_δ (hc.exact w ⟨g.ker.incl_monic,g.exact_ker,hg⟩)
  erw [h.range, ← Length.rk_eq_quot_ker]
  exact (length H).rk_le_tgt _


theorem highFaithful : c.HighFaithful := by
  intro X Y f hf
  obtain ⟨r,hp,h⟩ := hr.length0_lower f.range.obj (fun hz => hf (by
    rw [← f.factor_incl,hz.eq_to f.factor, Mor.zero_seq]))
  filter_upwards [h, ((hr.sheafExact hc).2 f.factor f.factor_epic).eventually (gt_mem_nhds hp)]
    with w hw hg
  rw [← f.factor_incl, AF.map_seq]
  intro he
  have hz := ((hc.leftExact w).map_monic f.range.incl_monic).cancel.mp
    (he.trans (Mor.zero_seq _ _).symm)
  apply not_lt_of_ge hw
  rw [← (length H).sb_add_quot ((c.H0 w).map f.factor).range,
    show (length H).sb _ = 0 from (faithful H).rk_eq_zero.mpr hz,zero_add]
  exact hg

theorem exact_torsion (w) {X Y Z} [IsTorsion X] {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g) :
    ShortExactA ((c.H0 w).map f) ((c.H0 w).map g) :=
  let he := hc.leftExact w h.exact h.monic
  ⟨he.2, he.1, (ker_map_δ (hc.exact w h)).epic_iff.mpr
    ((hr.zero1_torsion w X).eq_to _)⟩

end RR
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
