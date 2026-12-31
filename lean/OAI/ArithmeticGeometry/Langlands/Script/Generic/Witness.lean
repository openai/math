module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.TPAPI
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Site.Dispatch
import OAI.ArithmeticGeometry.Langlands.Script.Generic.PacketExist
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Main generic witness theorem
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code Filter
open scoped Ac Scalar

private theorem steps {ε L a w k : ℝ} (he : 0 < ε) (hL : 0 < L)
    (ha : 0 < a) (hw : 0 < w) (hk : 0 ≤ k) :
    ∃ ζ > 0, ∀ v d : ℝ, a ≤ v → 0 < d → d ≤ 1 →
      ∃ n : ℕ, L * v ≤ n * (w * d) ∧ n * (k * (ζ * d)) ≤ v * ε := by
  have h : 0 < L / w + a⁻¹ := by positivity
  obtain ⟨ζ, hz, low⟩ := exists_between (div_pos he
    (mul_pos h (add_pos_of_nonneg_of_pos hk one_pos)))
  refine ⟨ζ, hz, fun v d hav hd small => ?_⟩
  have hv := ha.trans_le hav
  let n := ⌈L / w * v / d⌉₊
  refine ⟨n, ?_, ?_⟩
  · rw [mul_comm w, ← mul_assoc, ← div_le_iff₀ hw, ← div_le_iff₀ hd, ← div_mul_eq_mul_div]
    exact Nat.le_ceil _
  have high : n * d ≤ (L / w + a⁻¹) * v := by
    refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hd.le).trans ?_
    rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul, add_mul]
    exact add_le_add le_rfl (small.trans ((inv_mul_cancel₀ ha.ne').ge.trans
      (mul_le_mul_of_nonneg_left hav (by positivity))))
  rw [lt_div_iff₀ (by positivity)] at low
  calc
    _ = n * d * (ζ * k) := by ac_rfl
    _ ≤ (L / w + a⁻¹) * v * (ζ * (k + 1)) :=
      mul_le_mul high (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hz.le)
        (by positivity) (by positivity)
    _ = v * (ζ * ((L / w + a⁻¹) * (k + 1))) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left low.le hv.le

variable {d : Type} [Fintype d]
variable {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [AllLengths C] {Y : C}
variable {I T : Type} [Fintype I]
variable (A : Demand d Y I T) (l : Ultrafilter (Param d)) {ε : ℝ}

omit [Fintype d] in
private theorem empty_case (dead : ¬∃ i, A.Live l i) (he : 0 ≤ ε) (c : Param d) :
    A.Achieves l c ε := by
  obtain ⟨Z,hz⟩ := AllLengths.exists_len (C := C) 1 zero_le_one
  refine ⟨Z, fun _ => 0, hz, fun _ _ => rfl, fun i hi => (dead ⟨i,hi⟩).elim, fun t => ?_⟩
  simpa [leak, wrap] using he

variable [Division] [TorsionData] [Phases]
variable [TorsionLaws] [Division.Laws] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
variable [Scalar C] [TensorScalar C] [TensorMeasured C]

/-- Corrected sampling and amplification. -/
theorem witness (hy : 0 < len C Y) (uni : Uni l) (cut : Cut A.sol)
    (samples : A.Samples) (he : 0 < ε) :
    ∀ᶠ c in (l : Filter _), A.Achieves l c ε := by
  by_cases dead : ¬∃ i, A.Live l i
  · exact Eventually.of_forall (empty_case A l dead he.le)
  obtain ⟨P⟩ := packet_exists A uni cut
  have ho : 0 < len C P.O := by
    obtain ⟨i,hi⟩ := not_not.mp dead
    exact P.positive.trans_le ((P.high i hi).trans ((len C).rk_le_src _))
  obtain ⟨p⟩ := P.exists_plan
  obtain ⟨L,hL,launch⟩ := p.fan.launch _ (div_pos he hy)
  have hk : 0 ≤ p.cost := by unfold Plan.cost; positivity
  obtain ⟨ζ,hz,h⟩ := steps he hL ho (div_pos P.positive hy) hk
  obtain ⟨H⟩ := p.site samples hz
  have hv : len C P.O ≤ H.volume := by
    rw [Site.volume, Length.bip]
    exact le_add_of_nonneg_right ((len C).nonneg _)
  obtain ⟨n,hn,cost⟩ := h _ _ hv H.pos H.small
  exact H.dispatch n hy uni launch he.le (ho.trans_le hv) hn cost

end OAI.ArithmeticGeometry.Langlands.Script.Generic
