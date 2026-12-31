module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Euler
public import OAI.NumberTheory.Langlands.AF.SubquotDense
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTail
import OAI.NumberTheory.Langlands.AFExact

/-!
# Recover RR from upper bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Upper

open ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {c : Cohom i t}
    (h : c.Upper) (hc : ∀ w, (c.Γ w).Exact)
    {X Y Z : R.C}

include h hc

theorem err_add {f : Mor X Y} {g : Mor Y Z} (he : ShortExactA f g) (w) :
    c.err X w + c.err Z w = c.err Y w := by
  unfold err
  rw [sub_add_sub_comm, Balance.exact _ (hc w he) (h.finite ..) (h.finite ..) (h.finite ..),
    R.chi_exact _ he]

variable [R.Coherent]

theorem err_short {f : Mor X Y} {g : Mor Y Z} (he : ShortExactA f g)
    (hy : Tendsto (c.err Y) atTop (𝓝 0)) :
    Tendsto (c.err X) atTop (𝓝 0) ∧ Tendsto (c.err Z) atTop (𝓝 0) := by
  have ht := hy.sub (R.tendsto_capacity_sub_chi Z)
  rw [sub_zero] at ht
  have hx : Tendsto (c.err X) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht (R.tendsto_capacity_sub_chi X)
      (fun w => sub_le_iff_le_add.mpr ((h.err_add hc he w).ge.trans
        (add_le_add le_rfl (h.err_le Z w)))) (h.err_le X)
  have hz := hy.sub hx
  rw [sub_zero] at hz
  exact ⟨hx,hz.congr fun w => by rw [← h.err_add hc he w,add_sub_cancel_left]⟩


theorem recover {p q} (hk : c.Koszul p q) (d : i.SubquotDense)
    (hi : ∀ A, Tendsto (c.err (i A)) atTop (𝓝 0)) :
    c.RR := by
  have high (X) : Tendsto (c.err X) atTop (𝓝 0) := by
    obtain ⟨A,Z,m,g,hm,hg⟩ := d X
    have hz := (h.err_short hc ⟨hm,m.exact_range,m.range.proj_epic⟩ (hi A)).1
    exact (h.err_short hc ⟨g.ker.incl_monic,g.exact_ker,hg⟩ hz).2
  have euler (w X) : c.err X w = 0 := by
    have h₂ : Tendsto (fun v => c.err X (v+v-w)) atTop (𝓝 0) :=
      (high X).comp (tendsto_atTop_mono' _
        ((eventually_ge_atTop w).mono fun _ hv => le_sub_iff_add_le.mpr
          (add_le_add le_rfl hv)) tendsto_id)
    have ht := ((high X).add (high X)).sub h₂
    rw [add_zero,sub_zero] at ht
    exact tendsto_nhds_unique tendsto_const_nhds
      (ht.congr' ((eventually_ge_atTop w).mono fun _ hv => (h.recur hk X hv).symm))

  refine ⟨fun w X => (h.finite w X).1,fun w X => (h.finite w X).2,?_,
    fun w X => sub_eq_zero.mp (euler w X)⟩
  intro w X
  refine (h.real_le w X).antisymm (R.capacity_le (fun S => ?_))
  have m : ((c.H0 w).map S.incl).Monic :=
    ker_map_monic ((hc w).map_monic S.incl_monic)
  have e := euler w S.obj
  rw [err_def, sub_eq_zero] at e
  rw [← e]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono (h.finite w X).1 ((length H).monic_le m))

end Upper
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
