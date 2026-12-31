module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimAll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Stream.AllCharges
import OAI.NumberTheory.Langlands.Surrogate
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-! # Interval convergence and bounded-case conclusion -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {I : Type*} {U : UFrame I}
  {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [CompleteLattice M] [Ranked M]
  {s : I → ℝ} {q : RankLimit U L s M}
  {ι : Type} [Fintype ι] {X Y : Test ι}

private theorem bonus_zero {L : Type*} [Lattice L] [Ranked L] :
    CutTilt.bonus ([] : CutTilt L) = 0 :=
  funext (fun x => CutTilt.bonus_nil x)

namespace Stream

open Optimization.Langlands

variable (S : Stream q ι) [∀ i, CutOK (L i)] [U.CI] [CutOK M]

private theorem cushion (hx : X ∈ tests ι) {a} (ha : Got q S.c S.rest a)
    {ε} (he : 0 < ε) :
    ∃ k, ∀ᶠ i in U.f, Cushion (S.c i).reg ((S.c i).d X) (a i) (ε/s i) k := by
  let z := S.rest.d X (q a)
  have e : S.cap X (q a) = z := S.cap_rate ha.reg hx
  obtain ⟨k,-,u⟩ := S.soft hx a (b := z+ε/2) (by rw [e,EReal.coe_lt_coe_iff]; linarith)
  refine ⟨k, ?_⟩
  filter_upwards [u,(ha.tendsto X).eventually (lt_mem_nhds (by linarith : z-ε/2 < z))]
    with i ui hi
  intro x gx
  apply (ui x gx).trans
  apply add_le_add _ le_rfl
  rw [div_le_iff₀ (S.scale i),add_mul, div_mul_cancel₀ _ (S.scale i).ne']
  linarith

theorem interval (hx : X ∈ tests ι) {a b}
    (ha : Got q S.c S.rest a) (hb : Got q S.c S.rest b)
    (h : ∀ i, a i ≤ b i) (h' : q a ≤ q b) (t : ℝ) :
    Tendsto (fun i => s i * cellProfit (S.c i).reg ((S.c i).d X) (h i) t)
      U.f (𝓝 (cellProfit S.rest.reg (S.rest.d X) h' t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have pos : 0 < ε/4 := by positivity
  obtain ⟨j,cj⟩ := S.cushion hx ha pos
  obtain ⟨k,ck⟩ := S.cushion hx hb pos
  have u := (S.rest.goodRaw hx).surrogate_limit (S.capDegree hx)
    (fun _ g => S.cap_rate g hx) h' ha.reg hb.reg t
  obtain ⟨N,gN,hN⟩ := ((Metric.tendsto_nhds.mp u _ pos).and
    (eventually_ge_atTop (max (j+t) (k-t)).toNNReal)).exists
  rw [Real.toNNReal_le_iff_le_coe,max_le_iff] at hN
  have m := S.covered_price (S.covered hx) hx [(N,a),(N,b)] (by simp [ha.reg,hb.reg]) (t+N)
  have v : Tendsto (fun i =>
      s i * surrogate (S.c i).reg ((S.c i).d X) (a i) (b i) t N) U.f
      (𝓝 (surrogate S.rest.reg (S.rest.d X) (q a) (q b) t N)) := by
    have r := q.tendsto_rk a
    refine (((m.sub (r.const_mul _)).sub (ha.tendsto X)).add (r.const_mul t)).congr ?_
    intro i
    simp [price,atCharge,surrogate]
    ring
  filter_upwards [ha.regular,hb.regular,cj,ck, Metric.tendsto_nhds.mp v _ pos]
    with i ga gb ca cb hi
  rw [Real.dist_eq,abs_lt] at hi gN ⊢
  have hs := (S.scale i).le
  have r := (S.c i).goodRaw hx
  have l := mul_le_mul_of_nonneg_left (r.cell_le_surrogate (h i) ga gb t N) hs
  have g := mul_le_mul_of_nonneg_left
    (r.surrogate_upper (h i) ga gb ca cb hN.1 hN.2) hs
  constructor <;> linarith [div_mul_cancel₀ (ε/4) (S.scale i).ne']

theorem result : LimAll q S.c S.rest where
  toLimPD := S.interior_relax
  closed := S.closed
  attain _ := S.recover
  bot := S.recovery_got S.bot_recovery
  top := S.recovery_got S.top_recovery
  upper X hx a g b hb := by
    have v : S.val X a < b := by
      apply (S.le X a).trans_lt
      rw [S.cap_rate g hx, EReal.coe_lt_coe_iff]
      exact hb
    filter_upwards [(S.tendsto_val X a).eventually (gt_mem_nhds v)] with i hi
    intro gi
    rw [S.on gi,EReal.coe_lt_coe_iff] at hi
    exact hi
  call X hx t := by
    have v := S.covered_price (S.covered hx) hx [] (by simp) t
    simpa [price,atCharge,bonus_zero] using v
  charge _ hx J hj := S.covered_price (S.covered hx) hx J ((J.uses_refMap ..).mpr hj)
  interval _ := S.interval

end Stream
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
