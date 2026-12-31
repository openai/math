module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.AX
public import OAI.NumberTheory.Langlands.Degree.OptInterval
public import OAI.NumberTheory.Langlands.FuelProfit
import OAI.NumberTheory.Langlands.FuelPerturb

/-! No bleeding: in a neutral chart adding a charge direction cannot
lower interval optimum if that charge vanishes at both ends and the
total fee has a closed degree model. We use rectangular AX with fence
charges of increasing weight at both ends. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft

open Entangle MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]


theorem rigid {p : L → Prop} {d e : L → ℝ}
    (hd : IsRaw p d) (he : IsRaw p e)
    (h : ∀ x, p x → d x ≤ e x) (ht : d ⊤ = e ⊤)
    (hf : fuel p d < ⊤) (hw : fuel p e ≤ fuel p d) :
    rawProfit p d = rawProfit p e := by
  have ae : (fun t => ENNReal.ofReal (fuelKernel p d t)) =ᵐ[volume]
      (fun t => ENNReal.ofReal (fuelKernel p e t)) := by
    refine ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall fun t => ?_) ?_
      he.measurable_kernel.ennreal_ofReal.aemeasurable ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [fuelKernel, fuelKernel, ht]
      gcongr
      exact hd.profit_le fun x hx =>
        (sub_le_sub_right (h _ hx) _).trans (he.net_le hx _)
    · intro heq
      rw [fuel, heq, ENNReal.mul_top (by norm_num)] at hf
      exact lt_irrefl _ hf
    · exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by finiteness)).mp hw
  refine hd.continuous_profit.ae_eq_iff_eq volume he.continuous_profit |>.mp ?_
  filter_upwards [ae] with t h
  have heq := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (hd.kernel_nonneg _), ENNReal.toReal_ofReal (he.kernel_nonneg _),
    fuelKernel, fuelKernel, ht] at heq
  exact sub_left_inj.mp heq

/-- Axial charges of equal weight at the ends of an interval. -/
def bar (a b : L) (r : ℝ) (d : L → ℝ) (x : L) :=
  d x + r * (rk (x ⊓ a) + rk (x ⊓ b))

theorem bar_finite {p : L → Prop} (hb : p ⊥) (ht : p ⊤)
    {d : L → ℝ} (hd : ∀ x, p x → d x ≤ 0) (h0 : d ⊥ = 0) (h1 : d ⊤ = 0)
    (a b : L) {r : ℝ} (hr : 0 ≤ r) :
    IsRaw p (bar a b r d) ∧ fuel p (bar a b r d) < ⊤ := by
  have h x (hx : p x) : bar a b r d x ≤ 2 * r * rk x := by
    rw [bar]
    nlinarith [hd x hx, rk_mono (inf_le_left (a := x) (b := a)),
      rk_mono (inf_le_left (a := x) (b := b))]
  have P := IsRaw.of_slope_bound hb ht (by simp [bar,h0]) h
  refine ⟨P,P.fuel_lt_top_of_bounds h (fun x hx => ?_)⟩
  refine le_trans ?_ (mul_nonneg (by positivity)
    (sub_nonneg.mpr (rk_mono le_top)))
  rw [bar,bar,top_inf_eq,top_inf_eq,h1,sub_nonpos]
  exact add_le_add (hd x hx) (mul_le_mul_of_nonneg_left
    (add_le_add (rk_mono inf_le_right) (rk_mono inf_le_right)) hr)

variable {ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]
  {c : Chart L ι} {κ : Fin 2 → ℝ}
  (ax : AX c κ 0)
  (X : Probes ι I) (Y : Probes ι J)
  {a b : L} (ha : c.reg a) (hb : c.reg b)

include ax ha hb

omit [CutOK L] in
theorem weight (hya : c.d Y.test a = 0) (hyb : c.d Y.test b = 0) {r} (hr : 0 ≤ r) :
    (fuel c.reg (bar a b r (c.d X.test))).toReal ≤
      (fuel c.reg (bar a b r (c.d (X.test + Y.test)))).toReal := by
  let u : Fin 2 → L := ![a,b]
  let s : Fin 2 → Lor (I × J) := fun _ => (r,0,0)
  let P := (c.packet κ 0 X Y).charge u s
  unfold Chart.d at hya hyb
  have hp : P.e = 0 := by
    simp [P, Packet.charge, u, s, Fin.sum_univ_two, Lor.pair, Chart.packet, Probes.val, hya,
      hyb]
    rfl
  have hl : P.a = bar a b r (c.d X.test) := by
    ext x
    simp [P, Packet.a, Packet.charge, u, s, Fin.sum_univ_two, Chart.packet, Probes.val,
      bar, Chart.d]
    ring
  have hm : P.b = c.d Y.test := by
    ext x
    simp [P, Packet.b, Packet.charge, u, s, Fin.sum_univ_two, Chart.packet, Probes.val, Chart.d]
  have hs : P.a + P.b = bar a b r (c.d (X.test + Y.test)) := by
    ext x
    simp [hl, hm, bar, Chart.d]
    ring
  have h : P.Rect c.reg := ax.rect X Y u s (by intro i; fin_cases i <;> assumption)
    (fun _ => X.allowed_axial Y hr le_rfl)
  have := h 1 one_pos
  rwa [hp, mul_zero, add_zero, one_smul, hs, hl] at this

theorem no_bleed (hya : c.d Y.test a = 0) (hyb : c.d Y.test b = 0)
    (neg : ∀ Z ∈ tests ι, ∀ x, c.reg x → c.d Z x ≤ 0) (top : c.deg ⊤ = 0)
    {D : Degree L} (on : ∀ x, c.reg x → D x = c.d (X.test + Y.test) x)
    {x : L} (hx : c.reg x) (hl : a ≤ x) (hr : x ≤ b) (v) :
    ↑(c.d X.test x + v * rk x) ≤ D.optVal a b v := by
  refine ge_of_tendsto (D.tendsto_fence a b v) ?_
  filter_upwards [eventually_ge_atTop 0] with r h
  have full Z (hZ : Z ∈ tests ι) := bar_finite c.reg_bot c.reg_top (neg Z hZ)
    (by simp [Chart.d,c.deg_bot]) (by simp [Chart.d,top]) a b h
  obtain ⟨d,fd⟩ := full _ X.mem
  obtain ⟨e,fe⟩ := full _ ((tests_cone ι).add X.mem Y.mem)
  have mono z (hz : c.reg z) :
      bar a b r (c.d (X.test + Y.test)) z ≤ bar a b r (c.d X.test) z := by
    unfold bar Chart.d
    rw [map_add]
    exact add_le_add (add_le_of_nonpos_right (neg _ Y.mem z hz)) le_rfl
  have eq := rigid e d mono (by simp [bar,Chart.d,top]) fe
    ((ENNReal.toReal_le_toReal fd.ne fe.ne).mp (weight ax X Y ha hb hya hyb h))
  by_contra! contra
  obtain ⟨m, hlo, hhi⟩ := EReal.exists_between_coe_real contra
  have hh := d.net_le hx (r - v)
  rw [← eq] at hh
  have hbound :
      rawProfit c.reg (bar a b r (c.d (X.test + Y.test))) (r - v) ≤ m + r * rk a := by
    refine e.profit_le fun z hz => ?_
    have hm := (iSup_le_iff.mp hlo.le) z
    rw [Degree.reward, Degree.fence, on z hz, ← EReal.coe_add, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff, gap, gap, inf_comm a z] at hm
    unfold bar
    linarith
  rw [EReal.coe_lt_coe_iff] at hhi
  rw [bar, inf_eq_right.mpr hl, inf_eq_left.mpr hr] at hh
  linarith
