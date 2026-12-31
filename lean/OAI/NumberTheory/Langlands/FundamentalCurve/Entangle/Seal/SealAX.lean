module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.AX
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ProbeLimit
import OAI.NumberTheory.Langlands.ReactorCollect
import OAI.NumberTheory.Langlands.FuelAxial

/-! # Sealing preserves AX -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal

open Filter Topology Chart
open scoped RankMetric Matrix.Norms.Elementwise

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {ι : Type} [Fintype ι]
    {f : Filter ℕ} [f.NeBot] {c d : Chart L ι}
    (h : Seal f c d)
    {K : Type} [Fintype K]

include h

private lemma billed {X} (hx : X ∈ tests ι) (u : K → L) {s : K → ℝ}
    (hs : ∀ i, 0 ≤ s i) :
    fuel c.reg (c.d X + bill u s) = fuel d.reg (d.d X + bill u s) := by
  let := Ranked.metricSpace L
  have c' := (c.raw hx).billed hs u
  have d' := (d.raw hx).billed hs u
  have e : rawProfit c.reg (c.d X + bill u s) = rawProfit d.reg (d.d X + bill u s) := by
    funext t
    refine le_antisymm (c'.profit_le fun x g =>
      le_trans ?_ (d'.net_le (h.reg g) _)) (d'.profit_le fun x g => ?_)
    · exact sub_le_sub (add_le_add (h.le hx g) le_rfl) le_rfl
    obtain ⟨a,ha,q,r⟩ := h.get x g
    have ta : Tendsto a f (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr q
    have cont : Continuous (bill u s) :=
      continuous_finsetSum _ fun i _ =>
        (continuous_rk.comp (continuous_id.inf continuous_const)).mul continuous_const
    exact le_of_tendsto (((r X).add ((cont.tendsto _).comp ta)).sub
      (((continuous_rk.tendsto _).comp ta).const_mul t))
      (.of_forall fun n => c'.net_le (ha n) t)
  unfold fuel fuelKernel
  simp only [e, Pi.add_apply]
  rw [show c.d X ⊤ = d.d X ⊤ by rw [Chart.d,Chart.d,h.total]]

public lemma w {X} (hx : X ∈ tests ι) : c.w X = d.w X := by
  have e := h.billed hx (K := Unit) ⊤ (s := 0) (fun _ => le_rfl)
  rw [show bill (⊤ : Unit → L) 0 = 0 by ext; simp [bill],add_zero,add_zero] at e
  exact e

public lemma ax {κ e} (g : AX c κ e) : AX d κ e where
  coeff := g.coeff
  sym := g.sym
  finite X hx := by rw [← h.w hx]; exact g.finite X hx
  rect {I J} _ _ x y := by
    let := Ranked.metricSpace L
    intro K _ u r hu hr t ht
    choose a ha m b using fun k => h.get _ (hu k)
    let v n k := a k n
    have tv : Tendsto v f (𝓝 u) :=
      tendsto_pi_nhds.mpr (fun k => tendsto_iff_dist_tendsto_zero.mpr (m k))
    have ev : Tendsto (fun n => ((c.packet κ e x y).charge (v n) r).e)
        f (𝓝 ((d.packet κ e x y).charge u r).e) := by
      simp only [packet,Packet.charge]
      refine (tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ?_)).add
        ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).div_const 2)
      · have cp : Continuous (Lor.pair (r i)) := by unfold Lor.pair; fun_prop
        refine (cp.tendsto _).comp ?_
        exact (b i _).prodMk_nhds ((b i _).prodMk_nhds (tendsto_pi_nhds.mpr fun _ => b i _))
      · exact ((continuous_rk.tendsto _).comp
          ((tendsto_pi_nhds.mp tv i).inf_nhds (tendsto_pi_nhds.mp tv j))).mul_const _
    rw [packet_charge_mix,packet_charge_a]
    have fu X (hx : X ∈ tests ι) (s : K → ℝ) (hs : ∀ i, 0 ≤ s i) :
        Tendsto (fun n => (fuel c.reg (c.d X + bill (v n) s)).toReal) f
          (𝓝 (fuel d.reg (d.d X + bill u s)).toReal) := by
      rw [← h.billed hx u hs]
      exact ((continuous_billed hs (g.paid hx)).tendsto _).comp tv
    have cone := tests_cone ι
    refine le_of_tendsto_of_tendsto
      ((fu _ x.mem _ (fun k => (hr k).causal.1)).add (ev.const_mul _))
      (fu _ (cone.add x.mem (cone.smul ht.le y.mem)) _
        (fun k => add_nonneg (hr k).causal.1 (mul_nonneg ht.le (hr k).causal.2.1))) ?_
    apply Eventually.of_forall
    intro n
    have le := g.rect x y (v n) r (fun k => ha k n) hr t ht
    rwa [packet_charge_mix,packet_charge_a] at le

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal
