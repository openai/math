module

public import OAI.NumberTheory.Langlands.ED.Mix.Forecast
public import Mathlib.Topology.Semicontinuity.Basic

/-! # Forecasts pass to limits for strong approximations -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections Filter Topology

variable {R : Arith}

structure Patch.Near (X Y : Patch R) (e : ℝ) : Prop where
  rank : X.rank = Y.rank
  budget {n u q} : X.Budget n u q → Y.Budget n u (q+e)
  le : X.d ≤ Y.d + e
  ge : Y.d ≤ X.d + e

theorem Patch.Near.full {X Y : Patch R} {e : ℝ} (h : X.Near Y e) {u q} (k : X.Full u q) :
    Y.Full u (q + e) :=
  ⟨h.rank.symm.trans k.rank, (EReal.coe_add ..).symm ▸ h.ge.trans (add_le_add_left k.top _)⟩

private theorem le_error {a b : EReal} (r : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ↑(r*ε)) : a ≤ b := by
  have j : Tendsto (fun ε : ℝ => (b, (↑(r*ε) : EReal)))
      (𝓝[>] 0) (𝓝 (b, ↑(r*0))) :=
    tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul r)))
  have k := (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _))
      (.inr (EReal.coe_ne_top _))).tendsto.comp j
  simpa using ge_of_tendsto k (eventually_mem_nhdsWithin.mono h)

namespace Forecast

theorem usc_approx {S : Type} [TopologicalSpace S] {c : S → ℝ} (hc : Continuous c)
    {X : S → Patch R}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ Y : S → Patch R,
      UpperSemicontinuous (fun z => (Y z).d) ∧ ∀ z, (X z).Near (Y z) (c z * ε)) :
    UpperSemicontinuous (fun z => (X z).d) := by
  choose Y usc near using approx
  have e z : (X z).d = ⨅ ε, ⨅ h, (Y ε h z).d + ↑(c z * ε) := by
    refine le_antisymm (le_iInf₂ fun ε h => (near ε h z).le) (le_error (2*c z) fun ε h => ?_)
    refine iInf₂_le_of_le ε h ((add_le_add_left (near ε h z).ge _).trans ?_)
    rw [add_assoc, ← EReal.coe_add, two_mul, add_mul]
  simp_rw [e]
  refine upperSemicontinuous_iInf fun ε => upperSemicontinuous_iInf fun h => ?_
  exact (usc ε h).add'
    (EReal.continuous_coe_iff.mpr (hc.mul continuous_const)).upperSemicontinuous
    (fun z => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _))
      (.inr (EReal.coe_ne_top _)))

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {g : Profile G} {m price : ℝ} {X : TimeGroup G → Patch R} {Y : Patch R}
  {c : TimeGroup G → ℝ}

theorem Exact.approx (hc : Continuous c) (b : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ X' Y', Exact g m price X' Y' ∧
      (∀ z, (X z).Near (X' z) (c z * ε)) ∧ Y.Near Y' (b*ε)) :
    Exact g m price X Y := by
  intro u f hu hf k rank
  refine le_error (m * income g c + b) fun ε he => ?_
  obtain ⟨X',Y',exact',pt,near⟩ := h ε he
  have cont : Continuous (fun z => c z * ε) := hc.mul continuous_const
  have t := exact' (f := fun z => f z + c z * ε) hu (hf.add cont)
    (fun z hz => (pt z).full (k z hz)) (near.rank.symm.trans rank)
  rw [income_add g hf cont, income_mul'] at t
  refine near.le.trans ((add_le_add_left t _).trans ?_)
  rw [← EReal.coe_add, ← EReal.coe_add]
  exact le_of_eq (congrArg _ (by ring))

theorem Cost.approx {k : TimeGroup G → ℝ} {p : ℝ} (hc : Continuous c) (b : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ X' Y', Cost g m price k p X' Y' ∧
      (∀ z, (X z).Near (X' z) (c z * ε)) ∧ Y.Near Y' (b*ε)) :
    Cost g m price k p X Y := by
  intro u f hu hf t
  suffices s : ∀ ε : ℝ, 0 < ε → Y.rank ≤ m * g.mass * u ∧
      Y.d ≤ ↑(u * price + m * income g f + p * (m * g.mass * u - Y.rank)) +
        ↑((m * income g c + b)*ε) from
    ⟨(s 1 one_pos).1, le_error _ (fun ε he => (s ε he).2)⟩
  intro ε he
  obtain ⟨X',Y',cost,pt,near⟩ := h ε he
  have cont : Continuous (fun z => c z * ε) := hc.mul continuous_const
  obtain ⟨r,d⟩ := cost (f := fun z => f z + c z * ε) hu (hf.add cont)
    (fun z hz => (pt z).budget (t z hz))
  rw [income_add g hf cont, income_mul'] at d
  rw [near.rank]
  refine ⟨r, near.le.trans ((add_le_add_left d _).trans ?_)⟩
  rw [← EReal.coe_add, ← EReal.coe_add]
  exact le_of_eq (congrArg _ (by ring))

end Forecast
end OAI.NumberTheory.Langlands.ED.Mix
