module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch

/-! Cheapening the reply. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

open Filter Topology

omit [U.CI]

section
omit [DG.RoofLaw] [Probe.PricingAPI]

theorem late : Tendsto t (field b) atBot :=
  fun _ h => enter.mpr (Eventually.mono h fun _ ht _ =>
    Eventually.of_forall fun _ _ i _ _ => i ▸ ht)

/-- Uniformity against request-dependent cost. -/
theorem cheap (r : ℚ → Ask → ℝ) (pos : ∀ t c, 0 < r t c) :
    ∀ᶠ a in field b, a.δ ≤ r a.t a.toAsk := by
  refine enter.mpr (Eventually.of_forall fun t c => ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (pos t c))]
    with δ h a ht hc hδ
  rw [ht, hc, hδ]
  exact h

theorem cheapConst (r : ℝ) (pos : 0 < r) : ∀ᶠ a in field b, a.δ ≤ r :=
  cheap (fun _ _ => r) (fun _ _ => pos)

end

variable (a : b.Spiral) (p : b.Socket)

lemma offers : ∀ _ : b.Socket, b.Offers a.τ :=
  fun p => p.live.offers _ a.gas.attend

include a p

lemma ready : b.o.Ready b.s := ((a.offers p).permit a.w).ready

lemma aperture : 0 < a.τ.a := ((a.offers p).permit a.w).pos

lemma offset : |(a.y:ℝ) - a.t| ≤ a.δ := by
  have h : a.t ≤ a.y :=
    (le_add_of_nonneg_right (mul_pos (a.ready p).bar (a.aperture p)).le).trans a.gas.high
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  exact a.gas.offset

omit a

lemma smallMeter (r : Ask → ℝ) (pos : ∀ c, 0 < r c) (low : ∀ c, r c ≤ 1) :
    ∀ᶠ a in field b, ∀ z : ℝ, |z| ≤ a.δ →
      b.r.meter.Small I a.τ.a z (r a.toAsk) := by
  refine enter.mpr (Eventually.of_forall fun t c => ?_)
  obtain ⟨v, hv, h⟩ := Meter.small_box p.live.rig.1 (pos c) (low c) I.im_pos
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hv)] with δ k a _ i j z l
  subst δ; subst c
  exact h (a.gas.aperture.trans k) (l.trans k) le_rfl

structure Small : Prop where
  eta : a.δ ≤ a.η
  eps : a.δ ≤ a.ε
  zero : b.r.meter.Small I a.τ.a 0 (1/256)
  off : b.r.meter.Small I a.τ.a ((a.y:ℝ) - a.t) (min a.η 1)

lemma small : ∀ᶠ a in field b, a.Small := by
  filter_upwards [cheap (b := b) (fun _ c => c.η) (fun _ c => c.eta),
    cheap (b := b) (fun _ c => c.ε) (fun _ c => c.eps),
    smallMeter p (fun _ => 1/256) (fun _ => by norm_num) (fun _ => by norm_num),
    smallMeter p (fun c => min c.η 1) (fun c => lt_min c.eta one_pos) (fun _ => min_le_right ..)]
    with a i j k l
  exact ⟨i,j,k 0 (by simpa using a.pos.le), l _ (a.offset p)⟩
