module

public import OAI.NumberTheory.BSD.C05.Energy.EI
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Fee
public import OAI.NumberTheory.BSD.C11.D.Joint.Part
import OAI.NumberTheory.BSD.C05.Energy.Limit.FeePenalty
import OAI.NumberTheory.BSD.C05.Energy.Limit.StaticAPI
import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint
import OAI.NumberTheory.BSD.Prob.Energy.Area

/-!
# Preserving a scalar optimization problem

To align a scalar channel (test + charges) with a larger-domain scalar
degree: show the larger-domain problem has a maximizer, regular in the
matrix sense. Then this is also a maximizer in the channel. When this
works for all cut charges, calls on intervals agree by penalty.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L]

namespace Degree
open MeasureTheory Penalty

namespace Part

variable {D E : Degree L} (h : D.Part E)
include h

theorem fee {ι : Type*} [Fintype ι] (U : ι → L) (a) :
    (D.fee U a).Part (E.fee U a) :=
  h.addRegular _ _ _ _

theorem call_eq_of_maximizer {F} (hE : E.Maximizer F)
    (hr : ∀ᵐ t, D.reg (cut F t)) : D.call = E.call :=
  h.call_eq_of_ae ((hr.and hE.opt_ae).mono fun _ k => ⟨_,k⟩)

theorem callPart_of_fee (hc : E.RegularUSC)
    (hf : ∀ {ι : Type} [Fintype ι] (U : ι → L), (∀ j, D.reg (U j)) →
      ∀ a : ι → ℝ, 0 ≤ a → (D.fee U a).call = (E.fee U a).call) :
    D.CallPart E := by
  have hp (p : Penalty L) (hu : ∀ x ∈ p, D.reg x) (t : ℝ) :
      D.pressure t p = E.pressure t p := by
    rw [pressure_eq_fee, pressure_eq_fee, hf _ (fun j => hu _ (p.target_mem j)) _ p.weight_nonneg]
  refine ⟨h, ?_⟩
  intro x y hx hy hxy
  funext t
  have hd := h.regularUSC hc
  have l := D.tendsto_pressure_pair hx hxy hy (hd.usc _ hx) (hd.usc _ hy) (-t)
  have r := E.tendsto_pressure_pair (h.reg hx) hxy (h.reg hy)
    (hc.usc _ (h.reg hx)) (hc.usc _ (h.reg hy)) (-t)
  rw [neg_neg] at l r
  rw [h.d hx] at l
  refine add_left_cancel (tendsto_nhds_unique (l.congr ?_) r)
  intro R
  rw [hp]
  intro z hz
  simp at hz
  rcases hz with rfl | rfl <;> assumption

end Part
end Degree

namespace Paints.MatrixDegree

variable {P : Paint}
variable (D : MatrixDegree P L) (E : Degree L) (X : P.Swatch)

/-- Test X matches E (possibly larger domain); after arbitrary
nonnegative indicator charges at retained cuts, there is a maximizer
on E that is matrix-regular. -/
structure Aligned : Prop where
  nonneg : 0 ≤ X
  part : (D.view X).Part E
  solves {ι : Type} [Fintype ι] {U : ι → L} (hU : ∀ j, D.reg (U j))
    {a : ι → ℝ} (ha : 0 ≤ a) :
    ∃ F, (E.fee U a).Maximizer F ∧ D.Regular F

variable {D E X}

theorem maximizer_of_fee {ι : Type*} [Fintype ι]
    (h : (D.view X).Part E) (hX : 0 ≤ X) {U : ι → L} {a : ι → ℝ} (ha : 0 ≤ a)
    {F} (hf : (E.fee U a).Maximizer F) (hr : D.Regular F) :
    D.Maximizer (bid X U a) F := by
  refine (D.maximizer_channel (bid_nonneg U hX ha) hr).mp ?_
  have h' : (D.channel (bid X U a)).Part (E.fee U a) := by
    rw [D.channel_bid U hX ha]
    exact h.fee _ _
  exact h'.maximizer hf (hr.channel (bid_nonneg U hX ha))

namespace Aligned

variable (h : D.Aligned E X)
include h

theorem callPart (hc : E.RegularUSC) : (D.view X).CallPart E := by
  refine h.part.callPart_of_fee hc ?_
  intro ι _ U hU a ha
  obtain ⟨F,hf,hr⟩ := h.solves hU ha
  exact (h.part.fee U a).call_eq_of_maximizer hf hr.reg

variable {ι : Type} [Fintype ι] {U : ι → L} (hU : ∀ j, D.reg (U j))
  {a : ι → ℝ} (ha : 0 ≤ a)
include hU ha

theorem attains : D.Attains (bid X U a) := by
  obtain ⟨F,hf,hr⟩ := h.solves hU ha
  exact (maximizer_of_fee h.part h.nonneg ha hf hr).attains

theorem opt_eq : D.opt (bid X U a) = (E.fee U a).probe := by
  obtain ⟨F,hf,hr⟩ := h.solves hU ha
  exact (maximizer_of_fee h.part h.nonneg ha hf hr).eq_opt.symm.trans hf.eq_probe

end Aligned

end Paints.MatrixDegree
end OAI.NumberTheory.BSD
