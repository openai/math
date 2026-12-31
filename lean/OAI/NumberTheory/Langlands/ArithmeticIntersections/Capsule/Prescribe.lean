module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule.Entry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ProfileSides
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SeparationIdentification
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-! Calibration of the kernel and separator criterion -/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule

open Arith Filter _root_.MeasureTheory Set TimeGroup
open scoped Ac Topology

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable [LengthComplete R.G] {l : t.Label G} (ht : t.Valid) (hl : l.Valid)

include ht hl

lemma prescription : Prescription l := by
  intro w hw
  have k := hl.kernel_laws ht hw
  refine ⟨?_, k.sup, ?_, l.earned ht hw⟩
  · intro B s hs
    rw [hl.kernel_fit ht hw (Box.bar_le_profile hs), hl.slot_bar_self ht]
  · intro f g
    have u := k.rdist_le f g
    rw [rdist_eq, Profile.dist_eq] at u
    exact u

lemma separation [T2Space G] (hfull : t.Full) (h : Separation l) : l.Separation := by
  rw [Tape.Label.separation_iff_xi hl ht hfull]
  intro C U k o sub
  obtain ⟨δ,p,hδ⟩ := h C U k o sub
  refine ⟨δ,p,fun x hx hle => ?_⟩
  obtain ⟨c,tc,test⟩ := hδ x hx hle
  refine ⟨c, tc, fun B len => ?_⟩
  obtain ⟨f,ξ,s,u,v,hξ,b⟩ := test B len
  have lim : Tendsto (fun w => (l.source.height w f : EReal) - ↑(w * f.moment))
      atTop (𝓝 ↑ξ) := by
    refine hξ.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with w hw
    rw [l.earned ht hw, neg_neg, mul_right_comm, ← EReal.coe_mul,
      mul_inv_cancel₀ ht.mult_pos.ne', EReal.coe_one, one_mul]
  have finite : ∀ᶠ w in atTop, l.source.height w f ≠ ⊤ := by
    filter_upwards [lim.eventually (gt_mem_nhds (EReal.coe_lt_top ξ))] with w h'
    intro eq
    change _ - _ < (⊤ : EReal) at h'
    rw [eq,EReal.coe_ennreal_top,EReal.top_sub_coe] at h'
    exact lt_irrefl _ h'
  refine ⟨f,ξ,?_,s,u,v,?_,b⟩
  · refine hl.regular_of_frequently ht (Eventually.frequently ?_)
    filter_upwards [finite,eventually_ge_atTop (0:ℝ)] with w h' hw
    exact (Tape.Label.height_ne_top_iff ht hw f).mp h'
  · refine EReal.tendsto_coe.mp (lim.congr' ?_)
    filter_upwards [finite] with w h'
    rw [EReal.coe_sub]
    congr 1
    rw [← EReal.toReal_coe_ennreal, EReal.coe_toReal] <;> simp [h']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule
