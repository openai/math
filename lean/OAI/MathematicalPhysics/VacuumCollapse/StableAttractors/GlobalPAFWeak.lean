module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFCodec

-- internal

/-!
# Closed gluing input

Linear right inverse for the linearized constraint map on AF data, at a smooth solution
with positive mass and the weaker weight. First solve with the flat inverse, then correct
the (strongly decaying) error via the inverse from the chart. Bootstrap in regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Global.HK

-- begin internal

open AF AFWeight

namespace AF
open scoped Accelerate FastAdditive AF.FastFD

variable {s : State} {j : ℕ} {a : ℋ ℝ}

theorem Chart.back_dom (h : Chart s) (hs : ∀ i, 12 ≤ i → OK i s) (hj : 12 ≤ j)
    {f : ℋ Rhs} (hf : YDom j f a) : YDom j (h.back f) a := by
  induction j, hj using Nat.le_induction with
  | base => exact h.back_bounded.dom hf
  | succ j hj ih =>
    have hy := ih (hf.yMono (by omega))
    have he := h.err (Nat.le_succ_of_le hj) (hy.yMono hj)
    have hl := ((hs j hj).sLow (h.dom hj hy)).gainY
    apply ((hf.sub he).sub hl).congr
    evt [(hf.yMono (by omega : 12 ≤ j+1)).has] with h0
    have he := h.back_id h0
    rw [D_eq] at he
    nth_rw 1 [← he]
    abel

theorem Chart.weak_solution (h : Chart s) (hs : ∀ i, 12 ≤ i → OK i s) :
    ∃ L : Rhs →ₗ[ℝ] Data,
      (∀ f, (weakY 12).Has f → dphi 0 (full s) (L f) = f ∧ SymData (L f)) ∧
      ∀ j, 12 ≤ j → (weakY j).Bounded (dataSpace .l2 j Decay.weak.d) L := by
  have he := err_linear (hs 12 le_rfl)
  refine ⟨zpot .weak - inc ∘ₗ h.P ∘ₗ h.back ∘ₗ he.lin, ?_, ?_⟩
  · intro f hf
    let t := h.P (h.back (he.lin f))
    change dphi 0 (full s) (zpot .weak f - inc t) = f ∧ SymData (zpot .weak f - inc t)
    have hf' := he.lin_bound.has hf
    have hb := h.back_bounded.has hf'
    refine ⟨?_, (zpot_good _ hf).2.sub ((sym_incAt _ _).mpr (h.sym hb))⟩
    have rz := (zpot_good _ hf).1
    have rt := (states_reg (h.bound.has hb) (by decide)).1
    have hd : D s t = error s f := (h.back_id hf').trans (he.lin_eq hf)
    funext x
    rw [dphi_sub _ _ (rz x).1 (rz x).2 (rt x).1 (rt x).2]
    change _ - D s t x = _
    rw [hd, error, Pi.sub_apply, sub_sub_cancel]
  · intro j hj
    refine RawSpace.bounded_of_dom _ _ fun a f hf => ?_
    have hd := (error_dom (hs j hj) hf).congr
      ((hf.wmono hj le_rfl).has.mono fun [_] h0 => (he.lin_eq h0).symm)
    exact (zpot_dom .weak hj hf).sub
      ((h.dom hj (h.back_dom hs hj hd)).sInc.dataLoosen (by norm_num [Decay.d]))

theorem weak_data_eq :
    weakData (j+2) = dataSpace .l2 j Decay.weak.d := by
  have e : Decay.weak.d - 1 = -3/2 := by unfold Decay.d; norm_num
  unfold weakData dataSpace
  rw [e]
  rfl

theorem weak_source_eq (J) : weakSource J = weakY (J-2) := by
  unfold weakSource weakY
  rw [show Decay.weak.d - 2 = -5/2 by unfold Decay.d; norm_num]

theorem weak_lower {J} (hJ : 22 ≤ J) {f} (hf : (weakSource J).Has f) :
    (weakY 12).Has f := by
  rw [weak_source_eq] at hf
  exact ((RDom.const hf).wmono (by omega) le_rfl).has_std

end AF

-- end internal

namespace AFWeight

public theorem encode_weak {d : AFData} (h : d.Smooth) :
    (∀ J, (weakData J).Has (encode d.data - (fun _ => Mat.one 3, 0))) ∧
    phi 0 (encode d.data) = 0 := /-impl-/ by
  refine ⟨fun J => ?_, (h _).phi_zero le_rfl⟩
  let j := max J 12
  have hd := RDom.const ((h (j+2)).solution (le_max_right ..)).has
  change (weakData J).Has (encode d.data - flatData)
  rw [← d.full_encoded, full, fullAt, add_sub_cancel_left]
  have hm := hd.sInc
  have hk : J ≤ j := le_max_left ..
  exact ⟨((hm.fst.wmono (by omega) le_rfl).wloosen (by norm_num)).has_std,
    ((hm.snd.wmono (by omega) le_rfl).wloosen (by norm_num)).has_std⟩

/-- Linearized right inverse at an asymptotically flat solution. -/
public theorem weak_right_inverse {d : AFData} (h : d.Smooth) (hm : 0 < d.mass) :
    Nonempty (WeakRI (encode d.data)) := /-impl-/ by
  obtain ⟨p⟩ := (h 14).chart hm.ne'
  obtain ⟨L, hL, hb⟩ := p.weak_solution (fun _ hj => ((h _).solution hj).ok hj)
  rw [← d.full_encoded]
  refine ⟨⟨L, ?_, fun hJ _ hy => (hL _ (weak_lower hJ hy)).1,
    fun hJ _ hy => (hL _ (weak_lower hJ hy)).2⟩⟩
  intro J hJ
  obtain ⟨j, rfl⟩ : ∃ j, J = j+2 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [weak_source_eq, weak_data_eq, Nat.add_sub_cancel]
  exact hb j (by omega)

end AFWeight

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
