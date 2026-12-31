module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.River
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carillon
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.RedJoint
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricSolve
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Pitch
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy

/-!
# Upgrading the local rule across a creek of rectangular towers

Lift the *local replies*, not global solutions. Marker cancellation,
being a relation among rational vectors, lifts unconditionally.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {m n : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable {W : World (Chart.little K) w χ.weight}

namespace Scene
variable (h : Scene R W) [RadAPI] [NeZero m]
include h

private theorem kernel_compact (s : Seat R w z) :
    W.E.Compact (s.kernel W m s.box : Set (Pulse W.B (J m))) := by
  change W.E.Compact ((s.kernel W m s.box).toAddSubgroup : Set (Pulse W.B (J m)))
  rw [← h.seat_core,Trestle.core,sup_group]
  have a := h.accord_halves (x := s.x) (y := s.y) s.gently s.slip.nonneg
  exact (queue_stone W m).compact_sup_add
    (a.left.slot_compact ..) (a.right.slot_compact ..)

variable [ActorLaws] [W.B.Scalar] [SMulCommClass K0 W.E.R W.R]

theorem shore_rule (over : Overtone W) (cur : Current W)
    (C : Carillon W z) (hm : 2 ≤ m) :
    LyricRule R (river W m) (C.car hm) := by
  intro s T H hT hH l hl ι _ p a reply b u hu bd cancel k
  by_cases base : Floor s.box
  swap
  · exact (h.rule (C.car hm) s hT hH hl reply hu bd cancel).imp fun g _ base' =>
      (base base').elim
  let x := ∑ i, b i • (a i - (C.car hm).base l)
  have high := fee_large hT hu hH (k := k) (le_trans (by decide) (lyricCost_large _))
  refine (river_lift cur (h.kernel_compact s) base high (x := x) ?_).imp fun _ hg _ => hg

  intro n _ e
  have mn := Nat.le_of_dvd (NeZero.pos n) e
  have hn := hm.trans mn
  obtain ⟨l',hl',el⟩ := dial_lift e hl
  let p' i := whisper (n/m) (p i)
  choose a' reply' using fun i => h.seat_reply s (C.car hn) (p' i) l'
  have cancel' : ∑ i, b i • p' i = 0 := by
    unfold p' whisper
    simp_rw [smul_comm (b _), ← Finset.smul_sum, cancel, smul_zero]
  let x' := ∑ i, b i • (a' i - (C.car hn).base l')
  have comp : spill W e x' - x ∈ s.kernel W m s.box := by
    unfold x x'
    rw [map_sum,← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_zsmul, map_sub, h.base_up over C hm hn e, el, ← smul_sub, sub_sub_sub_cancel_right]
    refine zsmul_mem (h.red_reply s over e (C.chime hm hn e) ?_ (reply' i)) _
    rw [el, show (n/m) • p' i = p i from whisper_cancel
      (Nat.div_pos mn (NeZero.pos m)) (p i)]
    exact reply i

  -- Solve upstairs at half radius before upgrading.
  refine (h.lyric_solve s (C.car hn) hT hH hl' reply' hu bd cancel' _ le_rfl).imp ?_
  rintro g ⟨y,ym,low,err⟩
  have d : spill W e (g • x') - g • x ∈ s.kernel W m s.box := by
    rw [W.E.equivar_linearMap, ← smul_sub]
    exact Submodule.smul_mem _ (W.E.of g) comp
  exact ⟨y,ym,low,by
    have d' := sub_mem (h.spill_joint s e (y := g • x' - y) err) d
    rwa [map_sub,sub_sub_sub_cancel_left] at d'⟩

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
