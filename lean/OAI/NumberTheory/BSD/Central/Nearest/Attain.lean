module
public import OAI.NumberTheory.BSD.Central.Nearest.Basic
public import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Prob.Degree.Opt

/-!
# Defect attainment

By degree optimization for the negative distance cost.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
open Obj HeckeWeil.AR

variable {C D : Stage} [C.Full] [D.Strict] {F : AddFun C D} [F.Exact] [F.Vol]
variable {X : C.Obj} {x : D.Obj} (l : F.Link X x)

theorem exists_defect (u : x.Cut) : ∃ U, dist (l.cut U) u = l.defect u := by
  let f (U : X.Cut) := dist (l.cut U) u
  have hc : Continuous f := by
    have hi : Isometry l.cut := Isometry.of_dist_eq fun U V =>
      congrArg₂ (· + ·) (l.gap_cut U V) (l.gap_cut V U)
    exact hi.continuous.dist continuous_const
  let score : BSD.Degree X.Cut :=
    { reg := fun _ => True
      d := fun U => f ⊥ - f U
      reg_bot := trivial
      reg_top := trivial
      reg_inf := fun _ _ => trivial
      reg_sup := fun _ _ => trivial
      d_bot := sub_self _
      supermod := by
        intro U V _ _
        rw [sub_add_sub_comm, sub_add_sub_comm _ _ _ (f (_ ⊔ _))]
        refine sub_le_sub_left ?_ _
        unfold f
        rw [cut_inf, cut_sup]
        simpa only [inf_idem, sup_idem] using! d1_sort (l.cut U) (l.cut V) u u
      bdd := ⟨f ⊥, fun _ _ => sub_le_self _ dist_nonneg⟩
      d_eq_zero := fun h => (h trivial).elim }
  have hs : score.Closed := by
    rw [BSD.Degree.closed_iff_levels]
    intro t
    simp only [score, true_and]
    exact isClosed_le continuous_const (continuous_const.sub hc)
  obtain ⟨U, hU⟩ := hs.exists_opt 0
  refine ⟨U, le_antisymm (l.le_defect fun V => ?_) (l.defect_le U u)⟩
  have := score.le_call (x := V) trivial 0
  rw [← hU.eq, zero_mul, zero_mul, sub_zero, sub_zero] at this
  change f ⊥ - f V ≤ f ⊥ - f U at this
  exact (sub_le_sub_iff_left _).mp this

theorem defect_eq_zero {u : x.Cut} : l.defect u = 0 ↔ ∃ U, l.cut U = u := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := l.exists_defect u
    exact ⟨U, dist_eq_zero.mp (hU.trans h)⟩
  · rintro ⟨_,rfl⟩
    exact l.defect_cut _

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
