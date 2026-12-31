module

public import OAI.NumberTheory.Langlands.BlochKato.Theater.Casting
import OAI.NumberTheory.Langlands.BlochKato.Theater.ProjectClosure
public import OAI.NumberTheory.Langlands.ReelLive
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ReelClosure
import OAI.NumberTheory.Langlands.Reel.Well
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Occupancy

Nonvacuity and arithmetic-instance export for the studio.
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Theater

open FundamentalCurve

/-- At any of the arithmetic script inputs, any width,
there really is a studio in an aligned world. -/
theorem casting (s : Script) (k : ℕ) : Nonempty (Casting s k) := by
  apply withProject
  intro _ _ _ project
  have := s.labels
  suffices ∃ R : Theater s.C s.S, R.Good s.D 1 ∧
      (∀ j, (R j).SplitOK) ∧ ∀ j, Nonempty (Casting s j) from
    this.choose_spec.2.2 k
  apply project s.real s.ready s.quality one_pos (fun j _ => Nonempty (Casting s j))
  intro E _ _ r _ _ _ _ _ _ dual _ _ _ _ _ _ j W valid b _ _ _ _ _ _
  exact ⟨⟨E, r, _, W, b, inferInstance, dual, valid⟩⟩

attribute [local instance] _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine

/-- Arithmetic frequency law is available at every such script. -/
theorem live (s : Script) : s.S.Live := by
  have := s.labels
  have := s.T.rollInput
  exact Roll.Input.live s.ready.records

attribute [local instance] HaveTower.proved

/-- The arithmetic script inputs exist. Thus the script- and width-dependent
assertions about castings have actual instances. -/
theorem script : Nonempty Script := by
  obtain ⟨B, _⟩ := HaveBase.valid
  obtain ⟨T, _⟩ := HaveTower.valid B
  obtain ⟨S, ready, -⟩ := T.exists_play
  obtain ⟨O⟩ := (inferInstance : Nonempty (Origins T.K))
  obtain ⟨ι⟩ := exists_padic_complex_equiv (p := 2)
  obtain ⟨w⟩ := Reel.water ι
  obtain ⟨u, -⟩ := (w.loc 0).exists
  let D : Hub := u.1
  let H := GField.qi
  obtain ⟨C, _, h, -⟩ := T.stock.batch (D := D) (fun i : Empty => i.elim)
    (fun i => i.elim) (fun i => i.elim) O H H H rfl Reel.hue_qi
    Filter.univ_mem 0 (LieQuotient.artin T.K H)
  exact ⟨⟨B, T, O, C, S, D, h.realizes, ready, h.quality⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.Theater
