module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Binary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveFinite
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunFired
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.RailBasic

/-! # Binary permutations from finite-label lift -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith EN Binary

theorem binary [HaveSun] [HaveFinite] (B : Base) [B.Valid] :
    ∃ P : Palette B.R, P.Valid := by
  obtain ⟨N,G,_,hr⟩ := HaveFinite.exists_glift B
  have hb : N.gen.rate bit = Real.log 2 := by
    rw [hr]
    change Real.log (Nat.card Bool) = _
    simp
  let p := G.gen 1
  let P : Palette B.R := ⟨G.regs 1, p.line⟩
  refine ⟨P, p.rail, ?_, ?_, G.line_clear 1, ?_⟩
  · intro t
    change (G.flag 1 (anchor N.gen bit t)).law = _
    rw [G.law_flag, dist_anchor_zero_sq, hb]
    simp
  · have e : ∀ x y : State N.gen bit, dist (p x) (p y) = dist x y := by
      intro x y
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      simp [p.dist_sq]
    change dist (p (anchor N.gen bit 1)) (p (anchor N.gen bit (-1))) = _
    rw [e, dist_anchor, hb]
    norm_num
  · have im {A} {x : P.Flag A} (h : P.Painted x) : ∃ y : State N.gen A, p y = x := by
      induction h with
      | c A t => exact ⟨anchor N.gen A t,rfl⟩
      | gate _ _ ih =>
        obtain ⟨_,rfl⟩ := ih
        exact ⟨_,p.map_push ..⟩
      | mul _ _ ix iy =>
        obtain ⟨_,rfl⟩ := ix
        obtain ⟨_,rfl⟩ := iy
        exact ⟨_,p.map_tens ..⟩
    intro A x y hx hy
    obtain ⟨a,rfl⟩ := im hx
    obtain ⟨b,rfl⟩ := im hy
    exact ⟨_,_,_,G.pairLaw 1 a b⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
