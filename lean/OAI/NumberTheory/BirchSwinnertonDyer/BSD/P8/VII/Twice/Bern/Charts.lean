module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Bern.Boxes

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Bern


private def sp := Tree.leaf (.surface false)
private def sn := Tree.leaf (.surface true)
private def p (l : Fin 4) := Tree.leaf (.coord l false)
private def n (l : Fin 4) := Tree.leaf (.coord l true)

local infix:55 " ⋄ " => Tree.node

-- Depth 7, 19 terminal boxes.
private def tree0 :=
  ((((p 2 ⋄ (p 0 ⋄ (p 2 ⋄ p 0))) ⋄ p 0) ⋄
    (((p 2 ⋄ p 3) ⋄ (((p 2 ⋄ p 1) ⋄ p 1) ⋄ (p 3 ⋄ (p 0 ⋄ p 1)))) ⋄ (p 0 ⋄ sn))) ⋄
   (((n 3 ⋄ p 1) ⋄ p 1) ⋄ p 1))

private theorem cert0 : good 0 tree0 = true := by decide +kernel

-- Depth 10, 46 terminal boxes.
private def tree1 :=
  ((((n 1 ⋄ (sp ⋄ (sp ⋄ (sp ⋄ p 0)))) ⋄
     (n 1 ⋄ (p 3 ⋄ ((sp ⋄ ((p 0 ⋄ (sp ⋄ p 0)) ⋄ p 0)) ⋄ sp)))) ⋄
    (p 0 ⋄ (sp ⋄ ((p 0 ⋄ sp) ⋄ p 0)))) ⋄
   (((((p 0 ⋄ (p 2 ⋄ p 0)) ⋄ (p 0 ⋄ (p 0 ⋄ sn))) ⋄ (n 3 ⋄ p 1)) ⋄
     ((((p 3 ⋄ (p 2 ⋄ sn)) ⋄ p 3) ⋄ ((p 0 ⋄ sn) ⋄ n 2)) ⋄ p 1)) ⋄
    ((((p 0 ⋄ (p 0 ⋄ sn)) ⋄ (p 0 ⋄ (p 0 ⋄ sn))) ⋄ sn) ⋄
     ((((p 0 ⋄ sn) ⋄ p 1) ⋄ p 1) ⋄ sn))))

private theorem cert1 : good 1 tree1 = true := by decide +kernel

-- Depth 10, 50 terminal boxes.
private def tree2 :=
  (((((p 1 ⋄ n 3) ⋄ (((p 1 ⋄ n 0) ⋄ (p 2 ⋄ sp)) ⋄ sp)) ⋄ p 2) ⋄ (sp ⋄ p 2)) ⋄
   ((((p 3 ⋄ ((n 0 ⋄ n 2) ⋄ sp)) ⋄ ((p 3 ⋄ (sp ⋄ p 3)) ⋄ n 2)) ⋄
     (((sp ⋄ p 0) ⋄ ((sp ⋄ ((sp ⋄ p 0) ⋄ ((sp ⋄ p 0) ⋄ p 0))) ⋄ p 0)) ⋄
      ((((n 1 ⋄ p 0) ⋄ p 0) ⋄ p 0) ⋄ p 0))) ⋄
    (((((n 0 ⋄ ((n 0 ⋄ sp) ⋄ (sp ⋄ (sp ⋄ p 1)))) ⋄
        ((sp ⋄ p 2) ⋄ ((sp ⋄ (sp ⋄ p 1)) ⋄ p 1))) ⋄
       (p 2 ⋄ (p 2 ⋄ p 1))) ⋄
      p 1) ⋄
     (n 3 ⋄ p 1))))

private theorem cert2 : good 2 tree2 = true := by decide +kernel

-- Depth 15, 137 terminal boxes.
private def tree3 :=
  ((((((p 1 ⋄ p 0) ⋄ (p 1 ⋄ (p 1 ⋄ (sp ⋄ (p 1 ⋄ sp))))) ⋄
      ((p 3 ⋄ ((p 0 ⋄ (((p 0 ⋄ (p 3 ⋄ (p 0 ⋄ p 3))) ⋄ p 3) ⋄ (p 0 ⋄ n 1))) ⋄ n 1)) ⋄
       (p 3 ⋄
        (((p 3 ⋄ (sp ⋄ (sp ⋄ (n 2 ⋄ sp)))) ⋄
          (n 2 ⋄ (((n 2 ⋄ sp) ⋄ (n 2 ⋄ sp)) ⋄ ((n 2 ⋄ (sp ⋄ p 3)) ⋄ n 0)))) ⋄
         p 3)))) ⋄
     ((p 0 ⋄ ((n 3 ⋄ sp) ⋄ sp)) ⋄
      ((((p 0 ⋄ sp) ⋄ sp) ⋄ sp) ⋄ ((sp ⋄ (sp ⋄ (p 3 ⋄ sp))) ⋄ sp)))) ⋄
    ((((p 3 ⋄ (((p 1 ⋄ sp) ⋄ n 0) ⋄ ((p 1 ⋄ n 0) ⋄ n 0))) ⋄ n 0) ⋄
      ((n 2 ⋄ (n 0 ⋄ (p 3 ⋄ (p 1 ⋄ ((p 3 ⋄ p 1) ⋄ p 1))))) ⋄
       (n 2 ⋄ (((n 0 ⋄ sp) ⋄ n 2) ⋄ n 2)))) ⋄
     (sp ⋄
      (((sp ⋄ (((sp ⋄ (p 3 ⋄ sp)) ⋄ p 2) ⋄ (sp ⋄ (sp ⋄ (p 2 ⋄ sp))))) ⋄ p 2) ⋄
       (sp ⋄ p 0))))) ⋄
   ((((sp ⋄ (sp ⋄ ((sp ⋄ (sp ⋄ (p 3 ⋄ ((sp ⋄ p 0) ⋄ (sp ⋄ p 0))))) ⋄ p 0))) ⋄ p 0) ⋄
     ((p 2 ⋄
       (((((n 1 ⋄ p 0) ⋄ p 2) ⋄
          ((((p 3 ⋄ (p 2 ⋄ (p 2 ⋄ (p 3 ⋄ p 2)))) ⋄ p 3) ⋄ p 0) ⋄ (p 2 ⋄ sn))) ⋄
         p 0) ⋄
        p 0)) ⋄
      p 0)) ⋄
    ((((((n 2 ⋄ p 1) ⋄ sp) ⋄
        (((n 2 ⋄ (p 3 ⋄ ((sp ⋄ (p 3 ⋄ p 0)) ⋄ p 1))) ⋄ p 1) ⋄ n 2)) ⋄
       p 1) ⋄
      ((((sp ⋄ p 1) ⋄ p 0) ⋄ p 1) ⋄ p 1)) ⋄
     ((((((((p 3 ⋄ p 1) ⋄ p 3) ⋄ ((((p 2 ⋄ sn) ⋄ p 2) ⋄ p 1) ⋄ sn)) ⋄ p 1) ⋄ sn) ⋄
        (n 3 ⋄ sn)) ⋄
       p 1) ⋄
      sn))))

private theorem cert3 : good 3 tree3 = true := by decide +kernel

theorem lower_base (index : Fin 4) {x y z : ℝ}
    (hx : |x| ≤ 32) (hy : |y| ≤ 32) (hz : |z| ≤ 32) :
    Lower (frame index 32 x y z) := by
  have hex : ∃ tree, good index tree := by
    fin_cases index
    · exact ⟨_, cert0⟩
    · exact ⟨_, cert1⟩
    · exact ⟨_, cert2⟩
    · exact ⟨_, cert3⟩
  obtain ⟨tree, ht⟩ := hex
  have h {x : ℝ} (hx : |x| ≤ 32) : Holds outer x := by
    simpa [Holds, outer] using abs_le.mp hx
  exact lower_check _ tree .i (h hx) (h hy) (h hz) ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Bern
