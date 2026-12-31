module

public import OAI.NumberTheory.Langlands.LeadingSubobject
public import OAI.NumberTheory.Langlands.ScoreDirectSum
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScore
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Width with respect to a biproduct decomposition

Normalized conventions. P1 `measurements:lem:width`, P2
`fc:probes:permutations`, etc.

* `Score.charge`: split score with given constant on each sector
* `Score.width`: width = sum of negative pairings with charge and opposite charge
* `Score.head`: grade into the sector at an index, for a chosen order
* `Score.support`: linear coefficients majorizing pairing with charges,
  sharp for antitone charges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C] [Measured C] {I : Type*} [Finite I]

namespace Sb

open Combinatorics.Langlands

variable (X : I → C) (o : LinearOrder I)

def headMono : RankMono (Sb (bipro X)) (∀ i, Sb (X i)) where
  toFun U := U.head o
  monotone _ _ := head_mono o
  map_bot := funext (head_bot o)
  map_top := funext (head_top o)
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply U := by
    let := Fintype.ofFinite I
    rw [one_mul, rk_pi]
    exact (len C).sum_sb_head U o

@[simp] theorem scale_headMono : (headMono X o).scale = 1 := rfl

theorem headMono_apply (U : Sb (bipro X)) : headMono X o U = U.head o := rfl

end Sb

namespace Score

variable [LengthComplete C] {X : I → C} (F : Score (Sb (bipro X)))

def charge (X : I → C) (x : I → ℝ) : Score (Sb (bipro X)) :=
  .direct fun i => .constant (x i)

@[simp] theorem ge_charge (X : I → C) (x : I → ℝ) (t : ℝ) :
    (charge X x).ge t = Sb.face X {i | t ≤ x i} := by
  classical
  rw [charge, ge_direct, Sb.face]
  congr 1

@[simp] theorem gt_charge (X : I → C) (x : I → ℝ) (t : ℝ) :
    (charge X x).gt t = Sb.face X {i | t < x i} := by
  classical
  rw [charge, gt_direct, Sb.face]
  congr 1
  funext i
  by_cases h : t < x i <;> simp [h]

def width (x : I → ℝ) : ℝ :=
  -F.npair (charge X x) - F.npair (charge X (-x))

variable (o : LinearOrder I)

def head (i : I) : Score (Sb (X i)) :=
  ((Sb.headMono X o).mapScore F).coord i

def support (i : I) : ℝ :=
  (F.head o i).mean / len C (bipro X)

@[simp] theorem ge_head (i : I) (t : ℝ) :
    (F.head o i).ge t = (F.ge t).head o i := rfl

@[simp] theorem gt_head (i : I) (t : ℝ) :
    (F.head o i).gt t = (F.gt t).head o i := by
  simp [head, Sb.headMono_apply]

theorem pi_head : pi (F.head o) = (Sb.headMono X o).mapScore F := rfl

@[simp] theorem head_direct (G : ∀ i, Score (Sb (X i))) (i : I) :
    (direct G).head o i = G i := by
  apply Score.ext
  funext t
  rw [ge_head, ge_direct, Sb.head_prodPi]

@[simp] theorem head_charge (X : I → C) (x : I → ℝ) (i : I) :
    (charge X x).head o i = constant (x i) :=
  head_direct ..

end Score
end OAI.NumberTheory.Langlands
