module

public import OAI.NumberTheory.Langlands.BlochKato.Quake
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace

/-!
# Euler bill perturbation on cloth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent.Cloth

open Analysis.Langlands

open Section Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {ι : Type}

section

variable {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
    {x : Cloth G E ι}

theorem dist_temp_le (top : rk (⊤ : E) = 1) (a : x.Valid) (j) :
    dist (x.temp j) 0 ≤ x.width j := by
  have n := (a.lift j).1.trans (a.lift j).2
  rw [← sq_le_sq₀ dist_nonneg n, ← (x.frame j).point_zero, temp, CellFrame.dist_sq_point]
  simp only [Pi.zero_apply,sub_zero]
  calc
    _ ≤ ∑ i, rk ((x.frame j).cell i) * (x.width j)^2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
        rw [sq_le_sq,abs_of_nonneg n, abs_le]
        constructor <;> linarith [(a.lift j).1, (a.lift j).2,
          (a.bound j i).1, (a.bound j i).2]) (rk_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,CellFrame.sum_rk_cell,top,one_mul]

theorem v_turn (i) (f) :
    Age.V (Stitch.turn (!i) f) = B.D.deg (B.rel f) i := by
  rw [B.deg_rel]; cases i
  · exact Age.V_check f
  · rfl

variable [Fintype ι]

theorem quakeMass (top : rk (⊤ : E) = 1) (a : x.Valid) (i) :
    (∑ j, B.D.deg (B.rel (x.age j)) i * dist (x.temp j) 0) ≤
      Age.V (x.span i x.width) := by
  rw [span,map_sum,map_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [map_smul,map_smul,v_turn (B:=B),smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (dist_temp_le top a j)
    (B.D.deg_nonneg (map_nonneg B.rel (a.nn j)) i)

end

variable [Scene F] [Gates F] [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
    [Fintype B.Bad] [Fintype ι]
    {C : Cart F} {i : Bool} {x : Cloth G C.Ext ι}

theorem bill_dist (a : C.Meter) (v : x.Valid) (b : x.Backed B)
    {z : Shelf F i} {w w' : Shelf F (!i)}
    (fz : Full z) (fw : Full w) (fw' : Full w') :
    dist (x.bill C (post z w)) (x.bill C (post z w')) ≤
      gapSum w w' * (Age.V (x.span i x.width) + gapSum z 0) :=
  (a.quake _ z w w' b.2.1 (fz.post a.affine fw) (fz.post a.affine fw')).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (quakeMass a.std.top v i) _) (gapSum_nn _ _))

end Descent.Cloth
end OAI.NumberTheory.Langlands.BlochKato
