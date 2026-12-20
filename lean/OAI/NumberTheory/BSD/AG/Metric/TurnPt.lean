module

public import OAI.NumberTheory.BSD.Dyad

/-!
## Quarter-turn on the square torus

Multiplication by i for the auxiliary curve.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC

/-- Quarter-turn. -/
def turnPt : Pt →+ Pt where
  toFun P := Pt.coord.symm (-(Pt.coord P).2, (Pt.coord P).1)
  map_zero' := by simp
  map_add' P Q := by
    apply Pt.coord.injective
    simp [add_comm]

lemma coord_turnPt (P : Pt) :
    Pt.coord (turnPt P) = (-(Pt.coord P).2, (Pt.coord P).1) :=
  Pt.coord.apply_symm_apply _

@[simp] lemma turnPt_turnPt (P : Pt) : turnPt (turnPt P) = -P := by
  apply Pt.coord.injective
  simp [coord_turnPt]
  rfl

@[simp] lemma norm_turnPt (P : Pt) : ‖turnPt P‖ = ‖P‖ := by
  rw [← Pt.norm_coord P, ← Pt.norm_coord (turnPt P), coord_turnPt, Prod.norm_def, Prod.norm_def,
    norm_neg, max_comm]

lemma turnPt_pr (z : Z) : turnPt (pr z) = pr (Z.mk (-Z.v z) (Z.u z)) := by
  apply Pt.coord.injective
  simp [coord_turnPt, coord_pr]

def turnDyad : Dyad →+ Dyad where
  toFun P := ⟨turnPt P, by
    obtain ⟨n, hn⟩ := P.exists_mem_grid
    rw [mem_grid] at hn
    refine ⟨n, ?_⟩
    rw [mem_grid, ← map_nsmul, hn, map_zero]⟩
  map_zero' := Subtype.ext (map_zero turnPt)
  map_add' P Q := Subtype.ext (map_add turnPt (P : Pt) (Q : Pt))

@[simp] lemma coe_turnDyad (P : Dyad) : (turnDyad P : Pt) = turnPt P := rfl

@[simp] lemma turnDyad_turnDyad (P : Dyad) : turnDyad (turnDyad P) = -P :=
  Subtype.ext (turnPt_turnPt P)

end OAI.NumberTheory.BSD
