module
public import OAI.NumberTheory.BSD.C11.G.Broadcast
public import OAI.NumberTheory.BSD.C11.G.Pair
public import OAI.NumberTheory.BSD.C11.B.Dye
public import OAI.NumberTheory.BSD.C11.Script.QColumn
public import OAI.NumberTheory.BSD.C05.Energy.Rebase.Defs

/-! # Restricting quaternionic word degrees to a plane -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open Paints HeckeWeil.AR
open scoped Matrix

/-- Broadcast as a real matrix. -/
def lens (J : Type) : Matrix ((J × Fin 2) × Fin 4) (Fin 2) ℝ :=
  LinearMap.toMatrix' ((QCol.realEquiv).toLinearMap.comp (broadcast J))

lemma lens_mulVec (J : Type) (x) :
    lens J *ᵥ x = QCol.realEquiv (broadcast J x) := by
  rw [lens, LinearMap.toMatrix'_mulVec]
  rfl

end OAI.NumberTheory.BSD.C11.G

namespace OAI.NumberTheory.BSD.QDegree
open Paints HeckeWeil.AR C11.G
variable {J : Type} [Fintype J] {L : Type*} [RankLat L]
variable (D : QDegree (J × Fin 2) L) (β : Set.Ioc (0 : ℝ) 1)

/-- Restrict a quaternionic word degree to the plane. -/
def plane : PlaneDegree β L :=
  (D.real β).rebase (lens J)

lemma plane_outer (x) :
    (D.plane β).pp (Herm.outer x) = D.probe (broadcast J x) := by
  rw [plane, MatrixDegree.pp, Plane.sw_outer, MatrixDegree.view_rebase_probe,
    view_real_probe, lens_mulVec, LinearEquiv.symm_apply_apply]

lemma reg_plane : (D.plane β).reg = D.reg := rfl

lemma plane_of_zero {a} (ha : D.d a = 0) : (D.plane β).dm a = 0 := by
  rw [plane, MatrixDegree.dm, MatrixDegree.d_rebase, d_real, ha, map_zero, map_zero]
  rfl

lemma plane_zero {a} (h : ∀ x, (D.probe (broadcast J x)).extd a = 0) :
    (D.plane β).reg a ∧ (D.plane β).dm a = 0 := by
  rw [← (D.plane β).reg_pp (Herm.outer 0), plane_outer, ← Degree.extd_ne_bot, h]
  refine ⟨WithBot.coe_ne_bot, Plane.eq_iff_outer.mpr fun x => ?_⟩
  rw [inner_zero_right, ← (D.plane β).d_pp (Plane.outer_nonneg x), plane_outer]
  have hr : (D.probe (broadcast J x)).reg a := by
    rw [← Degree.extd_ne_bot, h]
    exact WithBot.coe_ne_bot
  apply WithBot.coe_eq_coe.mp
  rw [← Degree.extd_eq _ hr, h, WithBot.coe_zero]

end OAI.NumberTheory.BSD.QDegree

namespace OAI.NumberTheory.BSD.QColumn
open ShaFiniteness Stage C11.G

lemma plane_pair {J : Type} [Fintype J] {C : Stage} [C.Full] {W : C.Obj}
    (D : QColumn (J × Fin 2) W) (β : Set.Ioc (0 : ℝ) 1) (s t : Sheet W) :
    Pairing ((D.d s).plane β) ((D.d t).plane β) ((D.d (s.pair t)).plane β) := by
  refine .mk' fun x => ?_
  rw [QDegree.plane_outer, QDegree.plane_outer, QDegree.plane_outer,
    ← D.d_probe, ← D.d_probe, ← D.d_probe]
  exact ⟨(D.probe _).valid.add s t⟩

end OAI.NumberTheory.BSD.QColumn
