module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bridge.Joint
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.CaliperCompare
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.MirrorSES
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalDense

/-! Passing to a leg of the comparison. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bridge
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] {C D E : Display k}
  {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
  {Q : Type} [AddCommGroup Q] [Module ℝ Q] [Lattice Q]

variable {L : DisplayMap D C} {R : DisplayMap E C}
  {U : Setup D P} {V : Setup E Q} {W : Setup C Q} {φ : P ≃ₗ[ℝ] Q}

namespace Leg

variable (h : Leg L U W φ)

include h in
theorem pull : W.family.Mapping U.family L := by
  rw [← h.family]
  exact W.family.mapping_restrict _

include h in
theorem up : U.Compare (W.restrict L) (.id D) φ.toLinearMap :=
  ⟨by rw [← h.family]; exact fun _ => Deco.hom_id _, h.across⟩

include h in
theorem down : (W.restrict L).Compare U (.id D) φ.symm.toLinearMap :=
  ⟨h.pull,h.back⟩

variable [Points k] [HaveOmega k] [IsSite C] [IsSite D] [U.Good] [W.Good]

theorem lifted_down {X : D.Test} {t p d}
    (k : W.ext.Lifted (Y := L.obj X) t p d) :
    U.ext.Lifted (Y := X) ((h.pull X).tmap t) (φ.symm p) ((h.pull X).dmap d) := by
  have := h.dense
  exact h.down.cmp.lifted (Y := X) ((Setup.lifted_dense L).mpr k)

theorem lifted_iff {X : D.Test} {t p d} :
    W.ext.Lifted (Y := L.obj X) t p d ↔
      U.ext.Lifted (Y := X) ((h.pull X).tmap t) (φ.symm p) ((h.pull X).dmap d) := by
  refine ⟨h.lifted_down, fun k => ?_⟩
  have := h.dense
  have z := (Setup.lifted_dense L).mp (h.up.cmp.lifted (Y := X) k)
  let a := W.dec (L.obj X)
  let b := U.dec X
  have f : a.Hom b (𝟙 _) := h.pull X
  have g : b.Hom a (𝟙 _) := h.up.mapping X
  change W.ext.Lifted (g.tmap (f.tmap t)) (φ (φ.symm p)) (g.dmap (f.dmap d)) at z
  rw [← f.tmap_comp g, ← f.dmap_comp g, φ.apply_symm_apply] at z
  change W.ext.Lifted (a.hom_id.tmap t) p (a.hom_id.dmap d) at z
  rw [Deco.tmap_id, Deco.dmap_id] at z
  exact z


omit [U.Good] in
theorem bijective : Function.Bijective h.pull.gpull := by
  have := h.dense
  exact h.pull.gpull_bijective (by rw [← h.family]; intro; rfl)

theorem square {x p} :
    W.SquareLifts x p ↔ U.SquareLifts (h.pull.gpull x) (φ.symm p) := by
  have := h.dense
  constructor
  · intro k
    have k' := (k.pull (W.compare_restrict L)).pull h.down
    rw [Deco.Family.Mapping.gpull_comp] at k'
    exact k'
  · intro k
    have k' := k.pull h.up
    rw [Deco.Family.Mapping.gpull_comp] at k'
    change (W.restrict L).SquareLifts ((W.family.mapping_restrict L).gpull x)
      (φ (φ.symm p)) at k'
    rw [φ.apply_symm_apply] at k'
    exact Setup.of_squareLifts_restrict L k'

