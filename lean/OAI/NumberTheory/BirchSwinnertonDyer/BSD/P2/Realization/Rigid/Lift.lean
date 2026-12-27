module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Trek
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space

/-!
# Extending the stable subspace to all rectangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol
open scoped ENNReal
variable (R : Realization)

open Box
variable {R} {Z : R.W.arch.Space} {D E : R.Rect} {U : R.sat.C}

def lift (Z : R.W.arch.Space) (D : R.Rect) : (R.V D).arch.Space :=
  ⨅ k, Z.pull (c R.VDiagram D k).arch

theorem lift_test (x : (R.V D).arch.obj U) :
    (lift Z D).part x ↔ ∀ k, Z.part ((c R.VDiagram D k).arch.hom x) := by
  rw [lift,Ban.Space.part_iInf,Part.iInf_apply]
  simp only [Ban.Space.part_pull,Part.preimage_apply]

theorem lift_base : lift Z base = Z := by
  apply Ban.Space.ext
  apply Subobject.part_injective
  ext U x
  change (lift Z base).part x ↔ Z.part x
  rw [lift_test]
  simp

theorem valid_path (U : R.sat.C) {p : Route ℝ Pole} (h : p.Valid D E) :
    BitPath 0 ((h.eval R.VDiagram).arch.over U) := by
  induction p using route_induction generalizing D with
  | empty => rw [Valid.eval_base]; exact .inc _
  | cons i s u ih =>
    rw [Valid.eval_cons]
    exact .comp (.inc (le_update_self.mpr (valid_cons.mp h).1)) (.comp (.proj _) (ih (valid_cons.mp h).2))

private theorem split (x : (R.V D).arch.obj U) :
    ∑ k, (d R.VDiagram D k).arch.hom ((c R.VDiagram D k).arch.hom x) = x := by
  have h := congrArg (fun f => f.arch.hom x) (recovery R.VDiagram D)
  rw [Lat.sum_arch,Ban.sum_hom,RAb.sum_apply] at h
  exact h

theorem lift_map (h : PathStable Z)
    {f : RealMove R U D E} {n} (p : BitPath n f) (hn : n ≤ 1)
    {V} (a : V ⟶ U) {x} (hx : (lift Z D).part x) :
    (lift Z E).part (f.hom a x) := by
  rw [lift_test] at *
  intro j
  rw [← split x, SliceR.Hom.app_sum, RAb.apply_sum]
  refine Finset.sum_induction _ _ (fun _ _ hx => Z.sub.isGroup_part.add hx) Z.part.zero ?_
  intro k _
  exact h ((valid_path U (valid_d D k)).comp (p.comp (valid_path U (valid_c E j))))
    (by omega) a (hx k)

theorem lift_inc (h : PathStable Z) (e : D ≤ E) (x : (R.V D).arch.obj U) :
    (lift Z E).part ((inc R.VDiagram e).arch.hom x) ↔ (lift Z D).part x := by
  refine ⟨fun m => ?_, lift_map h (.inc e) (by decide) (𝟙 U)⟩
  rw [lift_test]
  intro k
  obtain ⟨ret,_⟩ := back_eval R.VDiagram e k
  have s := lift_map h (valid_path U ret.valid) (by decide) (𝟙 U) m
  change (lift Z D).part ((inc R.VDiagram e ≫ ret.valid.eval R.VDiagram).arch.hom x) at s
  rw [ret.retract R.VDiagram e,lift_test] at s
  exact s k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
