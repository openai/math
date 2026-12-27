module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Travel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Uniform

/-!
# Estimates for inclusion and projection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 Probe Vol Real

variable {R : Realization} {U V : R.sat.C} {X Y N D E F : R.Rect}
  {A : Finset ℝ} {i : ℝ}

theorem traces_ascend (U : R.sat.C) (h : X ≤ Y) (e : D ≤ E) (s : On A X D) :
    Traces (rise U e) (ascend A U h) := by
  intro V a x z hx hz
  rw [run_ascend h s hx, forget_rise]
  exact ⟨hx.mono e,hz⟩

theorem uniform_ascend (A : Finset ℝ) (U : R.sat.C) (h : X ≤ Y) :
    Uniform 1 1 (ascend A U h) := by
  refine uniform_one ?_ zero_le_one
  intro D E m
  have e : D ≤ E := m.src.fill_eq.ge.trans
    ((fill_mono h (fun _ _ => le_rfl)).trans m.fill_le)
  exact ⟨_,traces_ascend U h e m.src,fun _ _ _ _ _ =>
    le_trans (ocost_mono _ (by positivity))
      ((rise_cost e).le.trans bot_le)⟩

abbrev projectSplit (U : R.sat.C) (h : Box.Split i X Y N) :
    RealMove R U X Y :=
  (h.proj R.VDiagram).arch.over U

theorem forget_splLow (h : Box.Split i X Y N) (z : (R.V X).arch.obj U) :
    forgetBox R X ((splLow h).hom z) =
      forgetBox R Y ((h.proj R.VDiagram).arch.hom z) :=
  forget_rise h.left (𝟙 U) _

/-- Characterization of projection by the complementary split. -/
theorem projection_iff (h : Box.Split i X Y N) (z : (R.V X).arch.obj U) (y) :
    forgetBox R Y ((h.proj R.VDiagram).arch.hom z) = y ↔
      (rGroup R Y).part y ∧ (rGroup R N).part (forgetBox R X z - y) := by
  rw [← forget_splLow]
  have s := splLow_mem h z
  have k : (rGroup R N).part (forgetBox R X z - forgetBox R X ((splLow h).hom z)) := by
    have e : z - (splLow h).hom z = (splLow h.symm).hom z :=
      sub_eq_iff_eq_add'.mpr (RAb.congr_apply (splLow_add h) z).symm
    rw [← (forgetBox R X).app_sub,e]
    exact splLow_mem h.symm z
  exact ⟨by rintro rfl; exact ⟨s,k⟩,
    ((spr R).split h ((rGroup R X).arrow_part z)).unique ⟨s,k⟩⟩

namespace Fork

variable (p : Fork A i X Y N)

private theorem viaSplit (s : Box.Split i D E F)
    (h : ∀ ⦃V⦄ (a : V ⟶ U) ⦃x⦄, through D x →
      through E (run (p.op U) a x) ∧ through F (x - run (p.op U) a x)) :
    Traces (projectSplit U s) (p.op U) := by
  intro V a x z hx hz
  obtain ⟨r,w⟩ := h a hx
  exact ⟨r,(projection_iff s z _).mpr
    ⟨r.realize,by rw [hz, ← realize.app_sub]; exact w.realize⟩⟩

theorem traces (U : R.sat.C) :
    Traces (projectSplit U p.split) (p.op U) :=
  p.viaSplit _ fun _ a _ hx => p.run_here a hx

theorem uniform (U : R.sat.C) (e : Idle A X) :
    Uniform (X.volume+1) 1 (p.op U) := by
  have nn := X.volume_nonneg
  refine uniform_one (active_of_roof (p.carries U) (fun P k => ?_)) (by linarith)
  refine ⟨_,p.viaSplit (p.split_fill P) (fun _ a _ hx => p.run_fill P a hx),
    fun v hv w t ht => ?_⟩
  rw [projectSplit,Ban.ocost_over]
  refine le_trans (ocost_mono _ ?_) (split_cost _ (r:=X.volume+v) ?_ t)
  · apply sub_nonneg.mp; ring_nf; positivity
  · rw [e.volume k,exp_add]
    exact mul_le_mul (by linarith [add_one_le_exp X.volume]) w P.volume_nonneg (exp_pos _).le

end Fork
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
