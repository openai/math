module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickBasic
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisCore
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus

/-!
# NC evaluation of elementary shears

At any fixed dimension, generator, or fixed dyadic word. These are just
arithmetic operations on coordinates.
-/

public section

open OAI.MathematicalPhysics.NewtonianGravity.NC OAI.MathematicalPhysics.NewtonianGravity.Two

variable {d : ℕ} {α : Type*} {C : Ctx α} {m : Mode}

namespace OAI.MathematicalPhysics.NewtonianGravity.Two


theorem IsDyad.nc {x : ℝ} (hx : IsDyad x) : NCConst x := by
  obtain ⟨k, z, e⟩ := hx
  rw [(eq_div_iff (by positivity)).mpr e]
  intro α C
  nc

theorem DyadPoint.nc {z : PC d} (h : DyadPoint z) : NCConst z := by
  intro α C
  exact .pair (RunsR.pi fun i => (h.1 i).nc.runsR) (RunsR.pi fun i => (h.2 i).nc.runsR)

end OAI.MathematicalPhysics.NewtonianGravity.Two

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.RunsR

@[nc] theorem axisQ (i : Fin d) : RunsR m C (fun _ => eQ i) :=
  (DyadPoint.eQ i).nc.runsR

@[nc] theorem axisP (i : Fin d) : RunsR m C (fun _ => eP i) :=
  (DyadPoint.eP i).nc.runsR

variable {z : α → PC d} {t : α → ℝ}

@[nc] theorem gen_H (hz : RunsR m C z) (g : Gen d) :
    RunsR m C (fun a => g.H (z a)) := by
  cases g <;> simp only [Gen.H] <;> nc

@[nc] theorem gen_X (hz : RunsR m C z) (g : Gen d) :
    RunsR m C (fun a => g.X (z a)) := by
  cases g <;> simp only [Gen.X] <;> nc

@[nc] theorem gen_step (hz : RunsR m C z) (g : Gen d) (ht : RunsR m C t) :
    RunsR m C (fun a => g.step (t a) (z a)) :=
  hz.add (ht.smul (hz.gen_X g))

@[nc] theorem gen_K (hz : RunsR m C z) (g : Gen d) (ht : RunsR m C t) :
    RunsR m C (fun a => g.K (t a) (z a)) := by
  unfold Gen.K dotProduct
  nc

@[nc] theorem word_act {w : Word d} (hz : RunsR m C z) (h : w.Dyadic) :
    RunsR m C (fun a => w.act (z a)) := by
  induction w generalizing z with
  | nil => exact hz
  | cons a _ ih =>
    obtain ⟨ht, hw⟩ := Word.dyadic_cons.mp h
    exact ih (hz.gen_step a.1 ht.nc.runsR) hw

@[nc] theorem word_K {w : Word d} (hz : RunsR m C z) (h : w.Dyadic) :
    RunsR m C (fun a => w.K (z a)) := by
  induction w generalizing z with
  | nil => exact .zero
  | cons a _ ih =>
    obtain ⟨ht, hw⟩ := Word.dyadic_cons.mp h
    exact (hz.gen_K a.1 ht.nc.runsR).add (ih (hz.gen_step a.1 ht.nc.runsR) hw)

end OAI.MathematicalPhysics.NewtonianGravity.NC.RunsR

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Word

variable {w : Word d}

theorem Dyadic.ncAt_act (h : w.Dyadic) (z : PC d) : NCAt w.act z :=
  ⟨w.contDiff_act.contDiffAt.analyticAt, Set.univ, Filter.univ_mem, by
    intro _ _ _ hx _
    exact hx.word_act h⟩

theorem Dyadic.ncAt_K (h : w.Dyadic) (z : PC d) : NCAt w.K z :=
  ⟨w.contDiff_K.contDiffAt.analyticAt, Set.univ, Filter.univ_mem, by
    intro _ _ _ hx _
    exact hx.word_K h⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Word

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.NCAt

variable {w : Word d} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  {z : E → PC d} {x : E}

@[nc] theorem word_act (hz : NCAt z x) (h : w.Dyadic) :
    NCAt (fun a => w.act (z a)) x :=
  (h.ncAt_act _).comp hz

@[nc] theorem word_K (hz : NCAt z x) (h : w.Dyadic) :
    NCAt (fun a => w.K (z a)) x :=
  (h.ncAt_K _).comp hz

end OAI.MathematicalPhysics.NewtonianGravity.NC.NCAt
