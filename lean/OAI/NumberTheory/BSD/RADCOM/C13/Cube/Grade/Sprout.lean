module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Seeds
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Push
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Shoot
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Heat
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Marked

/-!
# From lifted prefixes to low-dispersion partitions
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

variable [EvalTheory]

open OAI.NumberTheory.HeckeWeil.AR

variable [PhaseRF.PushThm] [PhaseRF.PrSlotTheory] [Pen.FamilyService] [Pen.Laws]

namespace Scene

variable {s : Scene} {f : Profile s.G}
    {X XF : HMat ℕ → s.D.G.Cut}

namespace Shoot

variable (h : s.Shoot f X) (l : s.lifts X XF) (p : s.Pad)
include h l

private theorem len_diag :
    len (XF p.b) = p.F.rk - p.factor * f.mass := by
  have eqn := (h.displayLift p l).rank p.famF.zero_mem
  rw [zero_add] at eqn
  rw [eqn, ← p.rk_zLR h.test]; rfl

private theorem degree_diff (i : Fin s.d) (q : Fin 4 → ℚ)
    {x : HMat ℕ} (hx : x.Width s.m.free) (t : ℚ) :
    let y := t • (err s.m i q).sq
    s.F.cutDeg XF (p.b + x + y) - s.F.cutDeg XF (p.b + x) =
      p.F.delta y - t * (p.factor * heat f (-quat q)) := by
  intro y
  have d := h.displayLift p l
  have z := p.fam_zLR h.test
  have deg {u} (hu : u ∈ p.F.dom) :
      s.F.cutDeg XF (p.b + u) = s.D.d (p.F.obj u) - s.D.d ((p.zLR f).obj u) := by
    rw [add_comm]
    exact d.degree z.bun hu
  have hy : y.Width s.m.free := (s.marks.rowErr i q).sq.width.rat_smul t
  have mx := p.famF.mem hx
  have my := p.famF.mem (hx.add hy)
  have zy : (p.zLR f).delta y = t * (p.factor * heat f (-quat q)) := by
    rw [show y = _ from (Rat.cast_smul_eq_qsmul ℝ ..).symm,
      map_smul, smul_eq_mul, p.delta_zLR h.test]
  rw [add_assoc, deg mx, deg my, p.famF.d mx, p.famF.d my,
    z.d (d.dom.subset mx), z.d (d.dom.subset my), map_add, map_add, zy]
  ring

end Shoot

private theorem bound {ε} (u : Tiling s ε) (p : s.Pad)
    {k k' : ℕ → HMat ℕ → s.D.G.Cut} (h : ∀ j, s.Shoot (u.f j) (k j))
    (l : ∀ j, s.lifts (k j) (k' j)) (i j) {x : HMat ℕ} (hx : x.Width s.m.free)
    (t : ℚ) (ht : 0 ≤ t) :
    cellDeg s.F k' j (p.b + x + t • (err s.m i (u.q j)).sq) -
      cellDeg s.F k' j (p.b + x) ≤
      (t : ℝ) * ε ^ 2 * cellLen k' j p.b := by
  rw [cellDeg, cellDeg, cellLen, (h j).len_diag (l _) p, (h _).len_diag (l _) p,
    sub_sub_sub_comm, (h _).degree_diff (l _) p _ _ hx,
    (h _).degree_diff (l _) p _ _ hx]
  have he := (u.close j).heat_le (u.mono (Nat.le_succ j))
  linear_combination mul_le_mul_of_nonneg_left he
    (mul_nonneg (Rat.cast_nonneg (K := ℝ) |>.mpr ht) p.factor_nonneg)

end Scene

public theorem sproutTheory [PhaseRF.KernelTheory] : SproutTheory where
  sprout s ε u X h := by
    choose p fromP shoots using fun j => (h j).shoot (u.test j)
    choose p' lift using fun j => (shoots j).lift
    refine ⟨p, p', fromP, Scene.shoot_chain u shoots, lift, u.lower, ?_⟩
    intro a w ha hw i j _ x hx t ht
    exact Scene.bound u ⟨a,w,ha,hw⟩ shoots lift i j hx t ht

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
