module

public import OAI.NumberTheory.BSD.C07.Spin.Axes
public import OAI.NumberTheory.BSD.C07.Spin.Window
public import OAI.NumberTheory.BSD.AG.Widths.Sq
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.FMat.Order
import Mathlib.Tactic.Module

/-!
# The widths in a single-probe link: algebra

We specify windows, vectors, offsets and the completions of squares.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Spin
open scoped ComplexOrder
open FMat (outer)

theorem rowA : GoodRowIn ab .E a.row := .axis a_mem rfl rfl
theorem rowB : GoodRowIn ab .E b.row := .axis b_mem rfl rfl
theorem rowX : GoodRowIn {x} .E x.row := .axis (by simp) rfl rfl
theorem rowZ : GoodRowIn {z} .E z.row := .axis (by simp) rfl rfl

theorem gwX (d : ℚ) : GoodWidthIn {x} (d • x.sq) :=
  rowX.outer.qsmul uni_x.2 d

/-- Probe diagonal with total width `g` and second width `t`. -/
def probe (t g : ℚ) : Width := (g - t) • a.sq + t • b.sq

theorem gw_probe (t g : ℚ) : GoodWidthIn ab (probe t g) :=
  (rowA.outer.qsmul uni_ab.2 _).add (rowB.outer.qsmul uni_ab.2 _)

theorem probe_add (t g h : ℚ) : probe t g + h • a.sq = probe t (g+h) := by
  unfold probe
  module

theorem pd_sq {v : ℚ} (hv : 0 < v) (i : Axis) : (v • i.sq).PD {i} := by
  rw [i.sq_eq_proj, ← Rat.cast_smul_eq_qsmul ℝ]
  exact FMat.PD.proj.smul (Rat.cast_pos.mpr hv)

theorem psd_sq {v : ℚ} (hv : 0 ≤ v) (r : MarkRow) : (v • outer r).PSD := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact (FMat.PSD.outer r).smul (Rat.cast_nonneg.mpr hv)

namespace Window

variable (w : Window) (t : ℚ)

/-- Width increment targeted with the comparison at parameter `t`.
Add this to the old width. -/
def D : Width := t • (b.sq - x.sq) + w.δ • x.sq + w.N • outer (a.row - x.row)

theorem gw_D : GoodWidthIn abx (w.D t) := by
  refine .add (.add ?_ ((gwX _).mono ab_x.right)) ?_
  · exact ((rowB.outer.mono ab_x.left).sub
      (rowX.outer.mono ab_x.right)).qsmul uni_abx.2 _
  · exact ((rowA.mono ab_x.left).sub (rowX.mono ab_x.right)).outer.qsmul uni_abx.2 _

/-- Actual target width at slice `h`, old width `d`. -/
def tip (d h : ℚ) : Width := d • b.sq + w.D h

theorem tip_eq (d h : ℚ) : w.tip d h = w.D (d+h) + d • x.sq := by
  unfold tip D
  module

theorem gw_tip (d h : ℚ) : GoodWidthIn abx (w.tip d h) := by
  rw [w.tip_eq]
  exact (w.gw_D _).add ((gwX d).mono ab_x.right)

def spine : MarkRow := a.row - w.p t • x.row
def plus : MarkRow := a.row + w.p t • x.row

theorem gw_spine : GoodRowIn abx .E (w.spine t) :=
  (rowA.mono ab_x.left).sub ((rowX.mono ab_x.right).qsmul _)

theorem gw_plus : GoodRowIn abx .E (w.plus t) :=
  (rowA.mono ab_x.left).add ((rowX.mono ab_x.right).qsmul _)

def root : Width := probe t 0 + w.ε t • x.sq

def V (u : ℚ) : Width := w.root t + u • outer (w.spine t)

theorem gw_root : GoodWidthIn abx (w.root t) :=
  ((gw_probe _ _).mono ab_x.left).add ((gwX _).mono ab_x.right)

theorem gw_V (u : ℚ) : GoodWidthIn abx (w.V t u) :=
  (w.gw_root t).add ((w.gw_spine t).outer.qsmul uni_abx.2 _)

theorem V_add_plus (u : ℚ) : w.V t u + u • outer (w.plus t) =
    probe t (2*u) + (w.ε t + 2*u*w.p t ^ 2) • x.sq := by
  simp only [V, root, spine, plus, probe, Axis.sq,
    outer_add, outer_sub, FMat.outer_smul_of_trivial]
  module

theorem Clear.D_eq {w} {t} (hw : Clear w t) : w.D t = w.V t (w.τ t) := by
  have hp : w.N + t ≠ 0 := hw.τ_pos.ne'
  simp only [D, V, root, spine, probe, Axis.sq,
    outer_sub, FMat.outer_smul_of_trivial, crossW_smul_right, ε, p, τ]
  match_scalars <;> (try field_simp) <;> ring

def heat (u : ℚ) : ℚ := w.ε t + u * w.p t ^ 2

def bridge (u : ℚ) : MarkRow := x.row - (u * w.p t / w.heat t u) • a.row

theorem gw_bridge (u : ℚ) : GoodRowIn abx .E (w.bridge t u) :=
  (rowX.mono ab_x.right).sub ((rowA.mono ab_x.left).qsmul _)

namespace Clear

variable {w t} {u : ℚ}

theorem heat_pos (hw : w.Clear t) (hu : 0 < u) : 0 < w.heat t u := by
  have := hw.ε_pos
  unfold heat
  positivity

theorem V_eq (hw : w.Clear t) (hu : 0 < u) :
    w.V t u = probe t (w.c t u) + w.heat t u • outer (w.bridge t u) := by
  have : w.ε t + u * w.p t ^ 2 ≠ 0 := (hw.heat_pos hu).ne'
  simp only [V, root, spine, bridge, heat, c, probe, Axis.sq,
    outer_sub, FMat.outer_smul_of_trivial, crossW_smul_right]
  rw [crossW_comm a.row x.row]
  match_scalars <;> field_simp
  ring

/-- `V` is in the positive definite cone from some good probe width. -/
theorem exists_probe (hw : w.Clear t) (hu : 0 < u) :
    ∃ s g, 0 < g ∧ (w.V t u - probe s g).PD abx := by
  have hu' : 0 < 2*u := by positivity
  let v := w.c t (2*u) / 8
  have hv : 0 < v := div_pos (hw.c_pos hu') (by norm_num)
  refine ⟨t - v, 2*v, by positivity, ?_⟩
  have half : w.V t u = (1/2 : ℚ) • (w.root t + w.V t (2*u)) := by
    unfold V
    module
  have dec : w.V t u - probe (t-v) (2*v) =
      (v • a.sq + v • b.sq + (w.ε t / 2) • x.sq) +
        (w.heat t (2*u) / 2) • outer (w.bridge t (2*u)) := by
    rw [half, hw.V_eq hu']
    unfold root probe
    dsimp only [v]
    module
  rw [dec]
  refine FMat.PD.add_psd ?_
    (((w.gw_bridge t _).outer.qsmul uni_abx.2 _).2)
    (psd_sq (half_pos (hw.heat_pos hu')).le _)
  have hp := (pd_sq hv a).add_union (pd_sq hv b)
  rw [Finset.singleton_union] at hp
  exact hp.add_union (pd_sq (half_pos hw.ε_pos) x)

end Clear

theorem V_step_add :
    w.V t (w.step t) + w.m • (w.step t • outer (w.spine t)) = w.V t (w.τ t) := by
  unfold V step
  match_scalars <;> field_simp
  ring

end Window
end OAI.NumberTheory.BSD.Spin
