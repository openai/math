module

public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.MiddleSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PlanarSpec
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Scale.TripleScale
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
open Triple
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {m : Wedge} {σ : ℝ}

public lemma PFrame.slice_scale (o : PFrame) (hm : o.m.Pos)
    (s ρ h j z) (hs : 0 < σ) :
    o.slice s (σ * ρ) (h / σ ^ 2) (σ * j, z) =
      (dilation σ).rpt o.m (o.slice s ρ h (j, z)) := by
  change (sys o.m 2).write none (o.cut ..) =
    (dilation σ).rpt o.m ((sys o.m 2).write none (o.cut s ρ h j z))
  rw [cut_scale _ _ _ _ _ _ hs, Scale.rpt_write hm (pos_dilation hs), dilation_mass, one_smul,
    Scale.chart_none, Scale.pt_apply, dilation_pos, dilation_vel]
  rfl

lemma dilation_block (hs : 0 < σ) :
    (dilation σ).pos * (dilation σ).energy = 1 := by
  rw [dilation_pos, dilation_energy, mul_inv_cancel₀ (pow_ne_zero _ hs.ne')]

lemma dilation_chart (hm : m.Pos) (hs : 0 < σ) (s : Split) (z : Pt 2) :
    (dilation σ).chart m (some s) (s.change .A m z) =
      s.change .A m ((σ ^ 2 • z.1.1, z.1.2), σ⁻¹ • z.2.1, σ • z.2.2) := by
  have e := Scale.change_chart_some hm (pos_dilation hs) s (s.change .A m z)
  rw [dilation_mass, one_smul, Split.change_change _ _ _ hm, Split.change_self _ hm,
    dilation_block hs, dilation_pos, dilation_vel, inv_inv] at e
  have e' := congrArg (s.change .A m) e
  dsimp only at e'
  rw [Split.change_change _ _ _ hm, Split.change_self _ hm, one_smul] at e'
  exact e'

lemma dilate_div (a b : ℝ) : a / (σ * b) = σ⁻¹ * (a / b) := by
  rw [mul_comm σ, ← div_div, inv_mul_eq_div]

namespace Wedge

public lemma ordinary_scale (D : Wall) (ρ z σ) :
    m.ordinary D (σ * ρ) z = (dilation σ).pt (m.ordinary D ρ z) := by
  rw [ordinary, ordinary, x_mul, y_mul, x'_mul, y'_mul,
    ← inv_mul_eq_div, ← inv_mul_eq_div, mul_smul, mul_smul, mul_smul, mul_smul,
    Scale.pt_apply, dilation_pos, dilation_vel]
  rfl

public lemma wallPhys_scale (hm : m.Pos) (D ρ v) (hs : 0 < σ) :
    m.wallPhys D (σ * ρ) v = (dilation σ).rpt m (m.wallPhys D ρ v) := by
  rw [wallPhys, wallPhys, Scale.rpt_write hm (pos_dilation hs), dilation_mass, one_smul,
    dilation_chart hm hs]
  simp only [atWall, smul_zero]
  rw [mul_pow, mul_smul, dilate_div, mul_smul σ⁻¹]

public lemma toPhys_scale (hm : m.Pos) (ρ z) (hs : 0 < σ) :
    m.toPhys (σ * ρ) z = (dilation σ).rpt m (m.toPhys ρ z) := by
  unfold toPhys
  split
  · exact wallPhys_scale hm _ _ _ hs
  split
  · exact wallPhys_scale hm _ _ _ hs
  rw [ordinary_scale, Scale.rpt_ord hm (pos_dilation hs), dilation_mass, one_smul]

end Wedge

namespace Middle

lemma dilate_spin (hs : 0 < σ) (j c p R : ℝ) :
    (σ * j - c * (σ * p)) / (σ * R) ^ 2 = σ⁻¹ * ((j - c * p) / R ^ 2) := by
  rw [mul_left_comm c, ← mul_sub, mul_pow, sq, mul_assoc, mul_div_mul_left _ _ hs.ne', dilate_div]

public lemma chart_scale (hm : m.Pos) (D j z c) (hs : 0 < σ) :
    chart m D (σ * j) (scale σ z) c =
      (dilation σ).chart m (some D.split) (chart m D j z c) := by
  simp only [chart, scale, dilation_chart hm hs]
  rw [mul_div_assoc, dilate_spin hs, dilate_div (σ := σ), mul_pow]
  simp only [mul_smul, smul_add]

public lemma Root_scale (hm : m.Pos) (D h j z) (hs : 0 < σ) :
    Root m D (h / σ ^ 2) (σ * j) (scale σ z) = Root m D h j z := by
  funext c
  let x := chart m D j z c
  have hd := Scale.chart_mem_chartDom hm (pos_dilation hs) (c := some D.split) (z := x)
  have hk := Scale.K_chart_some hm (pos_dilation hs) D.split h x
  rw [dilation_mass, one_smul] at hd hk
  rw [dilation_block hs, one_mul, dilation_energy, inv_mul_eq_div] at hk
  rw [Root, chart_scale hm _ _ _ _ hs]
  rw [hd, hk]
  rfl

public lemma root_scale (hm : m.Pos) (D h j z) (hs : 0 < σ) :
    root m D (h / σ ^ 2) (σ * j) (scale σ z) = root m D h j z := by
  rw [root, Root_scale hm _ _ _ _ hs]
  rfl

end Middle

public lemma Wedge.middle_scale (hm : m.Pos) (D h j z) (hs : 0 < σ) :
    m.middle D (h / σ ^ 2) (σ * j, Middle.scale σ z) =
      (dilation σ).rpt m (m.middle D h (j, z)) := by
  rw [middle_def, middle_def, Middle.root_scale hm _ _ _ _ hs,
    Middle.chart_scale hm _ _ _ _ hs,
    Scale.rpt_write hm (pos_dilation hs), dilation_mass, one_smul]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
