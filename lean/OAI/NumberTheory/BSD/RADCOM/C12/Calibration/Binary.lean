module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Rigidity
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Marks
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Dispersion
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Height
import Mathlib.Tactic.Module

/-! # Binary domination for quaternion readings -/

open CategoryTheory

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {s : Z → ℍ} {c : CalBase D a I Z}
  {L : c.FineLabel} {d : c.Condition} {g : Gauges c.S Z}

variable [CubeLaw]

open AG.Space

private theorem pic_aux (c : CalBase D a I Z) (x : I → ℤ) (n k : ℤ) :
    ((k • c.unaryLine x).pull c.left +
      ((-(k*n*(n+1))) • c.unaryLine x).pull c.right).pic =
    (k • ((n+1) • c.pairLine x ((-n) • x) -
      n • c.pairLine x ((-(n+1)) • x))).pic := by
  simp only [AG.Line.pull_zsmul, unaryLine, pairLine, mark_zsmul, Hom.comp_zsmul,
    ← AG.Line.pull_comp, map_add, map_zsmul, map_sub, AG.Line.pic_pull,
    Curve.pic_theta_add, Curve.pic_theta_zsmul, Curve.pic_poincare_zsmul_right]
  module

private theorem pic (c : CalBase D a I Z) (x : I → ℤ) (n : ℕ) (k : ℤ) :
    ((k • c.unaryLine x).pull c.left +
      ((-(k*n*(n+1))) • c.unaryLine x).pull c.right).pic =
    (k • ((n+1) • c.pairLine x ((-(n:ℤ)) • x) -
      n • c.pairLine x ((-((n:ℤ)+1)) • x))).pic := by
  rw [pic_aux, ← Int.natCast_add_one, natCast_zsmul, natCast_zsmul]

variable [D.Core] [D.C.Linear KB]

public theorem Accounts.binary (ha : Accounts L d g) (hd : d.Good L) (hg : g.Sound s)
    (ρ τ : Setting Z) (x : I → ℤ) {J} (hJ : g.Thick J)
    {k : ℤ} (hk : k = 1 ∨ k = -1) (t) {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hp : g.pair ρ τ (J ×ˢ J) ((fun i => x i), (-(n:ℝ)) • (fun i => (x i : ℝ))) ≤ b)
    (hq : g.pair ρ τ (J ×ˢ J) ((fun i => x i), (-((n:ℝ)+1)) • (fun i => (x i : ℝ))) ≤ b) :
    (D.slope ((d.unary ρ J).obj (k • c.unaryLine x))).dev t ≤
      g.weight J * (6 * (2 * n + 1) * b ^ 2 +
        |k * g.unary ρ J (fun i => x i) ^ 2 - t|) := by
  have u := hd.unary ρ J
  have v := hd.rect ρ τ hJ.meas hJ.meas
  obtain ⟨_,pr⟩ := hd.product ρ τ hJ.meas hJ.meas
  have p (m : ℕ) (hm : m ≠ 1) (y) : (m • c.pairLine x y).HasPencil :=
    Curve.hasPencil_pull_theta _ _ _ hm
  have h := pr.binary v.ex v.neutral u.ex (hd.unary τ J).ex
    (p (n+1) (by omega) _) (p n (by omega) _) hk (pic c x n k) t
  rw [ha.rank hd, ha.rank hd, u.ex.d_zsmul u.neutral (c.unaryLine_mem _), ha.unary,
    mul_left_comm (k:ℝ), ← mul_sub, abs_mul, abs_of_pos hJ.pos] at h
  have aux (m : ℕ) (z : ℤ)
      (hb : g.pair ρ τ (J ×ˢ J) ((fun i => x i), (z:ℝ) • (fun i => (x i : ℝ))) ≤ b) :
      D.d ((d.rect ρ τ J J).obj (m • c.pairLine x (z • x))) ≤
        m * (g.weight J * g.weight J * b ^ 2) := by
    have cast : (fun i => ((z • x) i : ℝ)) = (z:ℝ) • (fun i => (x i : ℝ)) := by
      ext; simp
    rw [v.ex.d_nsmul v.neutral (c.pairLine_mem _ _), ha.rect hd ρ τ hJ.meas hJ.meas,
      Gauges.deg, cast, hg.mass_rect hJ.meas hJ.meas]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (apply_nonneg ..) hb _) (mul_self_nonneg _)) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ hJ.pos
  have hp' := aux (n+1) (-(n:ℤ)) (by push_cast; exact hp)
  have hq' := aux n (-((n:ℤ)+1)) (by push_cast; exact hq)
  refine (h.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hp' hq')
    (by norm_num)) le_rfl)).trans_eq ?_
  rw [Nat.cast_add_one]
  ring

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
