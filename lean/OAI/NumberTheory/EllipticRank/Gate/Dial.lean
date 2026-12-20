module
public import OAI.NumberTheory.EllipticRank.Housing.Basic
public import OAI.NumberTheory.EllipticRank.Inv.Scale
public import OAI.NumberTheory.RankCircuits.Cash.L

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

structure Dial extends Housing.Env where
  I : Inv.Scale
  N : ℕ
  n : ℕ
  k : ℕ
  d_large : 1000000 ≤ (d : ℝ)
  s_pos : 0 < s
  eps_pos : 0 < eps
  d_N : (d : ℝ) ^ 10000 ≤ N
  G_N : (I.G : ℝ) ^ 10000 ≤ N
  eps_N : (Real.log eps⁻¹) ^ 10000 ≤ N
  N_n : (N : ℝ) ^ 10000 ≤ n
  n_H : (n : ℝ) ≤ I.H
  H_s : I.H ^ 10000 ≤ s⁻¹
  s_z : s⁻¹ ^ 1000 ≤ zmin
  z_M : zmin ≤ M
  M_eps : M ^ (100000 * d) ≤ eps⁻¹
  width_ge : 1 ≤ k * Real.log 2 / n
  width_le : k * Real.log 2 / n ≤ I.G

namespace Dial

variable (d : Dial)

/-- Log modulus / n (register width). -/
def width : ℝ := d.k * Real.log 2 / d.n

theorem N_large : 1000000 ≤ (d.N : ℝ) := by lcash [d.d_large,d.d_N]

theorem n_large : 1000000 ≤ (d.n : ℝ) := by lcash [d.N_large,d.N_n]

theorem H_large : 1000000 ≤ d.I.H := d.n_large.trans d.n_H

theorem k_large : (d.n : ℝ) ≤ d.k := by lcash [d.n_large,d.width_ge]

instance : NeZero d.k := ⟨by cash [d.k_large,d.n_large]⟩
instance : NeZero d.n := ⟨by cash [d.n_large]⟩
instance : NeZero d.N := ⟨by cash [d.N_large]⟩

theorem s_small : d.s ≤ 1 / 1000000 := by lcash [d.H_large,d.H_s,d.s_pos]

theorem M_large : 1000000 ≤ d.M := by lcash [d.s_pos,d.s_small,d.s_z,d.z_M]

theorem M_eps' : d.M ^ 10000 ≤ d.eps⁻¹ := by
  calc
    _ ≤ _ := pow_le_pow_right₀ (by cash [d.M_large]) ?_
    _ ≤ _ := d.M_eps
  cash [d.d_large]

theorem eps_s : d.eps ≤ d.s ^ 1000000 := by
  lcash [d.eps_pos,d.M_eps',d.s_pos,d.s_small,d.s_z,d.z_M]

/-- Half-separation of parity tag centers. -/
def half : ℝ := d.eps / d.s ^ 100

theorem half_range : 0 < d.half ∧ d.half ≤ 1 := by
  constructor
  · exact div_pos d.eps_pos (pow_pos d.s_pos _)
  lcash [d.eps_s,d.s_pos,d.s_small] unfold [half]

end Dial

theorem Dial.valid (d : Dial) : d.toEnv.Valid where
  d_lo := by cash [d.d_large]
  s_pos := d.s_pos
  s_hi := by lcash [d.d_large,d.d_N,d.N_n,d.n_H,d.H_s,d.s_pos]
  z_lo := by simpa [one_div,inv_pow] using d.s_z
  m_lo := d.z_M
  eps_pos := d.eps_pos
  eps_hi := by lcash [d.M_large,d.M_eps',d.eps_pos]
