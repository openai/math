module

public import OAI.NumberTheory.BSD.C04.ProbeCore
public import OAI.NumberTheory.BSD.C04.G.I.Round

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real

namespace OAI.NumberTheory.BSD.C04.ProbeGen

variable {E : Geo} {b : GRW}

/-- Width for the reverse propagation step: reciprocal of V,
zero for ignored axes. -/
def w : ProbeGen E b → Fin b.D → ℝ
  | digit .. => Fin.cases 1 (fun _ => 0)
  | shape B c _ s .. => Fin.cases
      (((1 - exp (-B.band.ell)) * B.h / (b.W * (c.F.deg:ℝ)))⁻¹)
      (fun i => b.R * s i)

lemma w_zero_one_le (g : ProbeGen E b) : 1 ≤ g.w 0 := by
  cases g with
  | digit => exact le_rfl
  | shape B c P s hm =>
    simp only [w, Fin.cases_zero]
    have pos : 0 < 1 - exp (-B.band.ell) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr B.band.ell_pos))
    have le : (1 - exp (-B.band.ell)) * B.h ≤ b.W := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-B.band.ell)] :
          1 - exp (-B.band.ell) ≤ B.band.ell)
        B.pos.le).trans hm
    have hd : (1:ℝ) ≤ c.F.deg := by exact_mod_cast c.F.deg_pos
    rw [inv_div, one_le_div (mul_pos pos B.pos)]
    exact le.trans (le_mul_of_one_le_right (by positivity) hd)

lemma w_nonneg (g : ProbeGen E b) (i : Fin b.D) : 0 ≤ g.w i := by
  cases i using Fin.cases with
  | zero => exact zero_le_one.trans g.w_zero_one_le
  | succ i =>
    cases g with
    | digit => simp [w]
    | shape B c P s hm hP hs =>
      simpa only [w, Fin.cases_succ] using mul_nonneg (Nat.cast_nonneg b.R) (hs i)

end OAI.NumberTheory.BSD.C04.ProbeGen
