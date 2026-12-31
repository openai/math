module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Roller.Axle
import OAI.NumberTheory.Langlands.BlochKato.SR.Station.Speed
import OAI.NumberTheory.Langlands.BlochKato.SR.Bend

/-!
# Slot array specification

Parameters:
* k: overall number of levels
* l: current level
* n: large parameter
* δ: slot scale exponent
* T: allowed thickness
* v: chosen for total thickness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped RealInnerProductSpace
open Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Reel (R : Spectrum ι) (l δ T v n : ℝ) where
  J : Type
  [finite : Fintype J]
  [ne : Nonempty J]
  card : Fintype.card J ≤ Real.exp (2*δ*n)
  f : J → Age R.G
  tile (u) : R.Tile (f u)
  disjoint (u t) : u ≠ t → ∀ z, f u z = 0 ∨ f t z = 0
  F : Age R.G
  sum : F = ∑ u, f u
  ξ : J → ℝ
  band (u) : (l-6)*n ≤ ξ u ∧ ξ u ≤ (l-5)*n
  color (u) : R.PureColor (f u)
  pitch (u z) : f u z ≠ 0 → |z.1.toAdd + ξ u| ≤ Real.exp (-δ*n)
  thick (u z) : Age.u z * f u z ≤ T
  kernel (u z) : f u z ≠ 0 →
    let K := Real.exp (2*n)
    |R.M.r (f u) z| ≤ K ∧ |R.M.r F z| ≤ K ∧ |R.M.r (F - f u) z| ≤ K
  hm : Age.H F ≤ Real.exp ((l-4)*n)
  vm : Age.V F = v*n

attribute [instance] Reel.finite Reel.ne

def Reels (R : Spectrum ι) : Prop :=
  ∀ (k δ T : ℝ), 8 ≤ k → 0 < δ → δ ≤ 1/100 → 0 < T →
    ∃ v, 0 < v ∧ ∀ l, 8 ≤ l → l ≤ k →
      ∀ᶠ n : ℝ in atTop, ∀ (y : R.M.Space) B, 0 < B → ‖y‖ ≤ Real.exp (2*k*n)*B →
        ∃ A : Reel R l δ T v n, ⟪R.M.vec A.F, y⟫ ≤ Real.exp (-n)*B

namespace Roller

variable {R : Spectrum ι} {D : Deck} {w : D.X → R.M.Space}
variable {j k i : Station D} {left : D.X} {N M B : ℝ}

lemma tone (h : Roller j k i left N M B) (hw : HS.Trace D.d w 0)
    (ha : j.a ≤ 1) (hb : j.b ≤ 1) :
    j.a * ‖j.b • (w (m j k) - w j.z)‖ ≤ 2*M + B := by
  have g : j.miss (m j k) ≤ M := by
    have c := Arc.miss (D := D)
      ⟨_,_,1/2,j.z_mem,k.z_mem,by norm_num,by norm_num⟩ j
    change j.miss (m j k) ≤ (1-1/2)*j.miss j.z + 1/2*j.miss k.z at c
    rw [j.miss_z] at c
    have d : j.miss k.z ≤ 2*M := by
      rw [← h.plus, halfDist_comm]
      exact Station.miss_peer ⟨h.ca.symm,h.cb.symm⟩
    linarith
  have s := j.stable hw (m_mem j k) (Real.sqrt_pos.mpr j.ab_pos)
    (Real.sq_sqrt j.ab_pos.le).symm
  have le : j.a*j.b ≤ Real.sqrt (j.a*j.b) :=
    Real.le_sqrt_of_sq_le (by
      rw [pow_two]
      exact mul_le_of_le_one_right j.ab_pos.le
        ((mul_le_of_le_one_right j.ha.le hb).trans ha))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos j.hb, ← dist_eq_norm, ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right le dist_nonneg) (s.trans ?_)
  rw [mul_assoc]
  have g' : j.a * (j.b * j.S) ≤ B :=
    (mul_le_mul_of_nonneg_left (h.cap.surplus.trans h.debt) j.ha.le).trans
      (mul_le_of_le_one_left h.nn ha)
  linarith

end Roller
end OAI.NumberTheory.Langlands.BlochKato.SR
