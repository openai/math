module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Breeze
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ShieldRule.DisplacementShield

/-!
# Fan from the shield rule
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)}
variable {p : ℕ} [Fact p.Prime] {x y : ℕ} {e : Seam K} {d : Paint K}
variable [SecondCountableTopology K] [Stabilizers K] [HasContact K] [ArtinContact K]

open scoped NNReal

lemma fan (h : F.ShieldRule) : Fan F := by
  intro x y e f ne he hf L U hU hne inc
  obtain ⟨c,hc,P,hP,hval⟩ := breeze he hf hU hne inc
  obtain ⟨_,_,_,he⟩ := he.flip.sash
  obtain ⟨_,_,_,hf⟩ := hf.flip.sash
  have e' := he.smul (by norm_num : (0:ℝ) ≤ 2)
  have f' := hf.smul (by norm_num : (0:ℝ) ≤ 2)
  let a : ℝ≥0 := 1/2
  have ehalf (e : Seam K) : (a:ℝ) • (2:ℝ) • e = e := by
    rw [smul_smul]; norm_num [a]
  refine ⟨c, ?_⟩
  rw [← Seam.seam_flip y x e, ← Seam.seam_flip y x f, ← ehalf e.flip, ← ehalf f.flip]
  refine h ne.symm (by norm_num [a]) e'.nonneg f'.nonneg e'.compact f'.compact ?_
    (smul_nonneg hc (pulse_nonneg hU)) ?_
  · intro z
    rw [Seam.smul_apply, Seam.smul_apply, Seam.flip_apply, Seam.flip_apply]
    by_contra! H
    have w := inc _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul H.1))
      (right_ne_zero_of_mul (right_ne_zero_of_mul H.2))
    rw [mul_inv_cancel,map_one] at w
    exact hne w
  · exact fun X => ⟨P,hP X _ (X.pinPoint_place _),fun y z _ hy hz =>
      hval y z (right_ne_zero_of_mul hy.ne') (right_ne_zero_of_mul hz.ne')⟩
