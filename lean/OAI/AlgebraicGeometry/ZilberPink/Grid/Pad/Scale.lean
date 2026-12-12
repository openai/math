module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Action
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Certified

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}

open Matrix ComplexAPI

omit [BandRules M] in
lemma scalar_det_ne {z : ★ ℂ} (ne : z ≠ 0) {I : Type} [Fintype I] [DecidableEq I] :
    (z • (1 : Matrix I I (★ ℂ))).det ≠ 0 := by
  simp [pow_ne_zero _ ne]

variable {z w : ★ ℂ} (hz : z ≠ 0)

section
variable {I : Type} [FrameIx I] [Finite I]

@[simp] theorem scale_one (X : b.Orb I) : scale 1 X = X := by
  classical
  rw [scale_eq_play,one_smul,play_one]

include hz

theorem scale_mul (hw : w ≠ 0) (X : b.Orb I) :
    scale (z*w) X = scale z (scale w X) := by
  classical
  let := Fintype.ofFinite I
  rw [scale_eq_play,scale_eq_play,scale_eq_play, ← play_mul (scalar_det_ne hz)
    (scalar_det_ne hw),smul_mul,one_mul,mul_smul]

theorem scale_comm (hw : w ≠ 0) (X : b.Orb I) :
    scale z (scale w X) = scale w (scale z X) := by
  rw [← scale_mul hz hw,mul_comm,scale_mul hw hz]

theorem scale_inv_scale (X : b.Orb I) : scale z⁻¹ (scale z X) = X := by
  rw [← scale_mul (inv_ne_zero hz) hz,inv_mul_cancel₀ hz,scale_one]

theorem scale_scale_inv (X : b.Orb I) : scale z (scale z⁻¹ X) = X := by
  rw [← scale_mul hz (inv_ne_zero hz),mul_inv_cancel₀ hz,scale_one]

theorem gap_scale (X Y : b.Orb I) : gap (scale z X) (scale z Y) = gap X Y := by
  classical
  let := Fintype.ofFinite I
  rw [scale_eq_play,scale_eq_play,gap_play (scalar_det_ne hz)]

theorem ht_scale (X : b.Orb I) :
    tally (scale z X) = tally X + 2 * Nat.card I * stamp k (cnorm z) := by
  classical
  let := Fintype.ofFinite I
  rw [scale_eq_play,ht_play (scalar_det_ne hz),det_smul,det_one,mul_one,cnorm_pow,
    ← stamp, stamp_pow (cnorm_pos hz).ne', Nat.card_eq_fintype_card, mul_assoc]

theorem scale_le_scale {X Y : b.Orb I} : scale z X ≤ scale z Y ↔ X ≤ Y := by
  rw [← gap_zero,gap_scale hz,gap_zero]

theorem scale_mono : Monotone (scale (b := b) (I := I) z) :=
  fun _ _ => (scale_le_scale hz).mpr

def scaleIso (hz : z ≠ 0) : b.Orb I ≃o b.Orb I where
  toFun := scale z
  invFun := scale z⁻¹
  left_inv := scale_inv_scale hz
  right_inv := scale_scale_inv hz
  map_rel_iff' := scale_le_scale hz

theorem scale_sup (X Y : b.Orb I) : scale z (X ⊔ Y) = scale z X ⊔ scale z Y :=
  (scaleIso hz).map_sup ..

theorem scale_inf (X Y : b.Orb I) : scale z (X ⊓ Y) = scale z X ⊓ scale z Y :=
  (scaleIso hz).map_inf ..

theorem le_scale_inv {X Y : b.Orb I} : X ≤ scale z⁻¹ Y ↔ scale z X ≤ Y :=
  (scaleIso hz).le_symm_apply

theorem scale_inv_le {X Y : b.Orb I} : scale z⁻¹ Y ≤ X ↔ Y ≤ scale z X :=
  (scaleIso hz).symm.le_symm_apply.symm

theorem scale_compare (hw : w ≠ 0) (h : stamp k (cnorm z) ≤ stamp k (cnorm w))
    (X : b.Orb I) : scale z X ≤ scale w X := by
  rw [← scale_inv_le hw,← scale_mul (inv_ne_zero hw) hz]
  refine scale_le (mul_ne_zero (inv_ne_zero hw) hz) ?_ X
  rw [← stamp_subpower b.huge_k (cnorm_pos (mul_ne_zero (inv_ne_zero hw) hz)),
    cnorm_mul, cnorm_inv, stamp_mul (inv_ne_zero (cnorm_pos hw).ne') (cnorm_pos hz).ne',
    stamp_inv]
  linarith only [h]

theorem scale_eq (hw : w ≠ 0) (h : stamp k (cnorm z) = stamp k (cnorm w))
    (X : b.Orb I) : scale z X = scale w X :=
  (scale_compare hz hw h.le X).antisymm (scale_compare hw hz h.ge X)

theorem scale_self (h : stamp k (cnorm z) = 0) (X : b.Orb I) : scale z X = X := by
  simpa using scale_eq hz one_ne_zero (by simpa) X

theorem conj_scale (X : b.Orb I) : conj (scale z X) = scale z (conj X) := by
  classical
  let := Fintype.ofFinite I
  rw [scale_eq_play,conj_play (scalar_det_ne hz)]
  have e : (z • (1 : Matrix I I (★ ℂ))).map star = star z • 1 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [e, ← scale_eq_play]
  exact scale_eq (by simpa) hz (by simp) _

end

include hz

theorem play_scale {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {g : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (X : b.Orb I) :
    play g (scale z X) = scale z (play g X) := by
  rw [scale_eq_play,scale_eq_play, ← play_mul hg (scalar_det_ne hz),
    ← play_mul (scalar_det_ne hz) hg, mul_smul_comm,mul_one,smul_mul,one_mul]

theorem play_smul {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {g : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (X : b.Orb I) :
    play (z • g) X = scale z (play g X) := by
  rw [scale_eq_play, ← play_mul (scalar_det_ne hz) hg, smul_mul, one_mul]

theorem scale_tensor {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J]
    (X : b.Orb I) (Y : b.Orb J) :
    scale z (tensor X Y) = tensor (scale z X) (scale z Y) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [scale_eq_play,scale_eq_play,scale_eq_play,
    ← play_tensor (scalar_det_ne hz) (scalar_det_ne hz)]
  congr 1
  ext (i|i) (j|j) <;> simp [Matrix.one_apply]

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
