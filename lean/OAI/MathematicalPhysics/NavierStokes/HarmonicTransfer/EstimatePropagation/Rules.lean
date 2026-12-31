module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Tactic
public import OAI.Analysis.AsymptoticField.Ultrametric
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket

/-!
# Rules for `spend2`
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace HarmonicTransfer.EstimatePropagation

open Analysis.AsymptoticField
open scoped FastPack

attribute [spend_rule 100] norm_zero NormOneClass.norm_one norm_mul_le_of_le
  um_add' um_sub' norm_smul_le_of_le
  IsUltrametricDist.norm_natCast_le_one IsUltrametricDist.norm_intCast_le_one

attribute [spend_rule ↓ 100] norm_neg norm_star norm_fst_le norm_snd_le norm_algebraMap'
  dist_eq_norm

section
variable {E F : Type*} {a b : ℝ}

@[spend_rule 50]
theorem numeral [SeminormedRing E] [NormOneClass E] [IsUltrametricDist E]
    (n : ℕ) [n.AtLeastTwo] : ‖(ofNat(n) : E)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one E n

@[spend_rule 100]
theorem pow [SeminormedRing E] [NormOneClass E] {x : E} (n : ℕ) (hx : ‖x‖ ≤ a) :
    ‖x ^ n‖ ≤ a ^ n :=
  (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)

@[spend_rule 100]
theorem div [NormedField E] {x y : E} (hx : ‖x‖ ≤ a) (hy : ‖y⁻¹‖ ≤ b) :
    ‖x / y‖ ≤ a * b := by
  rw [div_eq_mul_inv]
  exact norm_mul_le_of_le hx hy

attribute [spend_rule 10] norm_inv

@[spend_rule 100]
theorem pair [Norm E] [Norm F] {x : E} {y : F} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖(x, y)‖ ≤ max a b :=
  (Prod.norm_mk ..).trans_le (max_le_max hx hy)

@[spend_rule 100]
theorem maximum {x y : ℝ} (hx : x ≤ a) (hy : y ≤ b) : max x y ≤ max a b :=
  max_le_max hx hy

end

/-! ### Asymptotic scalars -/

attribute [spend_rule 100] norm_cI norm_wave norm_fixed_le
attribute [spend_rule ↓ 100] norm_cre_le norm_cim_le

section
variable [Scale]

@[spend_rule 100]
theorem numeralInv (n : ℕ) [n.AtLeastTwo] : ‖(ofNat(n) : 𝓒)⁻¹‖ = 1 := by
  rw [norm_inv]
  exact (congrArg Inv.inv (norm_natCast_col (NeZero.ne n))).trans inv_one

@[spend_rule ↓ 100]
theorem coeInv (x : 𝓡) : ‖(x : 𝓒)⁻¹‖ = ‖x⁻¹‖ := by
  rw [norm_inv, norm_inv, norm_algebraMap']

end

/-! ### Packet rules -/

attribute [spend_rule 100] Label.norm_im_le

attribute [spend_rule ↓ 100] Pack.norm_apply_le Pack.norm_single Pack.norm_total_le
  Pack.norm_shift_le Pack.norm_part_le TrigonometricField.norm_apply_le TrigonometricField.norm_const
  Packet.norm_ev_le Packet.da_bound

-- Specializations to avoid a unification issue (star) and save repeated
-- instance searches on common operations.

@[spend_rule ↓ 200]
theorem packStar {ι E : Type} [AddCommGroup ι] [NormedCommRing E]
    [IsUltrametricDist E] [CompleteSpace E] [StarRing E] [NormedStarGroup E]
    (x : Pack ι E) : ‖star x‖ = ‖x‖ :=
  norm_star x

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X} {u v : ℝ}

@[spend_rule 200]
theorem smulFldR {r : 𝓡} {x : TrigonometricField b} (hr : ‖r‖ ≤ u) (hx : ‖x‖ ≤ v) :
    ‖r • x‖ ≤ u * v :=
  norm_smul_le_of_le hr hx

@[spend_rule 200]
theorem smulFldC {r : 𝓒} {x : TrigonometricField b} (hr : ‖r‖ ≤ u) (hx : ‖x‖ ≤ v) :
    ‖r • x‖ ≤ u * v :=
  norm_smul_le_of_le hr hx

@[spend_rule 200]
theorem smulPktR {r : 𝓡} {x : Packet b} (hr : ‖r‖ ≤ u) (hx : ‖x‖ ≤ v) :
    ‖r • x‖ ≤ u * v :=
  norm_smul_le_of_le hr hx

@[spend_rule 200]
theorem smulPktC {r : 𝓒} {x : Packet b} (hr : ‖r‖ ≤ u) (hx : ‖x‖ ≤ v) :
    ‖r • x‖ ≤ u * v :=
  norm_smul_le_of_le hr hx

variable {x y : Packet b}

@[spend_rule 200]
theorem addPkt (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ v) : ‖x + y‖ ≤ max u v :=
  um_add' hx hy

@[spend_rule 200]
theorem subPkt (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ v) : ‖x - y‖ ≤ max u v :=
  um_sub' hx hy

@[spend_rule 200]
theorem mulPkt (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ v) : ‖x * y‖ ≤ u * v :=
  norm_mul_le_of_le hx hy

@[spend_rule 200]
theorem powPkt (n : ℕ) (hx : ‖x‖ ≤ u) : ‖x ^ n‖ ≤ u ^ n :=
  pow n hx

@[spend_rule 200]
theorem negPkt (hx : ‖x‖ ≤ u) : ‖-x‖ ≤ u :=
  (norm_neg x).trans_le hx

@[spend_rule 60]
theorem numeralPkt (n : ℕ) [n.AtLeastTwo] : ‖(ofNat(n) : Packet b)‖ ≤ 1 :=
  numeral n

end HarmonicTransfer.EstimatePropagation

end

end OAI.MathematicalPhysics.NavierStokes
