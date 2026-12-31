module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PairMap
import OAI.NumberTheory.Langlands.BlochKato.Price.Rack

/-! # Extracting a thermal rank from a two-position coupon map -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac NNReal
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K]
variable {s : Set I}

namespace Charge

/-- Binary-patch width (written out here). -/
abbrev pairWidth [DecidableEq I] {P : Pre O K s} (q : Charge P) (i j : I) :=
  Real.log (q.h (P.pair {i, j} P.u P.u)) / Real.log 2

end Charge

namespace Charge

lemma h_gate_iso {P : Pre O K s} (q : Charge P) {i j : s} (d : i ≠ j)
    {X Y : P.venue i} {Z W : P.venue j} (e : IsoA X Y) (f : IsoA Z W)
    (x : P.V) (hx : P.gate i j (spot X) (spot Z) x = x) :
    q.h (P.gate i j (stamp e.hom) (stamp f.hom) x) = q.h x := by
  refine le_antisymm (q.h_gate_le ..) ?_
  refine le_trans ?_ (q.h_gate_le i j (stamp e.inv) (stamp f.inv) _)
  rw [P.gate_mul d, ← stamp_seq, ← stamp_seq, e.hom_inv, f.hom_inv,
    stamp_aid, stamp_aid, hx]

end Charge

namespace PairMap

variable {C : Ac} [Tensor C] {P : Pre O K s} {i j : s}
  {B : TFun C.op (P.venue i)} {A : TFun C (P.venue j)}
  (m : PairMap P i j B A) (q : Charge P)

lemma h_unit : q.h (m.val (aid (tUnit C))) = 1 := by
  rw [m.unit, q.h_gate_iso m.ne, q.unit]
  rw [Pre.gate_apply, spot_unit, spot_unit, P.valid.eu, P.valid.eu]

variable {X Y Z W : C}

lemma h_tensor (f : Mor X Y) (g : Mor Z W) :
    q.h (m.val (f ⊗ₐ g)) = q.h (m.val f) * q.h (m.val g) := by
  rw [m.tensor, q.h_gate_iso m.ne, q.prod]
  rw [spot_tObj, spot_tObj, P.gate_t, m.fit, m.fit]

variable [DecidableEq I]

lemma h_block (f : Mor X Y) (g : Mor Z W) :
    q.h (m.val (bip.map f g)) =
      soft (q.pairWidth i j) (q.h (m.val f)) (q.h (m.val g)) := by
  rw [m.block_price q.h (q.h_gate_le i j)]
  have act : Active s {i.val, j.val} :=
    ⟨by simp, by
      intro a ha
      simp at ha
      rcases ha with rfl|rfl
      · exact i.2
      · exact j.2⟩
  obtain ⟨d, _, t⟩ := q.tag act
  have lives : P.Lives ↑({i.val, j.val} : Finset I) P.u :=
    fun _ _ => P.valid.eu _
  have eq : soft d 1 1 = (2:ℝ)^d := by
    by_cases hd : d = 0
    · simp [soft, hd]
    · simp [soft, hd, one_add_one_eq_two]
  have e : q.pairWidth i j = d := by
    rw [Charge.pairWidth, t _ _ lives lives, q.unit, eq,
      Real.log_rpow (by norm_num), mul_div_cancel_right₀]
    exact (Real.log_pos (by norm_num)).ne'
  rw [e, t]
  · simpa using m.lives f
  · simpa using m.lives g

lemma bin :
    q.h (m.val (aid (bip (tUnit C) (tUnit C)))) = (2:ℝ) ^ q.pairWidth i j := by
  rw [← bip.map_aid, m.h_block, m.h_unit]
  by_cases hw : q.pairWidth i j = 0
  · simp [hw, soft]
  · simp [soft, hw, one_add_one_eq_two]

variable {w : ℝ}

def rate (hw : 0 < w) (e : q.pairWidth i j = w) : Rank C where
  val f := ⟨q.h (m.val f) ^ w⁻¹, Real.rpow_nonneg (q.nn _) _⟩
  zero _ _ := by
    apply Subtype.ext
    change q.h (m.val _) ^ w⁻¹ = 0
    rw [map_zero, q.zero, Real.zero_rpow (inv_ne_zero hw.ne')]
  seq_left f g := by
    rw [m.post]
    exact Real.rpow_le_rpow (q.nn _) (q.act ..) (inv_pos.mpr hw).le
  seq_right f g := by
    rw [m.pre]
    exact Real.rpow_le_rpow (q.nn _) (q.act ..) (inv_pos.mpr hw).le
  block f g := by
    apply Subtype.ext
    change q.h (m.val _) ^ w⁻¹ = q.h (m.val _) ^ w⁻¹ + q.h (m.val _) ^ w⁻¹
    rw [m.h_block, e, soft, ite_eq_right hw.ne', ← Real.rpow_mul, mul_inv_cancel₀ hw.ne', Real.rpow_one]
    exact add_nonneg (Real.rpow_nonneg (q.nn _) _) (Real.rpow_nonneg (q.nn _) _)
  unit := by
    apply Subtype.ext
    change q.h (m.val _) ^ w⁻¹ = 1
    rw [m.h_unit, Real.one_rpow]
  mul f g := by
    apply Subtype.ext
    change q.h (m.val _) ^ w⁻¹ = q.h (m.val _) ^ w⁻¹ * q.h (m.val _) ^ w⁻¹
    rw [m.h_tensor, Real.mul_rpow (q.nn _) (q.nn _)]

lemma h_rate (hw : 0 < w) (e : q.pairWidth i j = w) (f : Mor X Y) :
    q.h (m.val f) = ((m.rate q hw e).val f : ℝ) ^ w := by
  change _ = (q.h (m.val f)^w⁻¹)^w
  rw [← Real.rpow_mul (q.nn _), inv_mul_cancel₀ hw.ne', Real.rpow_one]

end PairMap
end OAI.NumberTheory.Langlands.BlochKato.Price
