module

public import OAI.NumberTheory.Langlands.Digit.FiberAPI

/-!
# Fiber slope, from elementary finite length identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit


namespace Proof

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]

local notation "G" => fiber p M

variable (p M) in
structure LengthLaws : Prop where
  zero {U V : Raw p M} : U ≤ V → boxGap p U V = 0
  chain {U V W : Raw p M} : IsLat U → IsLat V → IsLat W → W ≤ V → V ≤ U →
    boxGap p U W = boxGap p U V + boxGap p V W
  triangle {U V W : Raw p M} : IsLat U → IsLat V → IsLat W →
    boxGap p U W ≤ boxGap p U V + boxGap p V W
  sup (U V : Raw p M) : boxGap p (U ⊔ V) V = boxGap p U V
  inf (U V : Raw p M) : boxGap p U (U ⊓ V) = boxGap p U V
  q (q) (U V : Raw p M) : boxGap p (qshift q U) (qshift q V) = boxGap p U V

variable {U V W : Raw p M}

namespace LengthLaws

lemma slope_nonneg : 0 ≤ slope p M :=
  div_nonneg ENNReal.toReal_nonneg (logP_pos p).le

lemma cost_origin : (G).cost (std p M) = 0 := sub_self _

variable (L : LengthLaws p M)
include L

lemma difference (hU : IsLat U) (hV : IsLat V) (hW : IsLat W) (u : U ≤ W) (v : V ≤ W) :
    boxGap p V U - boxGap p U V = boxGap p W U - boxGap p W V := by
  have h := hU.sup hV
  rw [L.chain hW h hU le_sup_left (sup_le u v),
    L.chain hW h hV le_sup_right (sup_le u v), L.sup U V,
    sup_comm U V, L.sup V U]
  ring

lemma cost_sub (hU : IsLat U) (hV : IsLat V) :
    (G).cost U - (G).cost V = boxGap p V U - boxGap p U V := by
  have hs := isLat_std p M
  have h := (hU.sup hV).sup hs
  have u : U ≤ U ⊔ V ⊔ std p M := le_sup_of_le_left le_sup_left
  have v : V ≤ U ⊔ V ⊔ std p M := le_sup_of_le_left le_sup_right
  change (boxGap p (std p M) U - boxGap p U (std p M)) -
    (boxGap p (std p M) V - boxGap p V (std p M)) = _
  rw [L.difference hU hV h u v,L.difference hU hs h u le_sup_right,
    L.difference hV hs h v le_sup_right]
  ring

lemma cost_anti (hU : IsLat U) (hV : IsLat V) (h : U ≤ V) :
    (G).cost V ≤ (G).cost U := by
  rw [← sub_nonneg,L.cost_sub hU hV,L.zero h,sub_zero]
  exact ENNReal.toReal_nonneg

lemma translate (hU : IsLat U) (q : ℚ) :
    (G).cost (qshift q U) = (G).cost (qshift q (std p M)) + (G).cost U := by
  rw [add_comm, ← sub_eq_iff_eq_add, L.cost_sub (hU.qshift q) ((isLat_std ..).qshift q), L.q,L.q]
  rfl

lemma rational (hU : IsLat U) (q : ℚ) :
    (G).cost (qshift q U) = (G).cost U + q * logP p * slope p M := by
  rw [L.translate hU, add_comm]
  refine congrArg _ ?_
  let f : ℚ →+ ℝ :=
    { toFun r := (G).cost (qshift r (std p M)),
      map_zero' := by rw [qshift_zero,cost_origin],
      map_add' := fun a b => by rw [qshift_add, L.translate ((isLat_std ..).qshift b)] }
  have : f 1 = logP p * slope p M := by
    rw [slope,mul_div_cancel₀ _ (logP_pos p).ne']
    change boxGap p (std p M) (qshift 1 _) - boxGap p (qshift 1 _) (std p M) = _
    rw [L.zero (qshift_le (by norm_num : (0:ℚ) ≤ 1)), sub_zero]
  rw [mul_assoc, ← this]
  change f q = _
  simpa [smul_eq_mul,Algebra.smul_def] using (map_rat_smul f q (1:ℚ))

open Filter
open scoped Topology

lemma cost_shift (hU : IsLat U) (t : ℝ) :
    (G).cost (shift t U) = (G).cost U + t * slope p M := by
  have hs := slope_nonneg (p := p) (M := M)
  let f : ℝ → ℝ := fun s => (G).cost U + s * slope p M
  have cont : Continuous f := by unfold f; fun_prop
  have mono : Monotone f := fun _ _ h => by unfold f; gcongr
  apply le_antisymm
  · apply ge_of_tendsto ((cont.tendsto t).mono_left (nhdsWithin_le_nhds
      (s := Set.Ioi t)))
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨q,hq,hs⟩ := exists_depth_between p (show t < s from hs)
    refine le_trans ?_ (mono hs.le)
    unfold f
    rw [← L.rational hU]
    exact L.cost_anti (hU.qshift q) (hU.shift t) (qshift_le_shift hq.le)
  · apply le_of_tendsto ((cont.tendsto t).mono_left (nhdsWithin_le_nhds
      (s := Set.Iio t)))
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨q,hs,hq⟩ := exists_depth_between p (show s < t from hs)
    refine le_trans (mono hs.le) ?_
    unfold f
    rw [← L.rational hU]
    exact L.cost_anti (hU.shift t) (hU.qshift q) (shift_le_qshift hq.le)

lemma formula (hU : IsLat U) (hV : IsLat V) :
    boxGap p U V = (G).cost V - (G).cost (U ⊔ V) := by
  rw [L.cost_sub hV (hU.sup hV), L.zero (show V ≤ U ⊔ V from le_sup_right), sub_zero,L.sup]

lemma gap_shift (hU : IsLat U) (hV : IsLat V) (t : ℝ) :
    boxGap p (shift t U) (shift t V) = boxGap p U V := by
  rw [L.formula (hU.shift t) (hV.shift t), L.formula hU hV, ← shift_sup,
    L.cost_shift hV,L.cost_shift (hU.sup hV)]
  ring

theorem laws : (G).Laws where
  valid_std := isLat_std ..
  valid_delta t _ h := IsLat.shift h t
  valid_sup := IsLat.sup
  valid_inf := IsLat.inf
  mass_nonneg := slope_nonneg
  gap_nonneg _ _ := ENNReal.toReal_nonneg
  gap_of_le _ _ := L.zero
  gap_triangle := L.triangle
  gap_sup _ _ := L.sup ..
  gap_inf _ _ := L.inf ..
  cost_sub := L.cost_sub
  delta_zero := shift_zero
  delta_antitone _ _ _ := shift_anti
  delta_delta_le := shift_shift_le
  delta_sup := shift_sup
  delta_inf := shift_inf
  gap_delta_delta t _ _ hU hV := L.gap_shift hU hV t
  cost_delta t _ hU := L.cost_shift hU t
  exists_window hU := by
    obtain ⟨a,b,h⟩ := hU
    exact ⟨a,b,h.isLat,L.zero h.2,L.zero h.1⟩

end LengthLaws
end Proof
end OAI.NumberTheory.Langlands.Digit
