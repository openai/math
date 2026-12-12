module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.FixedWeight
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # Displacement -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

variable {I J : Type} [Fintype I] [Fintype J]

open IsUltrametricDist
local notation "O" => ℤ_[2]

-- as Shared.MatrixUltra
lemma small_mul (A : Matrix J I O) (v : I → O) :
    ‖A *ᵥ v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun _ => norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ =>
    (norm_mul_le ..).trans (mul_le_mul A.norm_entry_le_entrywise_sup_norm
      (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _))

lemma shrink (A : Matrix J I O) (v : I → O) : ‖A *ᵥ v‖ ≤ ‖v‖ :=
  (small_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) <|
    (Matrix.norm_le_iff zero_le_one).mpr fun _ _ => PadicInt.norm_le_one _)

lemma quantized {v : I → O} (h : 0 < ‖v‖) :
    ∃ s : ℕ, ‖v‖ = ((2:ℝ)^s)⁻¹ := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp (norm_pos_iff.mp h)
  let : Nonempty I := ⟨i⟩
  obtain ⟨j,m⟩ := Finite.exists_max (fun j => ‖v j‖)
  have q := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr m) (norm_le_pi_norm v j)
  rw [q]
  have h : 0 < ‖v j‖ := h.trans_eq q
  simpa only [_root_.zpow_neg,zpow_natCast,Nat.cast_ofNat] using
    (show ∃ s : ℕ, ‖v j‖ = (↑(2:ℕ):ℝ)^(-(s:ℤ)) from
      ⟨_,PadicInt.norm_eq_zpow_neg_valuation (norm_pos_iff.mp h)⟩)

variable [DecidableEq I]

lemma twice (A : Matrix I I O) (v : I → O)
    (h : ‖A - 1‖ ≤ 1/4) (p : 0 < ‖A *ᵥ v - v‖) :
    ‖(A*A) *ᵥ v - v‖ = (2:ℝ)⁻¹ * ‖A *ᵥ v - v‖ := by
  let x := A *ᵥ v - v
  have u : ‖(2:O) • x‖ = (2:ℝ)⁻¹ * ‖x‖ := by
    rw [norm_smul]
    congr 1
    simpa using (@PadicInt.norm_p 2 _)
  have z : ‖(A - 1) *ᵥ x‖ < ‖(2:O) • x‖ :=
    (small_mul ..).trans_lt <| u ▸ mul_lt_mul_of_pos_right (h.trans_lt (by norm_num)) p
  have d : (A*A) *ᵥ v - v = (A - 1) *ᵥ x + (2:O) • x := by
    unfold x
    rw [sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec,two_smul O]
    abel
  rw [d, norm_add_eq_max_of_norm_ne_norm z.ne, max_eq_right z.le, u]

variable {T : Type*} [Monoid T] {ρ : T →* GL I O}

def WeightStep (ρ : T →* GL I O) (v : I → ℤ) (r : ℕ) :=
  ∃ t, ((2:ℝ)^r)⁻¹ ≤ ‖(ρ t).val *ᵥ (Int.cast ∘ v) - Int.cast ∘ v‖

variable {v : I → ℤ} {r : ℕ}

lemma WeightStep.exactly (h : WeightStep ρ v r) (f : ∀ t, ‖(ρ t).val - 1‖ ≤ 1/4) :
    ∃ t, ‖(ρ t).val *ᵥ (Int.cast ∘ v) - Int.cast ∘ v‖ = ((2:ℝ)^r)⁻¹ := by
  obtain ⟨t,q⟩ := h
  obtain ⟨s,e⟩ := quantized (lt_of_lt_of_le (by positivity) q)
  have l : s ≤ r := by
    rwa [e, inv_le_inv₀ (by positivity) (by positivity), pow_le_pow_iff_right₀ (by norm_num)] at q
  clear q
  induction r, l using Nat.le_induction with
  | base => exact ⟨t,e⟩
  | succ r _ ih =>
    obtain ⟨a,g⟩ := ih
    exact ⟨a * a, by rw [map_mul, Units.val_mul, twice _ _ (f a) (by rw [g]; positivity),
      g,pow_succ,_root_.mul_inv_rev]⟩

lemma WeightStep.mono (h : WeightStep ρ v r) {s} (l : r ≤ s) : WeightStep ρ v s :=
  let ⟨t,g⟩ := h
  ⟨t,le_trans (by gcongr; norm_num) g⟩

lemma stirs_some (ne : ¬ Whole ρ v) : ∃ r, WeightStep ρ v r := by
  obtain ⟨t,h⟩ := not_forall.mp ne
  obtain ⟨r,g⟩ := quantized (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  exact ⟨r,t,g.ge⟩

omit [Monoid T] in
lemma OrbitSpan.zero {w : T → I → O} {S d} (h : OrbitSpan w S d)
    (z : ∀ t, ‖w t‖ < (d : ℝ)⁻¹) (t) :
    w t = 0 := by
  have : IsEmpty S.s := by
    constructor
    intro i
    let x : S.s → O := Pi.single i 1
    have ne : (0:ℝ) < d := Nat.cast_pos.mpr h.pos
    have small : ‖(d : O) • x‖ < (d : ℝ)⁻¹ := by
      refine Submodule.span_induction (p:= fun y _ => ‖y‖ < (d:ℝ)⁻¹)
        ?_ (by rw [norm_zero]; positivity) ?_ ?_ (h.frame x)
      · rintro _ ⟨a,rfl⟩
        exact (shrink ..).trans_lt (z a)
      · exact fun _ _ _ _ a b => (norm_add_le_max ..).trans_lt (max_lt a b)
      · intro a _ _ ih
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt ih
    have big : (d:ℝ)⁻¹ ≤ ‖(d : O)‖ := by
      rw [←one_div,div_le_iff₀' ne]; exact d_floor d h.pos
    exact big.not_gt (by simpa [x] using (norm_le_pi_norm _ i).trans_lt small)
  rw [← (post_read S _).mpr (h.mem t),
    show read S O *ᵥ w t = 0 from Subsingleton.elim .., mulVec_zero]

lemma TranslateBasis.stirs {C} (p : TranslateBasis ρ C)
    (le : quote (Fintype.card I) C ⌊‖v‖⌋₊ ≤ 2^r) (ne : ¬ Whole ρ v) :
    WeightStep ρ v r := by
  by_contra ns
  obtain ⟨_,d,h,q,-⟩ := p.displacement (rowbox_floor v)
  refine ne fun t => sub_eq_zero.mp (h.zero (fun a => ?_) t)
  exact lt_of_lt_of_le (lt_of_not_ge (fun k => ns ⟨a,k⟩)) <|
    (inv_le_inv₀ (by positivity) (Nat.cast_pos.mpr h.pos)).mpr
      (by exact_mod_cast q.trans le)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
