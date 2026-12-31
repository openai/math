module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FusionDefs
import Mathlib.Tactic.LinearCombination

/-! # Scaling and strictness -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {P : Type*} [AddCommGroup P] [Lattice P] [Module ℝ P]
  [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {w : P →ₗ[ℝ] ℝ} {H : P → P → Prop} {s t : ℝ}

private theorem scale_le {x : P} (hs : s ≤ 1) (hx : 0 ≤ x) : s • x ≤ x := by
  simpa using smul_le_smul_of_nonneg_right hs hx

theorem Fuses.scale {J : P → Prop} (h : Fuses J) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Fuses (fun x => J (s • x)) where
  zero := by rw [smul_zero]; exact h.zero
  mono hx hxy := h.mono (smul_nonneg hs hx) (smul_le_smul_of_nonneg_left hxy hs)
  add hd hx hy := by
    rw [smul_add]
    refine h.add ?_ hx hy
    have x0 := hd.ge.trans inf_le_left
    have y0 := hd.ge.trans inf_le_right
    exact le_antisymm ((inf_le_inf (scale_le hs' x0) (scale_le hs' y0)).trans hd.le)
      (le_inf (smul_nonneg hs x0) (smul_nonneg hs y0))

omit [Lattice P] [IsOrderedAddMonoid P] [PosSMulMono ℝ P] in
private theorem smul_err {ε : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {x y : P} (h : w x < w y + ε) : w (s • x) < w (s • y) + ε := by
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases hs.eq_or_lt with he|hp
  · rw [← he, zero_mul, zero_mul, zero_add]; exact hε
  refine (mul_lt_mul_of_pos_left h hp).trans_le ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left hε.le hs')

theorem PairFusion.scale (h : PairFusion w H)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    PairFusion w (fun x y => H (s • x) (t • y)) where
  left hy := (h.left (smul_nonneg ht hy)).scale hs hs'
  right hx := (h.right (smul_nonneg hs hx)).scale ht ht'
  limit hh := by
    apply h.limit
    intro ε hε
    obtain ⟨a,b,ha,ax,hb,by',aw,bw,he⟩ := hh ε hε
    exact ⟨_, _, smul_nonneg hs ha, smul_le_smul_of_nonneg_left ax hs,
      smul_nonneg ht hb, smul_le_smul_of_nonneg_left by' ht,
      smul_err hε hs hs' aw, smul_err hε ht ht' bw, he⟩

theorem PairFusion.of_shrink (h : PairFusion w H)
    {x y : P} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : ∀ r : ℝ, 0 ≤ r → r < 1 → H (r • x) (r • y)) :
    H x y := by
  apply h.limit
  intro ε hε
  let m := max 0 (max (w x) (w y))
  have hm : 0 ≤ m := le_max_left ..
  let t := ε / (m + ε)
  have hp := add_pos_of_nonneg_of_pos hm hε
  have ht : 0 < t := div_pos hε hp
  have hr : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hp).mpr (le_add_of_nonneg_left hm))
  have hl : 1-t < 1 := sub_lt_self _ ht
  have hw (a : P) (ha : w a ≤ m) : w a < w ((1-t) • a) + ε := by
    rw [map_smul, smul_eq_mul]
    have i : t * w a < ε := calc
      _ < t * (m+ε) := (mul_lt_mul_of_pos_left (ha.trans_lt (lt_add_of_pos_right _ hε)) ht)
      _ = _ := div_mul_cancel₀ _ hp.ne'
    linear_combination i
  exact ⟨_, _, smul_nonneg hr hx, scale_le hl.le hx,
    smul_nonneg hr hy, scale_le hl.le hy,
    hw _ ((le_max_left ..).trans (le_max_right ..)),
    hw _ ((le_max_right ..).trans (le_max_right ..)),
    hxy _ hr hl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP
