module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.PaneRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Activation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Decomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Offset


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

namespace RankProof

open _root_.CategoryTheory CategoryTheory

variable {X : Ribbon} {C : Context}

/-! ## Mirror -/

private lemma factor_mirror (v : Place ℚ) (i) :
    (X.mirror v).factor C i = X.factor C i := by
  by_cases h : i = X.star.root
  · simp [factor, h]
  rw [factor_spectator _ _ (by simpa using h), width_mirror]
  by_cases hl : i ∈ X.star.face
  · have hs := X.mem_leaves.mpr ⟨hl,h⟩
    rw [X.factor_leaf C hs, X.target_leaf hs]
  · rw [X.factor_spectator C hl, X.target_off (fun hi => hl (X.mem_leaves.mp hi).1)]

private lemma density_mirror (v : Place ℚ) :
    (X.mirror v).density C = X.density C := by
  rw [density, density, coeff_mirror, funext (factor_mirror v)]

private lemma reduce (w : Wrd Unit)
    (H : ∀ {C : Context} {X : Ribbon}, X.Valid C → X.coeff = w → X.pane = X →
      ∀ v k l, (X.wide C).dimB v k l = X.density C * max (l-k) 0) :
    Ranked w := by
  intro C X hx hw v k l
  rw [← (hx.mirror_eq v).B k l, ← density_mirror v]
  exact H (hx.mirror v) hw rfl v k l

/-! ## Scalar -/

public lemma scalar : Ranked 1 :=
  reduce 1 Valid.pane_scalar_rank

/-! ## Archimedean -/

public lemma arch (hx : X.Valid C) (k l : ℝ) :
    (X.wide C).dimB (.infinite ratInf) k l = X.density C * max (l-k) 0 := by
  rw [Wide.dimB, ← (hx.mirror_eq _).B k l, ← density_mirror (.infinite ratInf)]
  exact Valid.pane_arch_rank (hx.mirror _) rfl k l

/-! ## Finite -/

open Filter Topology

private lemma inversion (hx : X.Valid C) (c : ℝ)
    (v : FPlace ℚ) (k l : ℝ) :
    (X.wide C).dimB (.finite v) k l =
      ((X.tag (X.coeff.shift c)).wide C).dimB (.finite v) k l := by
  let p : Nat.Primes := v
  obtain ⟨_,_,_,fg,gf⟩ := hx.bare_eq_finite (X.coeff.bare_shift c).symm p k l
  exact le_antisymm
    (C.R.rankA_le_of_scaled_retract (pow_ne_zero _ p.prop.ne_zero) _ _ fg)
    (C.R.rankA_le_of_scaled_retract (pow_ne_zero _ p.prop.ne_zero) _ _ gf)

private lemma rectangle (hx : X.Valid C) (hl : X.leaves = ∅)
    (v : Place ℚ) (k l : ℝ) :
    (X.wide C).dimB v k l = X.density C * max (l-k) 0 := by
  cases v with
  | infinite v =>
    rw [Subsingleton.elim v ratInf]
    exact arch hx k l
  | finite v =>
    rcases le_total l k with h | h
    · rw [Wide.dimB_empty _ h, max_eq_right (sub_nonpos.mpr h), mul_zero]
    rw [max_eq_left (sub_nonneg.mpr h)]
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    let a := X.density C * (2 * X.margin C)
    have t : Tendsto (fun c' => a * Real.exp c') atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.const_mul a)
    apply ge_of_tendsto t
    filter_upwards with c
    rw [inversion hx c]
    refine (Wide.dimB_error ((X.tag (X.coeff.shift c)).isSplit C) (arch (hx.tag _))
      ((X.tag _).floor_le_ceil C) (.finite v) h).trans_eq ?_
    have e : (X.tag (X.coeff.shift c)).density C = X.density C := rfl
    simp [a, ceil, floor, margin, buffer, hl, e, WW.margin_shift]
    ring

public lemma all (w : Wrd Unit) : Ranked w := by
  apply reduce
  intro C X hx hs hl v k l
  exact rectangle hx (by rw [← hl, leaves_pane]) v k l

end RankProof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
