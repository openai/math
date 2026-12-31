module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Flat.FlatCube

/-!
# Hilbert–Schmidt reward

Application of the slice energy inequality with orthogonal sensors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS
open Filter
open scoped Topology RealInnerProductSpace

variable {lam c : ℝ} {Lip : ℝ → ℝ} {I : Type}
  {U : UFrame I} {S : I → Slice lam c Lip}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {n : ℕ}

private lemma bessel (w : Fin n → E)
    (ho : ∀ j k, j ≠ k → ⟪w j,w k⟫ = 0) (hn : ∀ j, ‖w j‖ ≤ 1) (z : E) :
    ∑ j, ⟪w j,z⟫^2 ≤ ‖z‖^2 := by
  let a (j) := ⟪w j,z⟫
  let p := ∑ j, a j • w j
  have hp (j) : ⟪w j,p⟫ = a j * ‖w j‖^2 := by
    unfold p
    rw [inner_sum,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    · intro k _ hk; rw [real_inner_smul_right, ho j k hk.symm, mul_zero]
  have hn' : ‖p‖^2 ≤ ∑ j, a j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold p
    rw [sum_inner]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [real_inner_smul_left, hp, ← mul_assoc, ← pow_two]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hn j))

  have hz : ⟪p,z⟫ = ∑ j, a j ^ 2 := by
    simp only [p, a, sum_inner, real_inner_smul_left, pow_two]
  have h := sq_nonneg ‖p-z‖
  rw [norm_sub_sq_real, hz] at h
  change ∑ j, a j ^ 2 ≤ _
  linarith only [h,hn']

lemma Slice.box_reward (s : Slice lam c Lip)
    (B : Box n s.X) (w : Fin n → s.H) (d q : Fin n → ℝ) (R e α : ℝ)
    (hB : ∀ a, B a ∈ s.simple)
    (hR : 0 ≤ R) (he : B.Edges R) (hα : 0 < α)
    (hS : ∃ ε > 0, ∀ p, InCube p → ∀ x, dist x (B.eval p) < ε → s.Surplus x e)
    (ho : ∀ j k, j ≠ k → ⟪w j,w k⟫ = 0)
    (hd : ∀ j, ‖w j‖ < d j)
    (hq : ∀ j p, InCube p → q j ≤ α *
      ⟪w j, s.d (s.P (B.eval (Function.update p j 1))) -
            s.d (s.P (B.eval (Function.update p j 0)))⟫) :
    ∑ j, (q j - d j ^ 2 / 2) ≤ (α * R)^2 * e := by
  have hd' (j) : 0 < d j := (norm_nonneg _).trans_lt (hd j)
  let u (j) := (d j)⁻¹ • w j
  let L := LinearMap.pi fun j => innerₗ _ (u j)

  have hL (z) : ∑ j, L z j ^ 2 ≤ ‖z‖ ^ 2 := by
    refine bessel u ?_ ?_ z
    · intro j k hjk
      simp only [u, real_inner_smul_left, real_inner_smul_right, ho j k hjk, mul_zero]
    · intro j
      simp only [u, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hd' j),
        inv_mul_eq_div]
      exact (div_le_one (hd' j)).mpr (hd j).le
  let m (j) := max (q j / (α * d j)) 0
  have h : ∑ j, m j ^ 2 ≤ R ^ 2 * (2 * e) := by
    refine s.energy B L R e m hB hL hR he hS (fun _ => le_max_right ..) ?_
    intro j hj p hp
    have hm : m j = q j / (α * d j) := (max_choice _ _).resolve_right hj
    rw [hm]
    change _ ≤ ⟪(d j)⁻¹ • w j, _⟫
    rw [real_inner_smul_left, inv_mul_eq_div, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀' hα).mpr (hq j p hp)) (hd' j).le
  calc
    _ ≤ (α^2 / 2) * ∑ j, m j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hq' : q j ≤ m j * (α * d j) :=
        (div_le_iff₀ (mul_pos hα (hd' j))).mp (le_max_left ..)
      linarith only [hq',sq_nonneg (α * m j - d j)]
    _ ≤ (α^2 / 2) * (R ^ 2 * (2 * e)) := by gcongr
    _ = _ := by ring

namespace Flat

variable [U.CI] (v : Flat U S E)

private lemma reward_approx (hl : 0 < lam) (b : Fin n → E) (hb : ∀ j, ‖b j‖ ≤ 1)
    (s : Fin n → Sensor v)
    (hs : ∀ i j k, j ≠ k → ⟪(s j).w i,(s k).w i⟫ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∑ j, ((s j).response (b j) - ε * (2 * (s j).err + 1) - ((s j).size + ε)^2 / 2)
      ≤ (1 + ε)^2 * (v.budget v.h - c + ε) := by
  let g (j) := ε⁻¹ • b j
  obtain ⟨B,hB,hB'⟩ := v.exists_lifts 0 g
  have hg (j) : ‖g j‖ < ε⁻¹ + 1 := by
    unfold g
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    exact (mul_le_of_le_one_right (by positivity) (hb j)).trans_lt (lt_add_one _)
  let e := v.budget v.h - c + ε
  have hm := hB.surplus hl (show _ < e from lt_add_of_pos_right _ hε)
  have hd := eventually_all.mpr fun j =>
    (s j).tendsto_norm.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have hw := eventually_all.mpr fun j => hB.read (s j) j
  obtain ⟨i,he',hm',hd',hw'⟩ :=
    ((hB.edges hg).and (hm.and (hd.and hw))).exists

  have ht := (S i).t_pos
  rw [show 1+ε = ε / (S i).t * ((ε⁻¹+1) * (S i).t) by field_simp]
  refine (S i).box_reward (B i) (fun j => (s j).w i) (fun j => (s j).size+ε)
    (fun j => (s j).response (b j) - ε * (2 * (s j).err + 1)) _ e _
    (hB' i) (by positivity) he' (by positivity) hm' (hs i) hd' ?_
  intro j p hp
  have hq := hw' j p hp
  rw [show g j = ε⁻¹ • b j from rfl, map_smul, smul_eq_mul] at hq
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_left hq hε.le)
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]

lemma reward_ortho (hl : 0 < lam) (b : Fin n → E) (hb : ∀ j, ‖b j‖ ≤ 1)
    (s : Fin n → Sensor v)
    (hs : ∀ i j k, j ≠ k → ⟪(s j).w i,(s k).w i⟫ = 0) :
    ∑ j, ((s j).response (b j) - (s j).normSq / 2) ≤ v.budget v.h - c := by
  have ht : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hr := ((ht.const_add 1).pow 2).mul (ht.const_add (v.budget v.h - c))

  have hl' := tendsto_finsetSum Finset.univ fun j _ =>
    ((ht.mul_const (2 * (s j).err + 1)).const_sub ((s j).response (b j))).sub
      (((ht.const_add (s j).size).pow 2).div_const 2)
  have h := le_of_tendsto_of_tendsto hl' hr <| (eventually_mem_nhdsWithin).mono
    (fun _ => v.reward_approx hl b hb s hs)
  simpa only [zero_mul, add_zero, sub_zero, Sensor.size_sq, one_pow, one_mul] using h

end Flat
end OAI.NumberTheory.Langlands.BlochKato.HS
