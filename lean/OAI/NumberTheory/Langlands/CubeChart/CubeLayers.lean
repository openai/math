module

public import OAI.NumberTheory.Langlands.CubeChart.Cube

/-!
# Separated layers of centers for local covering in cube charts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CubeChart

open Topology Filter Set

variable {H : Type} {d : ℕ} [Group H]

/-- Cover any family in a sufficiently small chart by layers with separated centers,
using the points themselves as centers. -/
def Layers (C : CubeChart H d) (V : Set H) (n : ℕ) (a b : ℝ) : Prop :=
  ∀ {ι : Type} (f : ι → H), (∀ i j, (f i)⁻¹ * f j ∈ V) →
    ∃ s : Fin n → Set ι,
      (∀ i, ∃ k, ∃ j ∈ s k, (f j)⁻¹ * f i ∈ C.cube a) ∧
      ∀ k, (s k).Pairwise fun i j ↦ (f i)⁻¹ * f j ∉ C.cube b

private def tone {k : ℕ} (hk : 0 < k) (n : ℤ) : Fin k :=
  ⟨(n % k).toNat, by have := Int.emod_lt_of_pos n (b := k) (by omega); omega⟩

private theorem eq_tone {k : ℕ} (hk : 0 < k) {n m : ℤ}
    (he : tone hk n = tone hk m) (hd : |n - m| < k) : n = m := by
  have h : n % k = m % k := by
    have hn := Int.emod_nonneg n (b := k) (by omega)
    have hm := Int.emod_nonneg m (b := k) (by omega)
    simp only [tone, Fin.mk.injEq] at he
    omega
  have hdv : (k : ℤ) ∣ |n - m| := by
    rw [dvd_abs, Int.dvd_iff_emod_eq_zero, Int.sub_emod, h, sub_self, Int.zero_emod]
  exact sub_eq_zero.mp (abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt
    (abs_nonneg _) hd hdv))

private def cell (r x : ℝ) : ℤ := ⌊x / r⌋

private theorem cell_interval {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (cell r x : ℝ) * r ≤ x ∧ x < ((cell r x : ℝ) + 1) * r :=
  ⟨(le_div_iff₀ hr).mp (Int.floor_le _), (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)⟩

private theorem euclidean {k : ℕ} (hk : 0 < k) {r b : ℝ} (hr : 0 < r) (hb : b + r ≤ k * r)
    {ι : Type} (x : ι → Fin d → ℝ) :
    ∃ s : Fin (Fintype.card (Fin d → Fin k)) → Set ι,
      (∀ i, ∃ c, ∃ j ∈ s c, ‖x i - x j‖ ≤ r) ∧
      ∀ c, (s c).Pairwise fun i j ↦ b < ‖x j - x i‖ := by
  let tag (i : ι) (l : Fin d) := cell r (x i l)
  let color (i : ι) := Fintype.equivFin _ (fun l ↦ tone hk (tag i l))
  let rep := Function.surjInv (rangeFactorization_surjective (f := tag))
  let pick i := rep (rangeFactorization tag i)
  have e (i : ι) : tag (pick i) = tag i :=
    congrArg Subtype.val (Function.surjInv_eq rangeFactorization_surjective
      (rangeFactorization tag i))
  refine ⟨fun c ↦ {i | pick i = i ∧ color i = c}, fun i ↦ ?_, ?_⟩
  · refine ⟨_, pick i, ⟨congrArg rep (Subtype.ext (e i)), rfl⟩, ?_⟩
    refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun l ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have h := cell_interval hr (x (pick i) l)
    change (tag (pick i) l : ℝ) * r ≤ _ ∧ _ < ((tag (pick i) l : ℝ) + 1) * r at h
    rw [e] at h
    dsimp only [tag] at h
    constructor <;> linarith [cell_interval hr (x i l)]
  · rintro c i ⟨hi, ei⟩ j ⟨hj, ej⟩ hij
    contrapose! hij
    refine hi.symm.trans ((congrArg rep (Subtype.ext (show tag i = tag j from ?_))).trans hj)
    funext l
    apply eq_tone hk (congrFun ((Fintype.equivFin _).injective (ei.trans ej.symm)) l)
    have h := (norm_le_pi_norm (x j - x i) l).trans hij
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h
    have h' : |(tag i l : ℝ) - tag j l| < k := by
      dsimp only [tag]
      rw [abs_lt]
      constructor <;> apply lt_of_mul_lt_mul_right _ hr.le <;>
        linarith [cell_interval hr (x i l), cell_interval hr (x j l)]
    exact_mod_cast h'

variable [TopologicalSpace H] [IsTopologicalGroup H] {C : CubeChart H d}

private theorem distortion (h : C.Local) :
    ∃ V ∈ 𝓝 (1 : H), ∀ x ∈ V, ∀ y ∈ V,
      ‖C.coord (x⁻¹ * y)‖ ≤ 2 * ‖C.coord y - C.coord x‖ ∧
        ‖C.coord y - C.coord x‖ ≤ 2 * ‖C.coord (x⁻¹ * y)‖ := by
  obtain ⟨B, hB, hp⟩ := h.rel
  rw [nhds_prod_eq] at hp
  obtain ⟨X, hX, Y, hY, hxy⟩ := mem_prod_iff.mp hp
  have he : ∀ᶠ x in 𝓝 (1 : H), B*‖C.coord x‖ < 1 / 2 :=
    (h.tendsto_coord.eventually (Metric.ball_mem_nhds _ (show 0 < (1 / 2) / B by positivity))).mono
      fun _ hx ↦ by simpa [Metric.mem_ball, lt_div_iff₀' hB] using hx
  refine ⟨_, inter_mem (inter_mem hX hY) he, ?_⟩
  rintro x ⟨⟨hx, _⟩, (hb : B * _ < _)⟩ y ⟨⟨_, hy⟩, _⟩
  have hneq := abs_le.mp (((abs_norm_sub_norm_le (C.coord (x⁻¹ * y))
    (C.coord y - C.coord x)).trans (hxy (a := (x, y)) ⟨hx, hy⟩)).trans
    (mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)))
  constructor <;> linarith [norm_nonneg (C.coord y - C.coord x)]

theorem Local.layers (h : C.Local) :
    ∃ V ∈ 𝓝 (1 : H), ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 ≤ b →
      ∃ n > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), C.Layers V n (a * r) (b * r) := by
  obtain ⟨V, hV, hv⟩ := distortion h
  refine ⟨_, inter_mem hV h.test, ?_⟩
  intro a ha b hb
  obtain ⟨k, hk⟩ := exists_nat_gt ((b + a / 4) / (a / 4))
  have hk' : 0 < k := by exact_mod_cast (show (0 : ℝ) < _ by positivity).trans hk
  have : NeZero k := ⟨hk'.ne'⟩
  refine ⟨Fintype.card (Fin d → Fin k), Fintype.card_pos, ?_⟩
  have ht : Tendsto (fun r : ℝ ↦ b * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (tendsto_id (x := 𝓝 (0 : ℝ)) |>.const_mul b))
  filter_upwards [self_mem_nhdsWithin, ht.eventually h.bound] with r (hr : 0 < r) hu
  intro ι f hf
  obtain hi | l := isEmpty_or_nonempty ι
  · exact ⟨fun _ ↦ ∅, isEmptyElim, fun _ ↦ pairwise_empty _⟩
  have hbk : b * r + a * r / 4 ≤ k * (a * r / 4) := by
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith [mul_lt_mul_of_pos_right hk hr]
  obtain ⟨l⟩ := l
  obtain ⟨s, hs, hp⟩ := euclidean hk' (by positivity) hbk (fun i ↦ C.coord ((f l)⁻¹ * f i))
  have he (i j : ι) := hv _ (hf l i).1 _ (hf l j).1
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at he
  refine ⟨s, ?_, ?_⟩
  · intro i
    obtain ⟨c, j, hj, hi⟩ := hs i
    refine ⟨c, j, hj, (hf j i).2 _ ?_⟩
    linarith [(he j i).1]
  · intro c i hi j hj hij heq
    linarith [hp c hi hj hij, hu _ heq, (he i j).2]

end OAI.NumberTheory.Langlands.CubeChart
