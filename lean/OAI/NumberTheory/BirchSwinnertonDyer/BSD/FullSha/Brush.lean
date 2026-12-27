module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.LogDiff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Strip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LawAPI

/-!
# Brush weights for close contacts

For different colours within a narrow time strip the measure sees only
inertia (or conjugation), and summed over neighbours the finite
measure is bounded by the log different.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 P2.Displacement MeasureTheory

open scoped Pointwise ENNReal

variable {K : Level}

open scoped Classical in
def brush : Place K → K.G → ℝ
  | .finite v, g => weight v 0 g
  | .infinite v, g => if g = v.conjOver ℚ then 1 else 0

lemma brush_nonneg (v : Place K) (g : K.G) : 0 ≤ brush v g := by
  cases v with
  | finite v => exact weight_nonneg ..
  | infinite v => rw [brush]; split <;> norm_num

lemma conj_of_brush_ne {v : IPlace K} {g : K.G}
    (h : brush (.infinite v) g ≠ 0) : g = v.conjOver ℚ := by
  by_contra hn
  exact h (by simp [brush, hn])

lemma mem_inertia_of_brush_ne {v : FPlace K} {g : K.G}
    (h : brush (.finite v) g ≠ 0) : g ∈ v.inertiaOver ℚ := by
  by_contra hn
  exact h (weight_eq_zero v (by simpa))

lemma sum_brush_infinite (v : IPlace K) :
    ∑ g : K.G, brush (.infinite v) g = 1 := by
  classical
  simp [brush]

lemma sum_brush_finite (v : FPlace K) :
    ∑ g : K.G, brush (.finite v) g = logDiff K v.p := by
  classical
  let s := (Finset.univ : Finset K.G).erase 1
  calc
    _ = ∑ g ∈ s, brush (.finite v) g := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ 1)]
      simp [brush]
    _ = Real.log v.p *
        ∑ g ∈ s, ∫ t in Set.Ioi (-1 : ℝ), v.ramDist ℚ t g := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g hg => by simp [brush, weight, (Finset.mem_erase.mp hg).1]
    _ = _ := by
      rw [← integral_finsetSum _ (fun g hg => integrableOn_ramDist v (Finset.mem_erase.mp hg).1),
        logDiff_eq]
      simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ (1 : K.G)),
        Common.Law.sum_eq_one]
      simp [FPlace.ramDist_apply]

private lemma log_lower (p : Nat.Primes) : 0.54 < Real.log p := by
  have hu (x : ℝ) (hx : 0 < x) := Real.one_sub_inv_le_log_of_pos hx
  calc
    _ < Real.log (4/3) + Real.log (3/2) := lt_of_lt_of_le (by norm_num)
      (add_le_add (hu _ (by norm_num)) (hu _ (by norm_num)))
    _ = Real.log 2 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    _ ≤ _ := Real.log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)

private lemma gamma_fin (v : FPlace K) (g : K.G)
    (S : Set K.Time) (h : ∀ x ∈ S, x.g = g ∧ |x.t| ≤ 0.54) :
    gamma K (.finite v) S ≤ ENNReal.ofReal (brush (.finite v) g) := by
  classical
  rw [gamma_finite_apply, tsum_eq_single 0]
  · rw [atomBand_apply, tsum_eq_single g]
    · unfold brush
      rw [Set.indicator_apply]
      split <;> simp
    · intro g' hn
      rw [Set.indicator_of_notMem (fun hx => hn (h (atom v 0 g') hx).1), mul_zero]
  · intro j hj
    have hj' : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have hnot (g' : K.G) : atom v j g' ∉ S := by
      intro hx
      have hle := (h _ hx).2
      rw [atom_t, abs_mul, abs_of_pos (Displacement.log_pos v)] at hle
      exact (log_lower _).not_ge ((le_mul_of_one_le_left (Displacement.log_pos v).le hj').trans hle)
    simp [atomBand_apply, hnot]

private lemma gamma_arch (v : IPlace K) {g : K.G} (hg : g ≠ 1)
    (S : Set K.Time) (h : ∀ x ∈ S, x.g = g ∧ |x.t| ≤ 0.54) :
    gamma K (.infinite v) S ≤ ENNReal.ofReal (brush (.infinite v) g) := by
  classical
  let A (σ : K.G) := {t | (⟨t, σ⟩ : K.Time) ∈ S}
  have hempty (σ : K.G) (hne : g ≠ σ) : A σ = ∅ :=
    Set.eq_empty_of_forall_notMem fun t ht => hne (h ⟨t, σ⟩ ht).1.symm
  dsimp only [A] at hempty
  rw [gamma_infinite_apply, hempty 1 hg, setLIntegral_empty, zero_add, brush]
  split
  · calc
      _ ≤ ∫⁻ _ in A (v.conjOver ℚ), ENNReal.ofReal (1 / 2) :=
        lintegral_mono fun t => ENNReal.ofReal_le_ofReal (conjDensity_le t)
      _ ≤ ENNReal.ofReal (1 / 2) * volume (Set.Icc (-0.54 : ℝ) 0.54) := by
        rw [setLIntegral_const]
        gcongr
        exact fun t ht => abs_le.mp (h ⟨t, _⟩ ht).2
      _ ≤ _ := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [hempty (v.conjOver ℚ) ‹_›, setLIntegral_empty]
    positivity

lemma gamma_le_brush (v : Place K) {g : K.G} (hg : g ≠ 1)
    (S : Set K.Time) (h : ∀ x ∈ S, x.g = g ∧ |x.t| ≤ 0.54) :
    (gamma K v).real S ≤ brush v g := by
  apply ENNReal.toReal_le_of_le_ofReal (brush_nonneg ..)
  cases v with
  | finite v => exact gamma_fin v g S h
  | infinite v => exact gamma_arch v hg S h

lemma strip_le_brush (v : Place K) (X Y : Strip K)
    (hne : X.g ≠ Y.g) (h : X.b - Y.a ≤ 0.54) (h' : Y.b - X.a ≤ 0.54) :
    (gamma K v).real (X.set⁻¹ * Y.set) ≤ brush v (X.g⁻¹ * Y.g) := by
  refine gamma_le_brush v (by simpa [inv_mul_eq_one] using hne) _ ?_
  rw [← Strip.set_inv, ← Strip.set_mul]
  intro x hx
  rw [Strip.mem_set, Set.mem_Icc, Strip.mul_a, Strip.mul_b, Strip.inv_a,
    Strip.inv_b, Strip.mul_g, Strip.inv_g] at hx
  exact ⟨hx.2, abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
