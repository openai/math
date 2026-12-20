module
public import OAI.NumberTheory.HeckeWeil.T.Cool.Side

/-!
# Convergence of slopes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (scaleBot)
open Filter Topology
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}
variable {X : Type} [Finite X]

namespace Cool

variable (P : Price E C) (L : Layout E X) (T : X → K)

/-- Price along ray. -/
def ray (r : ℝ) := P.book.real (L.map (r • ·)) T

/-- Slope from origin. -/
def diff (r : ℝ) := slope (ray P L T) 0 r

lemma ray_convex (hc : ¬ C.arch) : ConvexOn ℝ Set.univ (ray P L T) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold ray
  by_cases hz : T = 0
  · simp [hz, P.rules.real_zero]
  have h := P.val_joint hc L (x • ·) (y • ·) T ha hb hab
  rw [show a • (x • · : E → E) + b • (y • · : E → E) = ((a • x + b • y) • · : E → E)
    by ext; dsimp; module] at h
  simp_rw [← P.rules.coe_real _ hz, Price.mix_pair, WithBot.coe_le_coe] at h
  exact h

lemma diff_mono (hc : ¬ C.arch) : MonotoneOn (diff P L T) (Set.Ioi 0) :=
  fun _ hx _ hy =>
    (ray_convex P L T hc).monotoneOn_slope_gt (Set.mem_univ _) ⟨trivial, hx⟩ ⟨trivial, hy⟩

lemma diff_bound {r : ℝ} (hr : 0 < r) :
    |diff P L T r| ≤ max 0 (freight L.view 0 id) := by
  rw [diff, slope_def_field, sub_zero, abs_div, abs_of_pos hr, div_le_iff₀ hr, mul_comm]
  unfold ray
  by_cases hz : T = 0
  · rw [hz, P.rules.real_zero, P.rules.real_zero, sub_self, abs_zero]
    positivity
  have h₁ := P.rules.map_move L ((0 : ℝ) • ·) (r • ·) T
  have h₂ := P.rules.map_move L (r • ·) ((0 : ℝ) • ·) T
  rw [freight_comm] at h₂
  have hf : freight L.view ((0 : ℝ) • ·) (r • · : E → E) = r * freight L.view 0 id := by
    simp [freight, norm_smul, abs_of_pos hr, Finset.mul_sum, mul_assoc]
  simp_rw [hf, ← P.rules.coe_real _ hz, ← WithBot.coe_add, WithBot.coe_le_coe] at h₁ h₂
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ (freight L.view 0 id)) hr.le)

lemma diff_below : BddBelow (diff P L T '' Set.Ioi 0) :=
  ⟨_, by rintro _ ⟨_, hr, rfl⟩; exact (abs_le.mp (diff_bound P L T hr)).1⟩

lemma diff_above : BddAbove (diff P L T '' Set.Ioi 0) :=
  ⟨_, by rintro _ ⟨_, hr, rfl⟩; exact (abs_le.mp (diff_bound P L T hr)).2⟩

lemma diff_limit (hc : ¬ C.arch) (s : Side) :
    Tendsto (diff P L T) s.filter (𝓝 (s.bound (diff P L T))) :=
  s.limit (diff_mono P L T hc) (diff_below ..) (diff_above ..)

/-- Scaled price equals scaled mass plus slope, even at zero. -/
lemma decompose (hc : ¬ C.arch) (r : ℝ) :
    scaleBot r⁻¹ (P.book.val (L.map (r • ·)) T) =
      scaleBot r⁻¹ (C.mass T) + ↑(diff P L T r) := by
  by_cases hz : T = 0
  · rw [hz, P.rules.val_zero, C.mass_zero]; simp
  have : C.Full := ⟨fun h => (hc h).elim⟩
  have e : L.map ((0 : ℝ) • ·) = Layout.atom (0 : E) X := by
    simp only [zero_smul]
    ext a x y
    exact ⟨fun r e => L.separate (fun _ => r _ e.symm), fun r _ e =>
      (r e.symm).symm ▸ L.refl ..⟩
  rw [← P.rules.atom (0 : E), ← e, diff, slope_def_module]
  simp_rw [← P.rules.coe_real _ hz, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, ← WithBot.coe_add]
  congr 1; unfold ray; simp [mul_sub]

lemma val_diff (hc : ¬ C.arch) :
    P.val L T = C.mass T + ↑(diff P L T 1) := by
  simpa only [Price.book_val, Layout.map_id, inv_one, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one,
    show ((1 : ℝ) • ·) = (id : E → E) from funext (one_smul _)]
    using decompose P L T hc 1

end Cool

end OAI.NumberTheory.HeckeWeil.T
