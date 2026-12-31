module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Three
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Steps
import OAI.NumberTheory.Langlands.EN.Clear
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Combining the row estimates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real

variable {F : GField} {W : WorldF F} {V : Display}
  {A B C D : Letter} {I J : Band} {ε : ℝ}
variable {Q : Query W} {s u : Sample F V}

namespace Tower
open WorldLaw

variable [Standard W] {x : Screen W.gen V A} {R : ℝ}

lemma fits (h : dist x 0 + 2 * √(log (Nat.card V)) ≤ R) : Fits x R := by
  have a : dist (after V x) 0 ≤ R := by
    apply (dist_triangle _ x _).trans
    rw [after,dist_coneAdd_left, heatTag, ← zero_tens_zero W.gen V.lab,
        dist_tens_tens_right,dist_anchor_zero,Standard.rate W,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),add_comm]
    rw [zero_tens_zero]
    exact h
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans h,
    a,(dist_splitProj_zero_le _).trans a⟩

omit [Standard W] in
lemma Fits.weights_le (h : Fits x R) (i : Fin 3) :
    |weights x i| ≤ 2*R^2 := by
  have m {y : Screen W.gen V A} (h : dist y 0 ≤ R) : |mass y| ≤ 2*R^2 := by
    rw [mass, abs_of_nonneg (by positivity)]
    gcongr
  fin_cases i
  · exact m h.r₀
  · exact m h.r₁
  · exact m h.r₂

def cap (R K : ℝ) := max (8*R) ((12*R)^2 * (4*K))

variable {ws : Finset (FinPlace F)} {time : FinPlace F → ℝ} {K p : ℝ}

private lemma step {L : Row W.gen V A} {b}
    (h : L.Solved b) (ht : ∀ w, 0 < time w)
    (hp : 0 < p) (low : ∀ w ∈ ws, p ≤ W.wt w * time w)
    (hx : W.height L.x ≤ ↑(2*(K*p))) (hy : W.height L.y ≤ ↑(2*(K*p)))
    (hR : 0 ≤ R) {m f g : FinPlace F → ℝ}
    (hn : ∀ w ∈ ws, 0 ≤ f w)
    (jump : ∀ w ∈ ws, ∃ e ≤ 2*f w, Jump R e (g w) (L.error b w (time w)) (m w)) :
    Step ws (cap R K) m f g := by
  refine ⟨fun w => 12 * R * L.error b w (time w), ?_, ?_⟩
  · simp_rw [mul_pow (12*R)]
    rw [← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (le_max_right ..)
    apply le_of_mul_le_mul_left _ hp
    rw [Finset.mul_sum, show p * (4*K) = 2*(K*p)+2*(K*p) by ring]
    exact (Finset.sum_le_sum (fun w hw =>
      mul_le_mul_of_nonneg_right (low w hw) (sq_nonneg _))).trans (h.price ws ht hx hy)
  · intro w hw
    obtain ⟨e,he,j⟩ := jump w hw
    have high : 8*R ≤ cap R K := le_max_left ..
    refine ⟨j.nonneg,j.bound.trans (by linarith),
      j.estimate.trans (add_le_add_left (add_le_add_right ?_ _) _)⟩
    calc
      _ ≤ 4*R * (2*f w) := by gcongr
      _ = 8*R * f w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right high (hn w hw)

private lemma price_double (x : Screen W.gen V A) {k : ℝ}
    (h : W.height x ≤ ↑k) : W.height (dilate 2 x) ≤ ↑(2*k) := by
  rw [height_hom x (by norm_num), EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem window (k : Q.Laws) (ht : ∀ w, 0 < time w)
    (hp : 0 < p) (low : ∀ w ∈ ws, p ≤ W.wt w * time w)
    (hK : 0 ≤ K) {η : ℝ} (he : 6 * √η ≤ ε)
    (ls : Lit s.y I) (rs : Fits (Q.report s I) R)
    {z : B → 𝓞 F}
    (hx : W.height (Q.q s.y I) ≤ ↑(K*p))
    (hz : W.height (Q.q (pad s.y z) I) ≤ ↑(K*p))
    (u : FinPlace F → Sample F V) (J : FinPlace F → Band)
    (high : ∀ w ∈ ws, Lit (u w).y (J w) ∧ Fits (Q.report (u w) (J w)) R ∧
      Q.Link s (u w) I (J w) z w (time w * 2 * 2) η) :
    Steps ws (cap R K) ε
      (fun i w => weights (Q.report s I) i - weights (Q.report (u w) (J w)) i)
      (fun w => dist (flow w (time w) (Q.output s I))
        (flow w (time w) (Q.output (u w) (J w))) / time w) := by
  choose! d e j₁ j₂ j₃ using (fun w hw =>
    Q.chain k ls (high w hw).1 rs (high w hw).2.1 (ht w) (high w hw).2.2)
  have hR : 0 ≤ R := dist_nonneg.trans rs.r₀
  have hc : W.height (Q.report s I) ≤ ↑(K*p) := (message_height ..).trans_le hx
  have post : W.height (after V (Q.report s I)) ≤ ↑(2*(K*p)) :=
    (height_after ..).trans (hc.trans (EReal.coe_le_coe_iff.mpr (by nlinarith)))
  refine ⟨d,e,?_,?_,?_⟩
  · refine step (Q.first_solved k ls z) (fun w => mul_pos (ht w) (by norm_num : (0:ℝ)<2))
      hp ?_ (price_double _ ?_) (price_double _ ?_) hR (fun _ _ => le_trans (by positivity) he)
      (fun w hw => ⟨_, by gcongr, j₁ w hw⟩)
    · intro w hw; rw [← mul_assoc]; linarith [low w hw]
    · exact (message_height ..).trans_le hz
    · simp [marker,height_tens,height_zero,height_anchor]; positivity
  · refine step (raised_solved _) ht hp low (price_double _ hc) (price_double _ ?_)
      hR (fun w hw => (j₁ w hw).nonneg) (fun w hw => ⟨_,le_rfl,j₂ w hw⟩)
    rw [free_heatTag]; positivity
  · exact step (split_solved _) ht hp low post post hR (fun w hw => (j₂ w hw).nonneg)
      (fun w hw => ⟨_,by linarith [(j₂ w hw).nonneg],j₃ w hw⟩)

end Tower

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
