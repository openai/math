module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Binary
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Zone

/-!
# Binary partition modulo a root ideal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

lemma z_linear : Rate.Linear (μ := μ) Z := by
  classical
  exact ⟨⟨integral_X _, MvPolynomial.X_ne_zero _⟩, by simp [Z, width_X]⟩

lemma one_linear : Rate.Linear (μ := μ) 1 :=
  ⟨⟨integral_one, one_ne_zero⟩, by simp [width_one]⟩

lemma over_linear {f : Poly μ} (h : Good f) : Rate.Linear (over f) :=
  ⟨Extra.good h, by simp⟩

lemma Rate.Linear.mul_over {f : Poly (Option μ)} (hf : Rate.Linear f)
    {a : Poly μ} (ha : Good a) : Rate.Linear (f * over a) where
  good := ⟨hf.good.1.mul (Extra.good ha).1, mul_ne_zero hf.good.2 (Extra.good ha).2⟩
  vertical := (width_mul_le _ _ _).trans (by simpa using hf.vertical)

lemma Rate.Linear.add {f g : Poly (Option μ)} (hf : Rate.Linear f)
    (hg : Rate.Linear g) (hn : f + g ≠ 0) : Rate.Linear (f + g) where
  good := ⟨hf.good.1.add hg.good.1, hn⟩
  vertical := (width_add_le _ _ _).trans (max_le hf.vertical hg.vertical)

lemma root_width (c : K) : width (root (μ := μ) c) ≤ width Z := by
  rw [root, sub_eq_add_neg]
  exact (width_add_le Z (-MvPolynomial.C c)).trans (sup_le le_rfl (by rw [width_neg, width_C]; exact width_nonneg _))

lemma plug_Z (c : K) : plug (μ := Option μ) none c Z = MvPolynomial.C c := by
  simp [Z, plug]

lemma root_linear {c : K} (hc : c = 0 ∨ c = 1) : Rate.Linear (root (μ := μ) c) := by
  rcases hc with rfl | rfl
  · rw [root_zero]; exact z_linear
  refine ⟨?_, (root_width _ _).trans z_linear.vertical⟩
  rw [root_one]
  refine ⟨z_linear.good.1.sub integral_one, fun h => ?_⟩
  have := congrArg (plug none 0) h
  simp [plug_Z] at this

namespace Frame

lemma factor_ideal {c : K} (hc : c = 0 ∨ c = 1) {a : Poly μ} (ha : Good a)
    {d : ℚ} (hd : 0 ≤ d) (z : Stamp μ) {I : ℝ × ℝ} (hi : I.2 ≤ 0) :
    (F.atMark (lane z I + dye (root c * over a) d)).sub ≤ F.ideal c d := by
  rw [dye_mul (root_linear hc).good (Extra.good ha) hd, ← lane_press, add_comm (dye ..),
    ← add_assoc, lane_add, add_zero]
  exact F.lane_dye_region _ _ _ (in_back (by simpa))

lemma binary_ideal (D : Setting) {c : K} (hc : c = 0 ∨ c = 1)
    {a : Poly μ} (ha : Good a) {b} (hb : Rate.Linear b)
    (hn : root c * over a + b ≠ 0)
    {r : ℚ} (hr : D.d ≤ r) {x : ℝ} (hx : r ≤ x) (z) {I : ℝ × ℝ} (hi : I.2 ≤ 0) :
    ∃ T : g.Slice, T.sub ≤ F.ideal c D.d ∧
      F.atMark (lane z I + dye (root c * over a + b) r) ≤
        F.atMark (lane (z + post (D.cheap (Rate.pair (root c * over a) b) x))
          (I + ((D.d : ℝ), 0)) + dye b (r - D.d)) ⊔ T :=
  ⟨_, by apply F.factor_ideal hc ha D.hn; simpa,
    F.binary D (Rate.pair_left ((root_linear hc).mul_over ha) _)
      (Rate.pair_right hb _) hn hr hx z I⟩

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
