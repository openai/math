module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Lane
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Mesh

/-!
# Paying for polynomial height and width
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

/-- Bounds on height and width (away from the extra marker). -/
structure Rate (μ : Type) where
  height : ℝ
  wide : μ → ℝ
  hn : 0 ≤ height
  wn : 0 ≤ wide

namespace Rate
variable (R : Rate μ)

/-- A good polynomial of degree at most one in the extra marker. -/
structure Linear (f : Poly (Option μ)) : Prop where
  good : Good f
  vertical : width f none ≤ 1

structure covers (f : Poly (Option μ)) : Prop extends Linear f where
  arch : h f ≤ R.height
  span (i) : width f (some i) ≤ R.wide i

def pair (f g : Poly (Option μ)) : Rate μ :=
  ⟨max (h f) (h g), fun i => max (width f (some i)) (width g (some i)),
    le_max_of_le_left (h_nonneg f), fun _ => le_max_of_le_left (width_nonneg f _)⟩

lemma pair_left {f : Poly (Option μ)} (hf : Linear f) (g) : (pair f g).covers f :=
  ⟨hf, le_max_left .., fun _ => le_max_left ..⟩

lemma pair_right {g : Poly (Option μ)} (hg : Linear g) (f) : (pair f g).covers g :=
  ⟨hg, le_max_right .., fun _ => le_max_right ..⟩

/-- Pay archimedean premium y and the base rate for width v. -/
def pay (y v : ℝ) : Base μ := fee (y + v * R.height) (v • R.wide)

lemma pay_nonneg {y v} (hy : 0 ≤ y) (hv : 0 ≤ v) : 0 ≤ R.pay y v :=
  fee_nonneg (add_nonneg hy (mul_nonneg hv R.hn)) (fun _ => mul_nonneg hv (R.wn _))

lemma pay_mono {y y' v v'} (hy : y ≤ y') (hv : v ≤ v') :
    R.pay y v ≤ R.pay y' v' :=
  fee_mono (add_le_add hy (mul_le_mul_of_nonneg_right hv R.hn))
    (fun _ => mul_le_mul_of_nonneg_right hv (R.wn _))

lemma fee_le (y) {v h} {w : Option μ → ℝ} (hv : 0 ≤ v)
    (hh : h ≤ R.height) (ws : ∀ i, w (some i) ≤ R.wide i) (wn : w none ≤ 1) :
    fee (y + v * h) (v • w) ≤ (R.pay y v).extend (v, 0) := by
  refine ⟨smul_le_smul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh hv)) Pin.H_nonneg, ?_⟩
  rintro (_|i)
  · exact ⟨(mul_le_mul_of_nonneg_left wn hv).trans (mul_one _).le, le_rfl⟩
  · exact ⟨mul_le_mul_of_nonneg_left (ws i) hv, le_rfl⟩

variable {R} {f g : Poly (Option μ)}

lemma covers.drop (hf : R.covers f) {v : ℚ} (hv : 0 ≤ v) :
    dye f v ≤ bump (R.pay 0 v) (v, 0) := by
  apply le_trans (dye_drop hf.good hv) (tag_mono ?_)
  simpa [charge] using R.fee_le 0 (Rat.cast_nonneg.mpr hv) hf.arch hf.span hf.vertical

lemma covers.cell (hf : R.covers f) (hg : R.covers g)
    (w : Weights) (r : ℚ) {a b : ℚ} (hab : a ≤ b) :
    tag (chargeCell w f g r a b) ≤
      bump (R.pay (r * w.l + b * w.k) ((b : ℝ) - a)) ((b : ℝ) - a, 0) :=
  tag_mono (R.fee_le _ (sub_nonneg.mpr (Rat.cast_le.mpr hab))
    (max_le hf.arch hg.arch) (fun i => max_le (hf.span i) (hg.span i))
    (max_le hf.vertical hg.vertical))

lemma covers.lane_scrap (hf : R.covers f) (hg : R.covers g)
    (w : Weights) (r : ℚ) {a b : ℚ} (hab : a ≤ b) (z I) :
    lane z I + scrap w f g r a b ≤
      lane (z + post (R.pay (r * w.l + b * w.k) ((b : ℝ) - a))) (I + ((b : ℝ) - a, 0))
        + (dye f a + dye g (r - b)) := by
  rw [scrap, ← add_assoc, ← lane_bump]
  exact add_le_add (add_le_add le_rfl (hf.cell hg w r hab)) le_rfl

end Rate
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
