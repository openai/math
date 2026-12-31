module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Price

/-!
# Matching sw:X1 admissibility exactly via the Hessian
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

namespace Surface

open Analysis.Langlands

variable (B)

/-- Size bound in sw:X1 definition of admissibility. -/
def rangeCost (d : B.D) : ℝ :=
  |B.mass (B.side false d)| + |B.mass (B.side true d)| +
  B.score.Q (B.age d) + Age.H |B.age d| + Age.V |B.age d|

lemma deg_le_rangeCost (d : B.D) (i : Bool) :
    |B.D.deg d i| ≤ B.rangeCost d := by
  rw [deg_eq]
  refine (abs_add_le ..).trans ?_
  have hq := B.score.Q_nonneg (B.age d)
  have hH := Age.abs_H_le (B.age d)
  have hV := Age.abs_V_le (B.age d)
  cases i
  · rw [moment_h]
    unfold rangeCost
    linarith [abs_nonneg (B.mass (B.side true d)), abs_nonneg (Age.V (B.age d))]
  · rw [moment_v]
    unfold rangeCost
    linarith [abs_nonneg (B.mass (B.side false d)), abs_nonneg (Age.H (B.age d))]

lemma Q_le_rangeCost (d : B.D) : ‖B.cls d‖^2 / 2 ≤ B.rangeCost d := by
  rw [cls_eq]
  change B.score.Q _ ≤ _
  unfold rangeCost
  exact ((le_add_of_nonneg_left (by positivity)).trans
    (le_add_of_nonneg_right (Age.H_nonneg (abs_nonneg _)))).trans
      (le_add_of_nonneg_right (Age.V_nonneg (abs_nonneg _)))

lemma rangeCost_le {d : B.D} {r : ℝ} (h : B.D.deg d = 0) (k : B.spread d ≤ r) :
    B.rangeCost d ≤ 2*r + r^2 / 2 := by
  have he (i) : |B.mass (B.side i d)| = |moment (B.age d) i| := by
    have ha : 0 = moment _ i + _ := (h ▸ B.deg_eq d i : (0 : Width) i = _)
    rw [show B.mass _ = - moment (B.age d) i by linarith, abs_neg]
  have hq : B.score.Q (B.age d) ≤ r^2 / 2 := by
    have hn := (B.norm_cls_le d).trans k
    unfold Age.Score.Q
    rw [← cls_eq]
    gcongr
  unfold rangeCost
  rw [he, he, moment_h, moment_v]
  unfold spread at k
  linarith [Age.abs_H_le (B.age d), Age.abs_V_le (B.age d), norm_nonneg (B.cls d)]

end Surface

namespace Section.Fam.Model

/-- sw:X1 bounded variation under twists. -/
def BoundedIntercept (M : F.Model) (x y : F.Generic) : Prop :=
  ∀ r : ℝ, ∃ c : ℝ, ∀ d : B.D, B.rangeCost d ≤ r →
    ∃ a : ℝ, |a| ≤ c ∧ (twist d M).chiOn x y = ↑a

variable {M : F.Model}

/-- MS admissibility → formally weak variant. -/
lemma BoundedIntercept.admissible (h : M.BoundedIntercept ⊥ ⊤) : M.Admissible := by
  intro r
  obtain ⟨c,hc⟩ := h (2*r + r^2 / 2)
  refine ⟨-c, fun d hd k => ?_⟩
  obtain ⟨a,ha,he⟩ := hc d (B.rangeCost_le hd k)
  rw [chi, he, EReal.coe_le_coe_iff]
  exact (abs_le.mp ha).1

/-- Hessian + finiteness → bounded variation under twists. -/
lemma SpectralOn.bounded {x y} {w} (h : M.SpectralOn x y w)
    (hf : ∀ d, ↑((twist d M).chiOn x y).toReal = (twist d M).chiOn x y) :
    M.BoundedIntercept x y := by
  intro r
  let u := M.chargesOn x y
  refine ⟨|(M.chiOn x y).toReal| + (|u false| * r + |u true| * r)
    + ‖w‖ * (r+1) + |rk y - rk x| * (r*r+r), fun d hd =>
    ⟨_, ?_, (hf d).symm⟩⟩
  have hG (i) := (B.deg_le_rangeCost d i).trans hd
  have hQ := (B.Q_le_rangeCost d).trans hd
  have hr : 0 ≤ r := (abs_nonneg _).trans (hG false)
  rw [h d]
  refine (abs_add_le ..).trans (add_le_add
    ((abs_sub ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add le_rfl ?_)) ?_)) ?_)
  · unfold polar
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    change |u false| * _ + |u true| * _ ≤ _
    gcongr <;> apply hG
  · refine (abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    nlinarith [sq_nonneg (‖B.cls d‖ - 1)]
  · rw [abs_mul, B.form_eq]
    refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · unfold quad
      rw [abs_mul]
      gcongr <;> apply hG
    · rwa [abs_of_nonneg (by positivity)]

end Section.Fam.Model

namespace Sheets

/-- Match sw:X1, including boundedness on each regular cell. -/
structure Match (F : Fam B.D) : Prop where
  admissible (M : F.Model) : M.Admissible ↔ M.BoundedIntercept ⊥ ⊤
  bounded {M : F.Model} (hm : M.Admissible) {x y} (hc : F.Cell x y) :
    M.BoundedIntercept x y

theorem Price.Laws.matching (h : Price.Laws F) (ht : F.Cell ⊥ ⊤) : Match F := by
  have hb {M : F.Model} (hm : M.Admissible) {x y} (hc : F.Cell x y) :
      M.BoundedIntercept x y := by
    have hn := h M hm hc
    exact (hn.affine.mpr rfl).bounded hn.finite
  exact ⟨fun _ => ⟨fun hm => hb hm ht, fun hx => hx.admissible⟩, hb⟩

end Sheets

end OAI.NumberTheory.Langlands.BlochKato
