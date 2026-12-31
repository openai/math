module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Verge.EdgeDive

/-!
# Combined left/right edge estimate

SR §53. Control horizontal and vertical drops, even up to a fourth
of the leftward range. On an admissible sequence, with a uniform
constant, eventually for all 0 < h ≤ B/4:
H(-h),V(-h) ≤ C * (1+h)^6 / h^7.
This controls both the integrals against tip weight and loss of drop
at the left edge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands
open Set Filter Real

def rim (x : ℝ) := x^7/(1+x)^6

lemma rim_pos {x : ℝ} (hx : 0 < x) : 0 < rim x := by unfold rim; positivity

lemma rim_double {x : ℝ} (hx : 0 < x) : 2 * rim x ≤ rim (2*x) :=
  calc
    _ = (2*x)^7/(2*(1+x))^6 := by unfold rim; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {R : Spectrum ι} {K : ℝ}
  {z : Shot R K}

private lemma max_step {C} (hc : 0 ≤ C)
    (step : ∀ x : ℝ, 0 < x → x ≤ z.B/4 →
      rim x * (z.H (-x) - z.H (-2*x)) ≤ C)
    (y : ℝ) (hy : 0 < y) (hy' : y ≤ z.B/4) :
    rim y * z.H (-y) ≤ 8 * C := by
  have ct : ContinuousOn (fun x => rim x * z.H (-x)) (Icc y (z.B/4)) := by
    apply ContinuousOn.mul _ (z.continuous_H.comp' continuous_neg).continuousOn
    refine (continuousOn_id.pow _).div ((continuousOn_const.add continuousOn_id).pow _) ?_
    intro x hx
    have := hy.trans_le hx.1
    positivity
  obtain ⟨x,⟨hx,hx'⟩,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy') ct
  have pos := hy.trans_le hx
  apply (mx (show y ∈ _ from ⟨le_rfl,hy'⟩)).trans
  rcases le_total (2*x) (z.B/4) with ineq|ineq
  · have bound : rim (2*x) * z.H (-2*x) ≤ rim x * z.H (-x) := by
      rw [neg_mul]
      exact mx (show 2*x ∈ _ from ⟨by linarith,ineq⟩)
    have dec := (mul_le_mul_of_nonneg_right (rim_double pos)
      (z.H_nn (by linarith : -z.B ≤ -2*x))).trans bound
    linarith only [step x pos hx',dec,hc]
  · have cv := z.convex_H.2 (mem_univ (-z.B)) (mem_univ (-x))
      (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)
    simp only [smul_eq_mul,z.H_left,mul_zero,zero_add] at cv
    have cmp : z.H (-2*x) ≤ 7/8 * z.H (-x) :=
      (z.mono_H (by linarith : -2*x ≤ 1/8 * -z.B + 7/8 * -x)).trans cv
    have := rim_pos pos
    linear_combination 8 * step x pos hx' + 8 * rim x * cmp

open Verge

private lemma rim_cancel {x P : ℝ} (pos : 0 < x) (hp : P^4 * (x/2) = 1+x) (w : ℝ) :
    rim x * (w * P^28/(1+x)) = 128*w := by
  have key : x * P^4 = 2*(1+x) := by linear_combination 2 * hp
  unfold rim
  field_simp
  linear_combination w * (congrArg (· ^ 7) key)

private lemma edges_h (d : Dive R K 0) {M A} (ba : 5 ≤ A) (near : exp (-A) < d.δ)
    (b : z.Bounded M) (wide : 4*(A+1) ≤ z.B) :
    ∀ y : ℝ, 0 < y → y ≤ z.B/4 → rim y * z.H (-y) ≤ 8 * |128*spend d A M / Age.V d.f| := by
  apply max_step (abs_nonneg _)
  intro x pos hx
  obtain ⟨L,P,p⟩ := prep b ba pos (by linarith)
  obtain rfl := p.len
  obtain ⟨s,r,a,e⟩ := p.edge
  have g := mul_le_mul_of_nonneg_left (e.gain d near) (rim_pos pos).le
  rw [rim_cancel pos p.pLen, mul_left_comm] at g
  exact ((le_div_iff₀' d.v).mpr g).trans (le_abs_self _)

theorem Admiss.edges {I : Type*} {l : Filter I} {z : I → Shot R K} {ρ i}
    (h : Admiss ρ i l z) (hk : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧
      ∀ᶠ n in l, ∀ x : ℝ, 0 < x → x ≤ (z n).B/4 →
        rim x * (z n).H (-x) ≤ C ∧ rim x * (z n).V (-x) ≤ C := by
  obtain ⟨d⟩ := dive R hk 0
  obtain ⟨A,ba,near⟩ := ((eventually_ge_atTop (5:ℝ)).and
    (tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds d.pos))).exists
  obtain ⟨M,hm⟩ := h.bounded
  refine ⟨8 * |128*spend d A M / Age.V d.f|, by positivity, ?_⟩
  filter_upwards [hm,h.width.eventually (eventually_ge_atTop (4*(A+1)))] with n b wide
  intro x pos hx
  rw [(z n).V_eq]
  exact ⟨edges_h d ba near b wide x pos hx,
    edges_h d ba near b.flip wide x pos hx⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
