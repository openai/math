module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Hat
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Diagonal

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open scoped Fast

/-- Score constants. -/
structure Weights where
  γ : ℝ
  a : ℕ → ℝ
  γ_pos : 0 < γ
  a_pos : ∀ j, 0 < a j

structure Payment extends Weights where
  k : ℕ

abbrev Weights.take (w : Weights) (k : ℕ) : Payment := ⟨w,k⟩

def Weights.cap (w : Weights) := 2 * w.γ ^ 2

variable {κ : Bool → ℝ}

section

variable {A : Arena κ} {m : ℕ}

namespace Shape

variable (w : Shape A m) (r : Payment)

/-- Moment tax. -/
def tax := ∑ j ∈ Finset.range r.k, r.a j * w.M j

variable [A.Valid]

theorem tax_nn : 0 ≤ w.tax r :=
  Finset.sum_nonneg fun j _ => mul_nonneg (r.a_pos j).le (w.M_nn j)

theorem le_tax {j} (hj : j < r.k) : r.a j * w.M j ≤ w.tax r :=
  Finset.single_le_sum (f := fun i => r.a i * w.M i)
    (fun i _ => mul_nonneg (r.a_pos i).le (w.M_nn i)) (Finset.mem_range.mpr hj)

end Shape

namespace Plan

variable (p : Plan A m) (r : Payment)

/-- Plan score. -/
def score := r.γ * p.B - 2 * p.S + p.D - p.Q4 - p.tax r

/-- Augmented score. -/
def aug := p.score r + p.hatGain

variable [A.Valid]

theorem score_le : p.score r ≤ r.γ * p.B := by
  rw [score]
  linarith [p.S_nn, p.D_le, p.Q4_nn, p.tax_nn r]

theorem coercive : p.score r + p.S + p.Q4 / 2 + p.tax r ≤ r.cap := by
  rw [score, Weights.cap]
  have h := mul_le_mul_of_nonneg_left p.B_le r.γ_pos.le
  linarith [p.D_le, p.S_sq, sq_nonneg (2*r.γ - p.S)]

theorem tax_cap : p.score r + p.tax r ≤ r.cap := by
  linarith [p.coercive r, p.S_nn, p.Q4_nn]

theorem score_cap : p.score r ≤ r.cap :=
  (le_add_of_nonneg_right (p.tax_nn r)).trans (p.tax_cap r)

theorem aug_coercive : p.aug r + p.Q4 / 2 ≤ r.cap := by
  rw [aug]
  linarith [p.coercive r, p.gain_bound, p.tax_nn r]

theorem aug_cap : p.aug r ≤ r.cap := by
  linarith [p.aug_coercive r, p.Q4_nn]

theorem score_grade {h'} (t : A.Move p.h h') :
    p.score r + ((p.grade h').D - p.D) ≤ (p.grade h').score r := by
  unfold score
  linarith only [mul_le_mul_of_nonneg_left (p.B_mono t) r.γ_pos.le]

end Plan
end

namespace Line

variable (u : Line)

theorem majorize {x y : u.K} (h : x ≼ y) (hy : 0 ≤ y) :
    ∃ c : ℝ, 0 < c ∧ x ≤ u.c c * y := by
  obtain ⟨n,hn⟩ := h
  refine ⟨2^n, by positivity, ?_⟩
  rw [abs_of_nonneg hy] at hn
  norm_num at hn
  simpa only [g_pull] using (le_abs_self _).trans hn

theorem small_multiple {x : u.K} (h : x ≼ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ u.c c * x ≤ u.c ε := by
  obtain ⟨c,hc,h'⟩ := u.majorize (show x ≼ u.c ε by gtrop u [h,hε]) (u.c_pos.mpr hε).le
  exact ⟨c⁻¹, inv_pos.mpr hc, by rwa [c_inv, inv_mul_le_iff₀ (u.c_pos.mpr hc)]⟩

theorem weights {f : ℕ → ℕ → ℝ} (hf : ∀ j, u.g (f j) ≼ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ → ℝ, (∀ j, 0 < a j) ∧ ∀ k,
      ∀ᶠ n in u.l, (∑ j ∈ Finset.range k, a j * f j n) ≤ ε := by
  let d (j : ℕ) := ε / 2^j
  have hd (j) : 0 < d j - d (j+1) := by
    rw [sub_pos]
    unfold d
    exact div_lt_div_of_pos_left hε (by positivity)
      (pow_lt_pow_right₀ (by norm_num) (by omega))
  choose a ha h using fun j => u.small_multiple (hf j) (hd j)
  refine ⟨a,ha, fun k => u.le_iff.mp ?_⟩
  simp only [g_pull]
  calc
    _ ≤ ∑ j ∈ Finset.range k, u.c (d j - d (j+1)) := Finset.sum_le_sum fun j _ => h j
    _ = u.c (d 0 - d k) := by rw [← c_sum, Finset.sum_range_sub']
    _ ≤ u.c ε := by
      rw [c_le_iff, show d 0 = ε by simp [d]]
      exact sub_le_self _ (by unfold d; positivity)

end Line

variable {u : Line} {A : ℕ → Arena κ} [∀ n, (A n).Valid]
  {m : ℕ → ℕ} {p : Plans A m}

theorem Strong.weights (h : Strong u p) : ∃ w : Weights, ∀ k,
    1 ≤ u.g (fun n => (p n).score (w.take k)) := by
  obtain ⟨a,ha,ht⟩ := u.weights h.moment zero_lt_one
  have hb : (2 + 2 * u.g (fun n => (p n).S) + u.g (fun n => (p n).Q4)) ≼
      u.g (fun n => (p n).B) := by trop only [h.S, h.fourth, h.gap]
  obtain ⟨g,hg,hm⟩ := u.majorize hb (u.nonneg fun n => (p n).B_nn)
  let w : Weights := ⟨g,a,hg,ha⟩
  refine ⟨w, fun k => ?_⟩
  have hx : ∀ᶠ n in u.l, (p n).tax (w.take k) ≤ 1 := ht k
  gtrop u [hx, hm, fun n => (p n).D_nn] with [Plan.score, w]

/-- Score reaching 1 (also used with increasing k). -/
def High (u : Line) (p : Plans A m) (w : Weights) (k : ℕ → ℕ) : Prop :=
  1 ≤ᵢ u.g (fun n => (p n).score (w.take (k n)))

namespace High

variable {w : Weights} {k : ℕ → ℕ} (h : High u p w k)
include h

theorem gap : 1 ≼ u.g (fun n => (p n).B) := by
  unfold High at h
  gtrop u [h, fun n => (p n).score_le (w.take (k n))] with [Weights.take]

theorem fourth : u.g (fun n => (p n).Q4) ≼ 1 := by
  unfold High at h
  gtrop u [h, fun n => (p n).coercive (w.take (k n)),
    fun n => (p n).tax_nn (w.take (k n)), fun n => (p n).Q4_nn, fun n => (p n).S_nn]
    with [Weights.take]

theorem moment {j} (hj : ∀ᶠ n in u.l, j < k n) :
    u.g (fun n => (p n).M j) ≼ 1 := by
  unfold High at h
  gtrop u [h, hj.mono (fun n hn => (p n).le_tax (w.take (k n)) hn),
    fun n => (p n).tax_cap (w.take (k n)), w.a_pos j, fun n => (p n).M_nn j]
    with [Weights.take]

end High

/-- Score-reaching threshold controls all included moments. -/
theorem moment_score (r : Payment) (h : 1 ≤ᵢ u.g (fun n => (p n).score r))
    (j : ℕ) (hj : j < r.k) : u.g (fun n => (p n).M j) ≼ 1 :=
  (show High u p r.toWeights (fun _ => r.k) from h).moment
    (.of_forall fun _ => hj)

/-- The augmented score is paid for by post-refinement score. -/
theorem Balanced.aug_gain (b : Balanced u p)
    {h' : ∀ n, (A n).Grade} (t : ∀ n, (A n).Move (p n).h (h' n))
    (b' : Balanced u (p.grade h'))
    (hc : u.g (fun n => (p.grade h' n).hatOff) ≺ 1)
    (r : Payment) :
    u.g (fun n => (p n).aug r) ≤ᵢ u.g (fun n => (p.grade h' n).score r) := by
  gtrop u [b.hat_gain t b' hc, fun n => (p n).score_grade r (t n)] with [Plan.aug]

def Plan.target {a : Arena κ} {l : ℕ} (q : Plan a l) (r : Payment) :=
  q.score r + signCoeff ^ 2 * (q.S - q.gg false)

theorem Balanced.target_lead (b : Balanced u p) (r : Payment) :
    u.g (fun n => (p n).score r) ≤ᵢ u.g (fun n => (p n).target r) := by
  gtrop u [b.gg_eq false, fun n => (p n).D_le] with [Plan.target]

/-- To be proved by compression and matrix perturbation: gain in
score proportional to uncentralized energy. -/
def Gain (u : Line) (A : ℕ → Arena κ) : Prop :=
  ∀ {m} (p : Plans A m), Balanced u p →
    ∀ r : Payment, 1 ≤ᵢ u.g (fun n => (p n).score r) →
    ∃ (m' : ℕ → ℕ) (p' : Plans A m'), Balanced u p' ∧
      u.g (fun n => (p n).target r) ≤ᵢ u.g (fun n => (p' n).score r)

namespace Gain

variable (g : Gain u A)
include g

/-- Get a high-scoring and centralized sequence, for a single payment. -/
theorem full (b : Balanced u p) (r : Payment) (hi : 1 ≤ u.g (fun n => (p n).score r)) :
    ∃ (k : ℕ → ℕ) (q : Plans A k), Balanced u q ∧
      1 ≤ᵢ u.g (fun n => (q n).score r) ∧
      u.g (fun n => (q n).D) ≈ᵢ u.g (fun n => (q n).S) := by
  -- To maximize, allow all plans with the slope and envelope conditions.
  let X n := (l : ℕ) × Plan (A n) l
  let P (q : ∀ n, X n) :=
    u.g (fun n => (q n).2.E) ≺ 1 ∧ u.g (fun n => (q n).2.slope) ≺ 1
  have hd (a : ℕ → (∀ n, X n)) (ha : ∀ j, P (a j)) :
      ∀ᶠ k in u.diag atTop, P (fun n => a (k n) n) :=
    (u.diag_much (f := fun j n => (a j n).2.E) (.of_forall fun j => (ha j).1)).and
      (u.diag_much (f := fun j n => (a j n).2.slope) (.of_forall fun j => (ha j).2))
  let x : ∀ n, X n := fun n => ⟨m n,p n⟩
  have hx : P x := ⟨b.env, b.slope⟩
  obtain ⟨y,hy,hmax⟩ := u.maximize P hd (fun _ q => q.2.score r) r.cap
    (fun q _ => u.le fun n => (q n).2.score_cap r) ⟨x,hx,hi⟩
  let q : Plans A (fun n => (y n).1) := fun n => (y n).2
  have hq : 1 ≤ᵢ u.g (fun n => (q n).score r) := calc
    _ ≤ _ := hi
    _ ≤ᵢ _ := hmax x hx
  have hbal : Balanced u q :=
    ⟨b.sound, hy.1, hy.2, (show High u q r.toWeights (fun _ => r.k) from hq).fourth⟩
  refine ⟨_, q, hbal, hq, ?_⟩
  -- Maximality implies zero gain.
  obtain ⟨l,z,hz,hgain⟩ := g q hbal r hq
  have hle : u.g (fun n => (q n).target r) ≤ᵢ u.g (fun n => (q n).score r) :=
    hgain.trans (hmax (fun n => ⟨l n,z n⟩) ⟨hz.env,hz.slope⟩)
  gtrop u [hle, hbal.gg_eq false, signCoeff_pos, fun n => (q n).D_le] with [Plan.target]

/-- Now we can diagonalize for all moments. -/
theorem central (h : Strong u p) :
    ∃ (k : ℕ → ℕ) (q : Plans A k), Central u q := by
  obtain ⟨w,hw⟩ := h.weights
  choose d y hy hi hf using
    fun j => g.full h.toBalanced (w.take j) (hw j)
  let q (k : ℕ → ℕ) : Plans A (fun n => d (k n) n) := fun n => y (k n) n

  have hq : ∀ᶠ k in u.diag atTop, High u (q k) w k := by
    have h1 : u.g (fun _ => 1) = 1 := by simp only [g_pull]
    unfold High
    rw [← h1]
    exact u.diag_ale (g' := fun j n => (y j n).score (w.take j))
      (f := fun _ _ => 1) (.of_forall fun j => by rw [h1]; exact hi j)

  have he : ∀ᶠ k in u.diag atTop, Central u (q k) := by
    filter_upwards [hq, u.diag_self atTop,
      u.diag_much (f := fun j n => (y j n).E) (.of_forall fun j => (hy j).env),
      u.diag_much (f := fun j n => (y j n).slope) (.of_forall fun j => (hy j).slope),
      u.diag_ale (f := fun j n => (y j n).S) (g' := fun j n => (y j n).D)
        (.of_forall fun j => (hf j).symm.le)]
      with k hk ht he hs hd
    refine {
      sound := h.sound
      env := he
      slope := hs
      fourth := hk.fourth
      gap := hk.gap
      moment := fun j => hk.moment (ht.eventually_gt_atTop j)
      full := ?_
    }
    gtrop u [hd, fun n => (q k n).D_le] with [q]
  obtain ⟨k, hk⟩ := he.exists
  exact ⟨_, q k, hk⟩

end Gain

end OAI.NumberTheory.BSD.RADCOM.Frames
