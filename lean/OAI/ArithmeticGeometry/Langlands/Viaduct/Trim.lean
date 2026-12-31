module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Trim.Tree
public import Mathlib.Topology.Algebra.Group.Order
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Simultaneous trim

`Descender.trim`: ret:trim of the fifth manuscript.
A nonnegative tolerance per position; may use zero to leave uncut
positions out of the sum. Input cuts are kept; output cuts are removed.
We give **local** selectors and their bounds, then state the trimming
property of the selectors: one choice per factor already works for
every map (even when repeated in different tensor products).
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Trim

open NumberTheory.Langlands

open Filter _root_.Topology MeasureTheory

section

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Score zero on the cut and minus one on the quotient. -/
def input (x : L) : Score L := (Score.ind x).addConst (-1)

omit [Ranked L] [CutOK L] in
private theorem input_range (x : L) : (input x).InRange (-1) 0 := by
  simpa [input] using (Score.inRange_ind x).addConst (-1)

private theorem mark_input {F : Score L} (hF : F.InRange (-1) 0) (d : ℝ) :
    d * (rk (⊤ : L) - rk (F.gt (-d))) ≤ -F.mean := by
  rw [← F.law_real_univ, ← F.law_real_Ioi, ← measureReal_compl measurableSet_Ioi, Score.mean,
    ← integral_neg]
  rw [show (Set.Ioi (-d))ᶜ = {x | d ≤ -x} by ext; simp; constructor <;> intro <;> linarith]
  exact mul_meas_ge_le_integral_of_nonneg
    ((Score.ae_le_iff.mpr hF.2).mono fun _ hx => neg_nonneg.mpr hx)
    (Integrable.neg hF.l2.l1) d

private theorem mark_output {G : Score L} (hG : G.InRange 0 1) (e : ℝ) :
    e * rk (G.ge e) ≤ G.mean := by
  rw [← G.law_real_Ici]
  exact mul_meas_ge_le_integral_of_nonneg (Score.ae_ge_iff.mpr hG.1) hG.l2.l1 e

private theorem input_mean (x : L) :
    (input x).mean = -(rk (⊤ : L) - rk x) := by
  rw [input, Score.addConst_eq_add, Score.mean_add (Score.bounded_ind x).l2.l1
    (Score.bounded_constant _).l2.l1, Score.mean_ind, Score.mean_constant]
  ring

end

variable {W : Ac.{0}} [Tensor W] {B H : WireSys W} {i : B.Emb H}
  [B.Independent] [B.Complete] [H.Independent] [H.Complete]

namespace Descender

variable (D : Descender i)

section

variable {X : W} {p : Span B X} {p' : Span H X} (hp : Align i p p')

def keep (x : p'.Cut) (d : ℝ) : p.Cut :=
  let F := D.lower hp (input x)
  if d = 0 then F.ge 0 else F.gt (-d)

def remove (x : p'.Cut) (d : ℝ) : p.Cut :=
  let G := D.lower hp (.ind x)
  if d = 0 then G.gt 0 else G.ge d

theorem keep_bound (x : p'.Cut) (d : ℝ) :
    d * (rk (⊤ : p.Cut) - rk (D.keep hp x d)) ≤ rk (⊤ : p'.Cut) - rk x := by
  by_cases hd : d = 0
  · rw [hd, zero_mul]
    exact sub_nonneg.mpr (rk_mono le_top)
  have h := mark_input (D.bounds hp (input_range x)) d
  simpa [keep, hd, D.mean hp (input_range x).bounded, input_mean] using h

theorem remove_bound (x : p'.Cut) (d : ℝ) :
    d * rk (D.remove hp x d) ≤ rk x := by
  by_cases hd : d = 0
  · rw [hd, zero_mul]
    exact rk_nonneg _
  have h := mark_output (D.bounds hp (Score.inRange_ind x)) d
  simpa [remove, hd, D.mean hp (Score.bounded_ind x)] using h

theorem keep_top {d : ℝ} (hd : 0 ≤ d) : D.keep hp ⊤ d = ⊤ := by
  have h : (input (⊤ : p'.Cut)).InRange 0 0 :=
    ⟨(Score.ge_eq_top ..).mp (by simp [input]), (input_range _).2⟩
  have h' := (D.bounds hp h).ge_eq_top le_rfl
  simp only [keep]
  rcases hd.eq_or_lt with rfl | hd
  · rwa [ite_eq_left rfl]
  rw [ite_eq_right hd.ne']
  exact top_unique (h'.ge.trans (Score.ge_le_gt _ (by linarith)))

theorem remove_bot {d : ℝ} (hd : 0 ≤ d) : D.remove hp ⊥ d = ⊥ := by
  have h : (Score.ind (⊥ : p'.Cut)).InRange 0 0 :=
    ⟨(Score.inRange_ind _).1, (Score.gt_eq_bot ..).mp (by simp)⟩
  simp only [remove]
  rcases hd.eq_or_lt with rfl | hd
  · rw [ite_eq_left rfl]
    exact (Score.gt_eq_bot ..).mpr (D.bounds hp h).2
  rw [ite_eq_right hd.ne']
  exact (D.bounds hp h).ge_eq_bot hd

private theorem shrink {d : ℝ} (hd : 0 < d) :
    Tendsto (fun c => c*d) (𝓝[<] 1) (𝓝[<] d) := by
  have h : Tendsto (fun c : ℝ => c) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.mul_const d, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with c (hc : c < 1)
  exact mul_lt_of_lt_one_left hd hc

private theorem tendsto_keep (x : p'.Cut) {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun c => (D.lower hp (input x)).ge (-c*d)) (𝓝[<] 1) (𝓝 (D.keep hp x d)) := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [keep]
  have hc : Tendsto (fun c => -c*d) (𝓝[<] 1) (𝓝[>] (-d)) := by
    simp only [neg_mul]
    exact tendsto_neg_nhdsLT.comp (shrink hd)
  simp only [keep, ite_eq_right hd.ne']
  exact (Score.tendsto_ge_right _ _).comp hc

private theorem tendsto_remove (x : p'.Cut) {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun c => (D.lower hp (.ind x)).gt (c*d)) (𝓝[<] 1) (𝓝 (D.remove hp x d)) := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [remove]
  simp only [remove, ite_eq_right hd.ne']
  exact (Score.tendsto_gt_left _ _).comp (shrink hd)

end

end Descender

variable {I J : Type} {X : I → W} {Y : J → W}
  {p : ∀ a, Span B (X a)} {p' : ∀ a, Span H (X a)}
  {q : ∀ b, Span B (Y b)} {q' : ∀ b, Span H (Y b)}

variable {s : Tree I} {t : Tree J}

/-- Map on tensor products vanishes on input tensor modulo output mask. -/
def Vanish (s : Tree I) (t : Tree J) (f : Arrow (s.cell p) (t.cell q))
    (u : ∀ a, (p a).Cut) (v : ∀ b, (q b).Cut) : Prop :=
  f.image (s.rect p u) ≤ t.mask q v

private theorem Vanish.gain {f : Arrow (s.cell p) (t.cell q)}
    {u : ∀ a, (p a).Cut} {v : ∀ b, (q b).Cut} (h : Vanish s t f u v) :
    f.Gain (s.tensor p (fun a => input (u a)))
      (t.tensor q (fun b => .ind (v b))) 1 := by
  have lo (a) := (input_range (u a)).2
  have hi (b) := (Score.inRange_ind (v b)).1
  intro x
  rcases le_or_gt x (-1) with hx | hx
  · apply le_trans _ (t.nonneg q hi _)
    rw [Score.ge_constant, ite_eq_left (by linarith)]
    exact le_top
  rcases lt_or_ge 0 x with hx' | hx'
  · apply le_trans (f.mono (s.nonpos p lo _))
    rw [Score.ge_constant, ite_eq_right hx'.not_ge, f.image_bot]
    exact bot_le
  refine (f.mono (s.le_rect p lo ?_)).trans (h.trans (t.mask_le q hi ?_))
  · intro a
    rw [input, Score.ge_addConst, Score.ge_ind, ite_eq_right (by linarith), ite_eq_left (by linarith)]
  · intro b
    rw [Score.ge_ind, ite_eq_right (by linarith), ite_eq_left (by linarith)]

namespace Descender

open scoped RankMetric

/-- Simultaneous trimming. `keep` and `remove` are independent of f.
See `keep_bound`, `remove_bound` for the price and `keep_top`, `remove_bot`
for uncut positions (eligible for tolerance zero). -/
theorem trim (D : Descender i)
    (hp : ∀ a, Align i (p a) (p' a))
    (hq : ∀ b, Align i (q b) (q' b))
    (s : Tree I) (t : Tree J)
    (f : Arrow (s.cell p) (t.cell q))
    (u : ∀ a, (p' a).Cut) (v : ∀ b, (q' b).Cut)
    (δ : I → ℝ) (η : J → ℝ)
    (hδ : ∀ a, 0 ≤ δ a) (hη : ∀ b, 0 ≤ η b)
    (budget : s.total δ + t.total η ≤ 1)
    (h : Vanish s t (f.lift (s.aligns hp) (t.aligns hq)) u v) :
    Vanish s t f
      (fun a => D.keep (hp a) (u a) (δ a))
      (fun b => D.remove (hq b) (v b) (η b)) := by
  let F a := D.lower (hp a) (input (u a))
  let G b := D.lower (hq b) (.ind (v b))
  have gain : f.Gain (s.tensor p F) (t.tensor q G) 1 :=
    D.gain_tree hp hq f (fun _ => (input_range _).bounded)
      (fun _ => Score.bounded_ind _) h.gain
  let a (c : ℝ) (x : I) := (F x).ge (-c * δ x)
  let b (c : ℝ) (y : J) := (G y).gt (c * η y)
  unfold Vanish
  refine le_of_tendsto_of_tendsto
    ((f.continuous.tendsto _).comp
      (s.rect_lim p (v := a) (fun x => D.tendsto_keep (hp x) _ (hδ x))))
    (t.mask_lim q (v := b) (fun y => D.tendsto_remove (hq y) _ (hη y))) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c ⟨hc,hc'⟩
  have price : c * t.total η < -c * s.total δ + 1 := by
    linear_combination hc' + c * budget
  exact (f.mono (s.rect_le p F δ (-c))).trans ((gain _).trans
    (((t.tensor q G).ge_le_gt price).trans (t.le_mask q G η c)))

end Descender

end OAI.ArithmeticGeometry.Langlands.Viaduct.Trim
