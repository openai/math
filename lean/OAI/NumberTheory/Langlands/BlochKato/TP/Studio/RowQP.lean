module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Reel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Selector

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

variable {I : ℕ → Type} {f g : RowSeq I ℝ}

/-- Uniform quasipolynomial bound. -/
def RowQP (f : RowSeq I ℝ) : Prop :=
  ∃ c : ℕ → ℝ, QP' c ∧ ∀ᶠ n in uf.f, ∀ i, |f n i| ≤ c n

lemma rowQP_iff : RowQP f ↔ f ∈ Aqp I := by
  rw [mem_Aqp, Selector.test_qp]
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨uf.cls c, hc, ?_⟩
    filter_upwards [h, UFrame.Germ.rep_cls (U := uf) c] with n hn he
    rwa [he]
  · rintro ⟨c,hc,h⟩
    exact ⟨c.rep, by simpa only [QP', UFrame.Germ.cls_rep] using hc, h⟩

namespace RowQP

lemma uniform {c : ℕ → ℝ} (h : QP' c) : RowQP (I := I) (fun n _ => c n) := by
  rw [rowQP_iff, mem_Aqp]
  intro b
  rw [b.eval_uniform]; exact h

lemma const (r : ℝ) : RowQP (I := I) (fun _ _ => r) :=
  uniform (qp_std r)

lemma zero : RowQP (I := I) (fun _ _ => 0) := const 0
lemma one : RowQP (I := I) (fun _ _ => 1) := const 1

lemma bound (h : RowQP f) :
    ∃ c : ℕ → ℝ, QP' c ∧ (∀ n, 1 ≤ c n) ∧ ∀ᶠ n in uf.f, ∀ i, |f n i| ≤ c n := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨fun n => max 1 (c n), ?_, fun _ => le_max_left ..,
    h.mono fun n hn i => (hn i).trans (le_max_right ..)⟩
  change QP (max 1 (uf.cls c))
  growth [hc, huge_N]

lemma of_abs_le (hf : RowQP f) (h : ∀ᶠ n in uf.f, ∀ i, |g n i| ≤ f n i) : RowQP g := by
  obtain ⟨c,hc,hf⟩ := hf
  refine ⟨c,hc,?_⟩
  filter_upwards [hf,h] with n fn hn
  exact fun i => (hn i).trans ((le_abs_self _).trans (fn i))

lemma congr (hf : RowQP f) (h : ∀ᶠ n in uf.f, ∀ i, f n i = g n i) : RowQP g := by
  obtain ⟨c,hc,hf⟩ := hf
  refine ⟨c,hc,?_⟩
  filter_upwards [hf,h] with n fn hn
  intro i
  rw [← hn]; exact fn i

lemma neg (hf : RowQP f) : RowQP (fun n i => -f n i) :=
  rowQP_iff.mpr ((Aqp I).neg_mem (rowQP_iff.mp hf))

lemma add (hf : RowQP f) (hg : RowQP g) : RowQP (fun n i => f n i + g n i) :=
  rowQP_iff.mpr ((Aqp I).add_mem (rowQP_iff.mp hf) (rowQP_iff.mp hg))

lemma sub (hf : RowQP f) (hg : RowQP g) : RowQP (fun n i => f n i - g n i) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma mul (hf : RowQP f) (hg : RowQP g) : RowQP (fun n i => f n i * g n i) :=
  rowQP_iff.mpr ((Aqp I).mul_mem (rowQP_iff.mp hf) (rowQP_iff.mp hg))

lemma pow (hf : RowQP f) (k : ℕ) : RowQP (fun n i => f n i ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

lemma abs (hf : RowQP f) : RowQP (fun n i => |f n i|) := by
  obtain ⟨c,hc,hf⟩ := hf
  exact ⟨c,hc,by simpa only [abs_abs]⟩

lemma max (hf : RowQP f) (hg : RowQP g) : RowQP (fun n i => max (f n i) (g n i)) := by
  apply (hf.abs.add hg.abs).of_abs_le
  filter_upwards with n i
  rcases le_total (f n i) (g n i) with h | h
  · simp [max_eq_right h]
  · simp [max_eq_left h]

lemma min (hf : RowQP f) (hg : RowQP g) : RowQP (fun n i => min (f n i) (g n i)) := by
  apply (hf.abs.add hg.abs).of_abs_le
  filter_upwards with n i
  rcases le_total (f n i) (g n i) with h | h
  · simp [min_eq_left h]
  · simp [min_eq_right h]

end RowQP

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
