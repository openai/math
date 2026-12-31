module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Mark

/-!
# Mark with strict margin
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Filter Topology

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {D : Stage p N (.fixed L)}
variable {w : World D} {x : Book N} {Y Z : FixedRaw p L} {b d : ℝ}

def Better (w : World D) (x : Book N) (Y : FixedRaw p L) (b : ℝ) : Prop :=
  ∃ d > b, w.Mark x Y d

lemma Mark.better (h : w.Mark x Y b) (hd : d < b) : w.Better x Y d := ⟨_,hd,h⟩

lemma Better.mark (h : w.Better x Y b) : w.Mark x Y b := by
  obtain ⟨_,he,h⟩ := h
  exact h.mono he.le

lemma Better.near (h : w.Better x Y b) : ∀ᶠ d in 𝓝 b, w.Mark x Y d := by
  obtain ⟨_,he,h⟩ := h
  filter_upwards [ge_mem_nhds he] with _ hle
  exact h.mono hle

variable [Engine] [Nontrivial N]

lemma Better.zero : w.Better x 0 b := Mark.zero.better (lt_add_one _)

lemma Better.add (h : w.Better x Y b) (k : w.Better x Z b) : w.Better x (Y+Z) b := by
  obtain ⟨_,he,h⟩ := h
  obtain ⟨_,hd,k⟩ := k
  exact ⟨_,lt_min he hd,(h.mono (min_le_left ..)).add (k.mono (min_le_right ..))⟩

lemma Better.neg (h : w.Better x Y b) : w.Better x (-Y) b := by
  obtain ⟨_,he,h⟩ := h
  exact ⟨_,he,h.neg⟩

lemma Better.pow (h : w.Better x Y b) {n : ℕ} (hn : 0 < n) : w.Better x (Y^n) (n*b) := by
  obtain ⟨_,he,h⟩ := h
  exact ⟨_,mul_lt_mul_of_pos_left he (by positivity),h.pow n⟩

omit [Nontrivial N] in
lemma Better.root {n : ℕ} (h : w.Better x (Y^n) (n*b)) (hy : w.Compact Y) (hn : 0 < n) :
    w.Better x Y b := by
  obtain ⟨d,he,h⟩ := h
  have hn' : 0 < (n : ℝ) := by positivity
  refine ⟨d/n,(lt_div_iff₀' hn').mpr he, Mark.root ?_ hy hn⟩
  rwa [mul_div_cancel₀ _ hn'.ne']

lemma better_sum {ι : Type*} (s : Finset ι) {f : ι → FixedRaw p L}
    (h : ∀ i ∈ s, w.Better x (f i) b) : w.Better x (∑ i ∈ s, f i) b :=
  s.sum_induction f (w.Better x · b) (fun _ _ => Better.add) Better.zero h

lemma Mark.with_coeff (h : w.Mark x Y b) (c : QpBar p)
    (hc : ‖c‖ < Real.exp (b-d)) : w.Better x (algebraMap _ _ c * Y) d := by
  obtain ⟨e,he,he'⟩ := exists_between hc
  have ep := (norm_nonneg _).trans_lt he
  rw [← Real.exp_log ep] at he he'
  rw [Real.exp_lt_exp] at he'
  have hg : Grade c (-Real.log e) := by simpa [Grade] using he.le
  exact ((Mark.scalar c hg).mul h).better (by linarith)

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
