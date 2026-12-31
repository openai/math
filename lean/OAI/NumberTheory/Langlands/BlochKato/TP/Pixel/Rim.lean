module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gentle

/-!
# Pixel: shifted grid

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

open Real Set

variable {B : Type} [Fintype B]

def peg (w u : ℝ) (k : B → ℤ) (b : B) := u + 2 * w * k b

variable {w u v ρ : ℝ}

private lemma spacing (hw : 0 < w) {j k : ℤ} (ne : j ≠ k) :
    2*w ≤ |2*w*j - 2*w*k| := by
  have h : 1 ≤ |(j:ℝ) - k| := by exact_mod_cast (show 1 ≤ |j-k| by rw [le_abs]; omega)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2*w)]
  exact le_mul_of_one_le_right (by positivity) h

lemma peg_spacing (hw : 0 < w) (u) {j k : B → ℤ} (ne : j ≠ k) :
    2*w ≤ dist (peg w u j) (peg w u k) := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ne
  refine le_trans ?_ (dist_le_pi_dist _ _ b)
  simpa [peg, Real.dist_eq] using spacing hw hb

def Rim (w ρ u x : ℝ) : Prop :=
  ∃ k : ℤ, |x - (u + 2*w*k + w)| < ρ

lemma Rim.unique (hw : 0 < w) {x : ℝ} (a : Rim w ρ u x) (b : Rim w ρ v x)
    (small : |u-v| ≤ w) : |u-v| < 2*ρ := by
  obtain ⟨j,a⟩ := a
  obtain ⟨k,b⟩ := b
  rw [abs_lt] at a b
  by_cases e : j = k
  · subst k; rw [abs_lt]; constructor <;> linarith
  refine small.trans_lt ?_
  rw [abs_le] at small
  rcases le_abs.mp (spacing hw e) with h|h <;> linarith

lemma peg_core (hw : 0 < w) {x : B → ℝ} (hρ : ρ ≤ w)
    (off : ∀ b, ¬Rim w ρ u (x b)) : ∃ k, dist x (peg w u k) ≤ w - ρ := by
  refine ⟨fun b => round ((x b - u)/(2*w)), (dist_pi_le_iff (sub_nonneg.mpr hρ)).mpr
    fun b => ?_⟩
  rw [peg,Real.dist_eq]
  let j := round ((x b - u)/(2*w))
  change |x b - (u + 2*w*j)| ≤ _
  have a := abs_sub_round ((x b - u)/(2*w))
  rw [div_sub' (by positivity), abs_div, abs_of_pos (by positivity : 0 < 2*w),
    div_le_iff₀ (by positivity), abs_le] at a
  by_contra! h
  apply off b
  rcases lt_abs.mp h with h|h
  · exact ⟨j, abs_lt.mpr (by dsimp [j]; constructor <;> linarith)⟩
  · exact ⟨j-1, abs_lt.mpr (by push_cast; dsimp [j]; constructor <;> linarith)⟩

lemma peg_finite (hw : 0 < w) (u C : ℝ) :
    Set.Finite {k : B → ℤ | ‖peg w u k‖ ≤ C} := by
  apply (Set.Finite.pi (fun _ : B =>
    finite_Icc ⌈(-C-u) / (2*w)⌉ ⌊(C-u) / (2*w)⌋)).subset
  intro k hk b _
  have h : |u + 2*w*k b| ≤ C := (norm_le_pi_norm (peg w u k) b).trans hk
  rw [abs_le] at h
  rw [mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  constructor <;> linarith

/-- Sum packing, charging at most f to each shift with no core. -/
lemma peg_pack {ι : Type} [Fintype ι] (hw : 0 < w)
    (hρ : ρ ≤ w) (s : ι → ℝ) (hs : ∀ i, s i ∈ Icc 0 w)
    (sep : Pairwise fun i j => 2*ρ ≤ |s i - s j|)
    (x : B → ℝ) {f : ℝ} (hf : 0 ≤ f) (loss : ι → ℝ) (le : ∀ i, loss i ≤ f)
    (free : ∀ i k, dist x (peg w (s i) k) ≤ w - ρ → loss i ≤ 0) :
    ∑ i, loss i ≤ Fintype.card B * f := by
  classical
  let D := {i // 0 < loss i}
  have h (i : D) : ∃ b, Rim w ρ (s i) (x b) := by
    by_contra! hh
    obtain ⟨k,h⟩ := peg_core hw hρ hh
    exact i.prop.not_ge (free _ k h)
  choose b hb using h
  have inj : Function.Injective b := by
    intro i j he
    ext
    by_contra ne
    have a := hb i
    rw [he] at a
    have hi := hs i; have hj := hs j
    rw [mem_Icc] at hi hj
    exact (sep ne).not_gt (a.unique hw (hb j)
      (abs_le.mpr (by constructor <;> linarith)))
  calc
    ∑ i, loss i ≤ ∑ i, (if 0 < loss i then f else 0) :=
      Finset.sum_le_sum fun i _ => by split; exact le i; exact not_lt.mp ‹_›
    _ = Fintype.card D * f := by
      rw [← Finset.sum_filter]
      simp [D, Fintype.card_subtype]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Fintype.card_le_of_injective b inj) hf


end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
