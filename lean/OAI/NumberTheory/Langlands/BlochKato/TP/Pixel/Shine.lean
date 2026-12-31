module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.StepAPI.Step
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Window
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.JetBound.RapidExp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidTools

/-!
# Pixel: height step

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


open Studio Real Set

variable {K : Type} [Group K] [TopologicalSpace K]

def shineCost (δ a h : ℝ) (j : ℕ) :=
  a^5 * (2^j * (h * (2 * ((max 1 δ⁻¹)^j * Window.bill j))))

structure Shines (δ a l r h : ℝ) (p : Seam K) : Prop where
  span : Span p (l-δ) (r+δ) h
  one (z) : z.1.toAdd ∈ Icc l r → p z = h
  box : p.InBox (log a)
  level : p.Level (coarse K)
  cost (j) : p.weight j ≤ shineCost δ a h j

lemma shines {δ a l r h : ℝ} (d : 0 < δ) (lr : l ≤ r) (n : 0 ≤ h)
    (u : exp (-(l-δ)) ≤ a) (v : exp (r+δ) ≤ a) :
    ∃ p : Seam K, Shines δ a l r h p := by
  have o := (exp_pos _).trans_le u
  let m := max 1 δ⁻¹
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left ..)
  have w : 1/m ≤ δ := by
    rw [one_div,inv_le_comm₀ hm d]
    exact le_max_right ..
  have le := (sub_le_self l d.le).trans lr
  let f := h • Window.shade m (l-δ) r
  have sup (x) (hx : f x ≠ 0) : x ∈ Icc (l-δ) (r+δ) := by
    obtain ⟨b,c⟩ := Window.shade_support hm le (right_ne_zero_of_mul hx)
    exact ⟨b.le,c.le.trans (by gcongr)⟩

  have box (x) (hx : f x ≠ 0) : |x| ≤ log a := by
    obtain ⟨b,c⟩ := sup x hx
    exact abs_le.mpr ⟨(neg_le.mp ((le_log_iff_exp_le o).mpr u)).trans b,
      c.trans ((le_log_iff_exp_le o).mpr v)⟩
  let F (z : TimeGroup K) := f z.1.toAdd
  have A (j) : Across (cone 4) j (balanced F) (shineCost δ a h j) := by
    intro g
    change JetBound _ _ (fun x => exp (x/2) * f x) _
    rw [show (fun x => exp (x/2) * f x) = (fun x => exp ((1/2)*x) • f x) by
      ext x; simp [div_eq_mul_inv, mul_comm]]
    have sh := (Window.shade_bound (le_max_left 1 δ⁻¹) (l-δ) r j).smul h
    rw [abs_of_nonneg n] at sh
    have e := JetBound.exponential (1/2) j
    rw [show max 1 |(1:ℝ)/2| = 1 by norm_num, one_pow] at e
    have g := e.product (u := fun t => -(1/2*t)) sh (by simp)
    rw [one_mul] at g
    rw [shineCost, show a^5 = exp (5 * log a) by simpa [exp_log o] using (exp_nat_mul (log a) 5).symm]
    refine g.on_support _ (by unfold cone; fun_prop) (by fun_prop) (fun x hx => ?_)
    have := box x (right_ne_zero_of_mul hx)
    unfold cone
    linarith [le_abs_self x,abs_nonneg x]

  have c : Factors F (coarse K) := fun _ _ _ _ => rfl
  let p : Seam K := ⟨F,⟨_,c⟩,fun j => ⟨_,A j⟩⟩
  refine ⟨p,?_,?_,fun _ => box _,c,fun j => Seam.weight_le (A j)⟩
  · exact ⟨by linarith, n, fun _ => mul_nonneg n (Window.shade_nonneg hm.le le _),
      fun _ => mul_le_of_le_one_right n (Window.shade_le_one ..),
      fun _ hz => sup _ hz.ne'⟩
  · intro z hz
    change h * Window.shade m _ _ _ = h
    rw [Window.shade_one hm ⟨by linarith [hz.1],hz.2⟩, mul_one]

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
