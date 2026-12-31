module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Repeat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Treads
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Telescope
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Sprit

/-! Horizontal versus vertical energies from arbitrarily precise spans. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open scoped Ac
open _root_.CategoryTheory Double Depths Diagonal
namespace Lens

variable (ω : Lens) {D : Cloud} {t d k : ℝ} {C : TriCat.{0}}
  {P : Price C} {w : C → ℝ} (hc : P.Capped w 1)
  {F : Frame D t C} (sound : F.Sound P w k)
  {X Y J : D.N} {Z T : C}

local notation "Φ" => ω.E P w
local notation "cv*" => cv D t
local notation "r" => D.W.rank

include hc sound

/-- Compare z to a marked test. Two coefficient lengths agree (d × rank X):
for z, panel for a slot J of rank d/t; for comparison, depth d mark
(but arrow evaluated on full panel). Use Span to decompose z into grades;
on each, postcompose to reach a repeat of the comparison up to controlled
overlap cost. No size condition on either target. -/
theorem sweep (hk : 0 ≤ k) (hd : 0 < d) (hd' : d ≤ t)
    (c : D.W.Mat X X) (f : D.W.Mat X Y)
    (h : D.W.Mat (X ⊗ₒ J) (Y ⊗ₒ J))
    (hr : r J = d / t) (mark : (D.W.coeff c t).range = Depths.D (t-d) _)
    (span : ∀ δ : ℝ, 0 < δ → ∃ s : Span D J, s.Good t d f h δ)
    (u : F.obj Y ⟶ Z) (hz : P.Low (1 / 8) Z)
    (z : F.obj (X ⊗ₒ J) ⟶ T)
    (down : T ⟶ (F.T J).obj Z) (hz' : z ≫ down = F.act h ≫ F.boost J u) :
    Φ z ≤ Φ (F.act (c ≫ₐ f) ≫ u) + k / t * (d * r X) * (8 * (d / t) + 24 * ω.ε^2) := by
  have ht := hd.trans_le hd'
  have nn := div_nonneg hk ht.le
  apply telescope (ω.nonpos hc _ (sound.narrow _).1) nn (by positivity) (r X + 1)
  intro δ hδ
  obtain ⟨s, g⟩ := span δ hδ
  let p := board (t := t) (X ⊗ₒ J)
  refine ⟨s.n, fun i => ω.level P w (L := F.L) p z (tread s t X i),
    fun i => (len _).sb (tread s t X i), fun i => r (s.V i),
    fun i => r X * s.excess t d i + s.flaw t f h i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> beta_reduce
  · erw [tread_low g, ω.base hc]
  · erw [tread_top g, ω.top hc]
    rfl
  · rw [tread_low g, Length.sb_bot]
  · rw [tread_top g, Length.sb_top, D.W.len_pane, max_eq_left ht.le, D.R.rank_tensor, hr]
    field_simp
  · rw [g.mass, mul_div_assoc]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left g.excess.le (D.W.rank_nonneg X)) g.flaw.le

  intro i hi
  obtain ⟨m, e⟩ := Caravel.sweep sound _ (g.port_supports i) u
  have sq : z ≫ down ≫ m = F.act (h ≫ₐ stepPort s Y i) ≫ F.boost _ u := by
    rw [← Category.assoc, hz', Category.assoc, ← e, Caravel.act_seq, Category.assoc]
    rfl

  have gap : cv* (h ≫ₐ stepPort s Y i) -
      (cv* (stepPort s X i) ≫ₐ cv* (D.R.active.wr f (s.V i))) = cv* (stepGap s f h i) := by
    rw [← cv_seq, ← cv_sub]
    rfl
  refine (ω.overlap hc (show_frame sound nn) p z (board _) _ (cv* (h ≫ₐ stepPort s Y i))
    (cv* (D.R.active.wr c (s.V i))) (cv* (D.R.active.wr f (s.V i)))
    (tread_grade g i hi) (by rw [gap]; exact tread_good g i hi)
    _ ((sound.acts _).low hz) _ sq).trans_eq ?_
  have hm := Mark.range_wr D t d (s.V i) c hd.le hd' mark
  rw [tread_excess s i hm, gap, tread_gap, len_cv_range hd.le hd' hm,
    D.R.rank_tensor, ← mul_assoc d, ← cv_seq, ← D.R.active.wr_seq]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (ω.amplify hc sound u (c ≫ₐ f) _) rfl) rfl

end Lens
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
