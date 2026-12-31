module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Picard
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Sensors: family helpers

The reported gap bound in full-place units (here using the sector window
to do that sector's calculation). Also, for separation it suffices to
treat a multiple of a given idèle class.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

variable {B : Base} {F : GField} {γ : Additive (PicZero F)} {C : ℝ}

theorem time_pos (z : Z F) (w : FinPlace F) : 0 < time z w :=
  div_pos (mul_pos (Real.exp_pos _) (Real.log_pos (by exact_mod_cast w.one_lt_q))) (by norm_num)

namespace Family

variable (f : Family B F)

section

variable {f}

lemma Valid.degree_bound (h : f.Valid γ C)
    (z : Z F) {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    -(C * Real.exp z.1 : ℝ) ≤ f.register.d (f.cut z l) ∧
      f.register.d (f.cut z l) ≤ 0 := by
  have hup := h.neutral.nonpos (f.cut z l)
  refine ⟨?_, hup⟩
  obtain ⟨U,hU⟩ := h.rational z hl
  have htop := (hup.trans_lt (show _ < ⊤ from EReal.coe_lt_top _)).ne
  have hbot : f.register.d (f.cut z l) ≠ ⊥ := by
    rw [← hU]
    exact ((EReal.bot_lt_coe _).trans_le (f.register.deg_le_d_fiber U)).ne'
  exact (EReal.coe_toReal htop hbot) ▸ EReal.coe_le_coe_iff.mpr
    (neg_le.mp (h.cheap z hl))

end

/-- Directed deficit in full-place units, using the sector place for both
specializations. -/
def fullDir (w : FinPlace F) (t : ℝ) (U V : f.register.Cut) : ℝ :=
  let v := B.place F.toLField (.finite w)
  let X := v.canSpec.sp 0 t f.register U
  let Y := v.canSpec.sp 0 t f.register V
  B.R.deg X.obj - B.R.deg (X ⊓ Y).obj

def fullGap (z : Z F) (l : ℝ) (w : FinPlace F) (a : ℕ) : ℝ :=
  let z' := z + a • Δ w
  let t := time z w
  (f.fullDir w (l*t) (f.cut z l) (f.base z') + f.fullDir w (l*t) (f.cut z' l) (f.base z)) / t

lemma gap_eq (z : Z F) (l : ℝ) (w : FinPlace F) (a : ℕ) :
    f.gap z l w a = f.fullGap z l w a / (B.place F.toLField (.finite w)).weight := by
  have hd t U V : f.dir w t U V =
      f.fullDir w t U V / (B.place F.toLField (.finite w)).weight := by
    dsimp only [dir, fullDir, Arith.Place.len]
    rw [sub_div]
  dsimp only [gap, fullGap]
  rw [hd, hd, ← add_div, div_right_comm]

/-- Power bound in manuscript units (even omitting a factor `a`).
`ps` can be any finite family of rational primes split completely,
`wp p` the places above `p`. -/
theorem Valid.full_power [B.Regular] {f : Family B F}
    (h : f.Valid γ C) (hC : 1 ≤ C)
    (z) {l j : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1) (hj : C ≤ j)
    (ps : Finset Nat.Primes) (wp : Nat.Primes → Finset (FinPlace F))
    (hw : ∀ p ∈ ps, Real.log p.val ∈ Set.Ico j (j + 1) ∧ (wp p).card = F.d ∧
      ∀ w ∈ wp p, w.p = p ∧ w.q = p.val ∧ absDegree w.toPlace.Comp = 1)
    (a : ℕ) :
    ∑ p ∈ ps, Real.log p.val / p.val * (∑ w ∈ wp p, f.fullGap z l w a)^16 ≤
      C * ((j+1) * Real.exp (-j)) := by
  refine le_trans (le_of_eq ?_) (h.unit_power z hl hj (hC.trans hj) ps wp ?_ a)
  · refine Finset.sum_congr rfl fun p hp => ?_
    congr 2
    refine Finset.sum_congr rfl fun w hw' => ?_
    rw [gap_eq, Base.Regular.weight, Place.weight, ((hw p hp).2.2 w hw').2.2]
    simp [F.d_pos.ne']
  · exact fun p hp => ⟨(hw p hp).1,(hw p hp).2.1,
      fun w hm => ⟨((hw p hp).2.2 w hm).1,((hw p hp).2.2 w hm).2.1⟩⟩

def shift (δ : Additive (PicZero F)) : Family B F where
  register := f.register
  cut z := f.cut ((0,δ)+z)

lemma gap_shift (δ : Additive (PicZero F)) (z l w a) :
    (f.shift δ).gap z l w a = f.gap ((0,δ)+z) l w a := by
  dsimp only [gap, base, dir, shift, time]
  rw [add_assoc, Prod.fst_add, zero_add]

theorem of_multiple (n : ℕ) (h : f.Valid (n • γ) C) :
    ∃ g : Family B F, g.Valid γ C := by
  have : ∃ δ, (f.shift δ).base (0,γ) ≠ (f.shift δ).base 0 := by
    by_contra! hn
    have hi (k : ℕ) : f.base (0,k • γ) = f.base 0 := by
      induction k with
      | zero =>
        rw [zero_smul]
        rfl
      | succ k ih =>
        have hd : ((0,k • γ):Z F) + (0,γ) = (0,(k+1) • γ) := by simp [add_smul]
        rw [← hd, ← ih]
        simpa [base,shift] using hn (k • γ)
    exact h.sep (hi n)
  obtain ⟨δ,hδ⟩ := this
  refine ⟨f.shift δ, h.rank,h.neutral, fun _ => h.rational _, fun _ => h.le _,
    fun _ => h.near _, fun z {l} hl => ?_, hδ, fun ε hε => ?_,
    fun z {_ _} s a hj hl hs => ?_⟩
  · have c := h.cheap ((0,δ)+z) hl
    rw [Prod.fst_add, zero_add] at c
    exact c
  · filter_upwards [h.cont ε hε] with t ht z
    have c := ht ((0,δ)+z)
    rw [add_assoc] at c
    exact c
  · simp_rw [gap_shift]
    exact h.power _ s a hj hl hs

end Family
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
