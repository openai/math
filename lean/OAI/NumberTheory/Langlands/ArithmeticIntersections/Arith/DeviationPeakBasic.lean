module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationMore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI

/-!
# Concentrating bundles: basic calculus
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open Filter Topology

variable {I : Type*} {R : Arith} {l : Filter I}

private theorem iso_rank {A B : R.Bundle} (e : IsoA A.obj B.obj) :
    A.rank = B.rank :=
  (R.rank_iso A.iso).symm.trans ((R.rk_iso e).trans (R.rank_iso B.iso))

namespace Bundle.Firm

variable {A B : R.Bundle} {x y : ℝ}

section
variable [Coherent R]

theorem deg (h : A.Firm x) : A.deg = x := by
  have := A.abs_le_dAbs x
  simpa [h.rank, h.dAbs, sub_eq_zero] using this

theorem avg (h : A.Firm x) : A.avg = x := by simp [Bundle.avg, h.deg, h.rank]

theorem dPlus (h : A.Firm x) : A.dPlus x = 0 :=
  le_antisymm ((A.dPlus_le_dAbs x).trans_eq h.dAbs) (A.dPlus_nonneg x)

theorem dNeg (h : A.Firm x) : A.dNeg x = 0 :=
  le_antisymm ((A.dNeg_le_dAbs x).trans_eq h.dAbs) (A.dNeg_nonneg x)

theorem neutral (h : A.Firm 0) : A.Neutral := A.neutral_iff_dAbs.mpr h.dAbs

theorem iso (h : A.Firm x) (e : IsoA A.obj B.obj) : B.Firm x :=
  ⟨(iso_rank e).symm.trans h.rank, (A.dAbs_iso B e x).symm.trans h.dAbs⟩

theorem shift_iff (v : Place R) (a : ℝ) :
    (A.shift v a).Firm x ↔ A.Firm (x - v.weight * a) := by
  constructor <;> intro h <;> refine ⟨h.rank, ?_⟩
  · rw [← dAbs_shift]; exact h.dAbs
  · rw [dAbs_shift]; exact h.dAbs

theorem shift (h : A.Firm x) (v : Place R) (a : ℝ) :
    (A.shift v a).Firm (x + v.weight * a) := by simpa [shift_iff] using h

end

variable [Compatible R] [DeviationAPI]

/-- Equality treating a firm right factor as a shift. -/
theorem dAbs_tensor (A : R.Bundle) (h : B.Firm y) (x : ℝ) :
    (A.tensor B).dAbs (x+y) = A.dAbs x := by
  apply le_antisymm
  · simpa [h.rank, h.dAbs] using A.dAbs_tensor_le B x y
  · simpa [h.rank, h.avg] using A.dAbs_tensor_ge B x

theorem tensor (h : A.Firm x) (h' : B.Firm y) : (A.tensor B).Firm (x+y) :=
  ⟨by
      rw [show (A.tensor B).rank = A.rank * B.rank from R.rank_tensor ..,
        h.rank, h'.rank, one_mul],
    (h'.dAbs_tensor A _).trans h.dAbs⟩

end Bundle.Firm

namespace Peaks

variable {A B : I → R.Bundle} {x y : I → ℝ}

theorem of_firm (h : ∀ᶠ i in l, (A i).Firm (x i)) : Peaks l A x :=
  ⟨tendsto_const_nhds.congr' (h.mono fun _ h => h.rank.symm),
    tendsto_const_nhds.congr' (h.mono fun _ h => h.dAbs.symm)⟩

theorem rank_pos (h : Peaks l A x) : ∀ᶠ i in l, 0 < (A i).rank :=
  h.rank.eventually (lt_mem_nhds zero_lt_one)

theorem comp (h : Peaks l A x) {J : Type*} {p : Filter J} {g : J → I}
    (hg : Tendsto g p l) : Peaks p (fun i => A (g i)) (fun i => x (g i)) :=
  ⟨h.rank.comp hg, h.dAbs.comp hg⟩

theorem mono (h : Peaks l A x) {p : Filter I} (hp : p ≤ l) : Peaks p A x :=
  ⟨h.rank.mono_left hp, h.dAbs.mono_left hp⟩

section
variable [Coherent R]

theorem iso' (h : Peaks l A x)
    (e : ∀ᶠ i in l, Nonempty (IsoA (A i).obj (B i).obj)) : Peaks l B x :=
  ⟨h.rank.congr' (e.mono fun _ e => iso_rank e.some),
   h.dAbs.congr' (e.mono fun _ e => Bundle.dAbs_iso _ _ e.some _)⟩

theorem iso (h : Peaks l A x) (e : ∀ i, IsoA (A i).obj (B i).obj) : Peaks l B x :=
  h.iso' (.of_forall fun i => ⟨e i⟩)

theorem dPlus (h : Peaks l A x) : Tendsto (fun i => (A i).dPlus (x i)) l (𝓝 0) :=
  squeeze_zero (fun _ => Bundle.dPlus_nonneg ..) (fun _ => Bundle.dPlus_le_dAbs ..) h.dAbs

theorem dNeg (h : Peaks l A x) : Tendsto (fun i => (A i).dNeg (x i)) l (𝓝 0) :=
  squeeze_zero (fun _ => Bundle.dNeg_nonneg ..) (fun _ => Bundle.dNeg_le_dAbs ..) h.dAbs

theorem deg_sub (h : Peaks l A x) :
    Tendsto (fun i => (A i).deg - x i * (A i).rank) l (𝓝 0) := by
  simpa [Bundle.dNeg] using h.dPlus.sub h.dNeg

theorem deg {c : ℝ} (h : Peaks l A (fun _ => c)) : Tendsto (fun i => (A i).deg) l (𝓝 c) := by
  simpa using h.deg_sub.add (h.rank.const_mul c)

theorem avg_sub (h : Peaks l A x) :
    Tendsto (fun i => (A i).avg - x i) l (𝓝 0) := by
  have := h.deg_sub.div h.rank one_ne_zero
  rw [zero_div] at this
  apply this.congr'
  filter_upwards [h.rank_pos] with i hi
  simp only [Pi.div_apply, Bundle.avg, sub_div, mul_div_cancel_right₀ _ hi.ne']

theorem avg {c : ℝ} (h : Peaks l A (fun _ => c)) : Tendsto (fun i => (A i).avg) l (𝓝 c) := by
  simpa using h.avg_sub.add_const c

theorem change (h : Peaks l A x) (e : Tendsto (fun i => x i - y i) l (𝓝 0)) :
    Peaks l A y := by
  refine ⟨h.rank, ?_⟩
  have := h.dAbs.add (e.abs.mul h.rank)
  rw [abs_zero, zero_mul, add_zero] at this
  refine squeeze_zero (fun _ => Bundle.dAbs_nonneg ..) (fun i => ?_) this
  linarith [abs_le.mp ((A i).dAbs_lipschitz (x i) (y i))]

theorem at_avg (h : Peaks l A x) : Peaks l A (fun i => (A i).avg) :=
  h.change (by simpa using h.avg_sub.neg)

theorem shift_iff (v : Place R) (a : I → ℝ) :
    Peaks l (fun i => (A i).shift v (a i)) x ↔
      Peaks l A (fun i => x i - v.weight * a i) := by
  constructor <;> intro h <;> refine ⟨h.rank, ?_⟩ <;> simpa [Bundle.dAbs_shift] using h.dAbs

theorem shift (h : Peaks l A x) (v : Place R) (a : I → ℝ) :
    Peaks l (fun i => (A i).shift v (a i)) (fun i => x i + v.weight * a i) := by
  simpa [shift_iff] using h

end

variable [Compatible R] [DeviationAPI]

theorem tensor (h : Peaks l A x) (h' : Peaks l B y) :
    Peaks l (fun i => (A i).tensor (B i)) (fun i => x i + y i) := by
  constructor
  · have := h.rank.mul h'.rank
    rw [one_mul] at this
    exact this.congr (fun _ => (R.rank_tensor ..).symm)
  · have := (h'.rank.mul h.dAbs).add (h.rank.mul h'.dAbs)
    simp only [mul_zero, add_zero] at this
    exact squeeze_zero (fun _ => Bundle.dAbs_nonneg ..)
      (fun _ => Bundle.dAbs_tensor_le ..) this

end Peaks
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
