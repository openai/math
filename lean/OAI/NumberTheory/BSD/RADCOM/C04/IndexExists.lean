module
public import OAI.NumberTheory.BSD.RADCOM.C04.Index
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04

namespace TI

variable {s : Finset ℕ} {G : Nat.Primes → Prop} {A : HMat ℕ}

/-- Every rational positive semidefinite matrix is a weight (with scalar zero). -/
lemma exists_wt_zero (hn : 0 ≤ A) (hs : A.On s) (hr : A.EntriesIn qRat) :
    ∃ x : TI, Legal G s x ∧ wt x = (A, 0) := by
  refine ⟨∑ i ∈ s, wall' (A.ldlRow s i) 0 (A.ldlD s i), Legal.sum ?_, ?_⟩
  · intro i hi
    have hne : A.ldlRow s i ≠ 0 := by
      intro e
      simpa [e] using A.ldlRow_self s i
    refine legal_wall' (hr.ldlRow s i) hne (HMat.cols_ldlRow hn hs hi) _
      (HMat.ldlD_nonneg hn s i) ?_
    obtain ⟨q, hq⟩ := mem_qRat.mp (hr.ldlD s i)
    exact ⟨q, by simpa using congrArg (·.re) hq⟩
  · simp only [map_sum, wt_wall']
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, HMat.sum_ldl hn hs]

/-- Every nonnegative pair of rational matrix and arbitrary scalar is a weight. -/
lemma exists_wt {B : HMat ℕ × ℝ} (hG : ∃ p, G p)
    (hn : 0 ≤ B) (hs : B.1.On s) (hr : B.1.EntriesIn qRat) :
    ∃ x : TI, Legal G s x ∧ wt x = B := by
  obtain ⟨p, hp⟩ := hG
  obtain ⟨x, hx, hx'⟩ := exists_wt_zero (G := G) hn.1 hs hr
  refine ⟨x + digit p B.2, hx.add (legal_digit hp hn.2), ?_⟩
  rw [map_add, hx', wt_digit]
  simp

end TI

variable {s : Finset ℕ} {G : Nat.Primes → Prop}

lemma IndexLegal.wt_pos {x : WI} (h : WI.Legal s x) (hne : x ≠ 0) : 0 < WI.wt x := by
  rw [WI.wt_eq]
  refine Finset.sum_pos ?_ (Finsupp.support_nonempty_iff.mpr hne)
  intro l hl
  have hxl := Finsupp.mem_support_iff.mp hl
  have hsq : l.1.sq ≠ 0 := mt (QMat.sq_eq_zero _).mp (h.valid hxl).1.ne
  exact lt_of_le_of_ne (smul_nonneg (h.nonneg l) (QMat.sq_nonneg _))
    (smul_ne_zero hxl hsq).symm

namespace TI

lemma Legal.wt_pos {x : TI} (h : Legal G s x) (hne : x ≠ 0) : 0 < wt x := by
  have hle := wt_nonneg h.nonneg
  rw [Prod.lt_iff]
  by_cases hz : x.1 = 0
  · have hne' : x.2 ≠ 0 := fun e => hne (Prod.ext hz e)
    have hpos := DI.wt_strictMono (lt_of_le_of_ne h.nonneg.2 hne'.symm : 0 < x.2)
    rw [map_zero] at hpos
    exact .inr ⟨hle.1, hpos⟩
  · exact .inl ⟨h.wi.wt_pos hz, hle.2⟩

lemma Legal.wt_lt {x y : TI} (hx : Legal G s x) (hy : Legal G s y)
    (hlt : x < y) : wt x < wt y := by
  rw [← sub_pos, ← map_sub]
  exact (hy.sub hx hlt.le).wt_pos (sub_ne_zero.mpr hlt.ne')

end TI
end OAI.NumberTheory.BSD.RADCOM.C04
