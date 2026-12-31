module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Pocket
public import OAI.NumberTheory.Langlands.BlochKato.S7.Wage
import OAI.NumberTheory.Langlands.LovaszConcave
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Repack finite raw tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {p : L → Prop} {d : L → ℝ} {X Y : Score2 L}

variable (h : GoodRaw p d)
include h

omit [CutOK L] in
private theorem close_pocket (A : Pocket p) :
    ∃ D : Degree L, (∀ x ∈ A.bag, D x = ↑(d x)) ∧ ∀ x, D x ≠ ⊥ → x ∈ A.bag := by
  classical
  let := Ranked.metricSpace L
  let f x : EReal := if x ∈ A.bag then ↑(d x) else ⊥
  refine ⟨⟨f,by simp [f,A.bot,h.zero], by simp [f,A.top], ?_, ?_, ?_⟩,
    fun _ hx => ite_eq_left hx, fun _ h => by_contra fun hx => h (ite_eq_right hx)⟩
  · obtain ⟨c,hc⟩ := h.bounded
    exact ⟨c, fun x => by
      unfold f
      split
      · exact EReal.coe_le_coe_iff.mpr (hc x (A.sub ‹_›))
      · exact bot_le⟩
  · intro x y
    by_cases hx : x ∈ A.bag
    · by_cases hy : y ∈ A.bag
      · simpa [f,hx,hy,A.sup hx hy,A.inf hx hy, ← EReal.coe_add] using
          h.supermod (A.sub hx) (A.sub hy)
      · simp [f,hy]
    · simp [f,hx]
  · apply upperSemicontinuous_iff_isClosed_preimage.mpr
    intro c
    by_cases hc : c = ⊥
    · simp [hc]
    · exact (A.fin.subset (fun x hx => by
        by_contra hx'
        change c ≤ f x at hx
        exact hc (bot_unique (hx.trans (ite_eq_right hx').le)))).isClosed

theorem add_tests (hx : Test p X) (hy : Test p Y) :
    Test p (X+Y) ∧ wage d X + wage d Y ≤ wage d (X+Y) := by
  obtain ⟨A,hx',hy'⟩ := Pocket.exists_holds h hx hy
  have hz' := A.holds_add hx' hy'
  refine ⟨A.test hz', ?_⟩
  obtain ⟨D,hD,_⟩ := close_pocket h A
  have eq (Z : Score2 L) (hz : A.Holds Z) : D.lovasz Z = ↑(wage d Z) :=
    Test.lovasz ⟨(A.test hz).step,hz⟩ D hD
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_add, ← eq _ hx', ← eq _ hy', ← eq _ hz']
  exact D.lovasz_superadd hx.step.bounded hy.step.bounded

omit h in
def Retains (d : L → ℝ) (X : Score2 L) (x : L) : Prop :=
  ∀ t, d x - t * rk x ≤ d (X.ge t) - t * rk (X.ge t)

private theorem crown (A : Pocket p) :
    ∃ X : Score2 L, Test p X ∧ ∀ x ∈ A.bag, Retains d X x := by
  obtain ⟨D,hD,db⟩ := close_pocket h A
  have dom t := db _ (D.hn_ge_ne_bot t)
  have step : D.hn.FiniteStep := A.fin.subset (range_subset_iff.mpr dom)
  refine ⟨⟨D.hn,step.bounded.l2⟩, A.test dom, fun x hx t => ?_⟩
  apply EReal.coe_le_coe_iff.mp
  change (↑(_ - _ : ℝ) : EReal) ≤ ↑(d (D.hn.ge t) - _ : ℝ)
  rw [EReal.coe_sub,EReal.coe_sub, ← hD _ hx, ← hD _ (dom t)]
  exact (D.net_le_profit t x).trans_eq (D.net_hn_ge t).symm

theorem test_ind {x} (hx : p x) : Test p (.ind x) where
  step := Score.finiteStep_ind x
  cuts t := by
    rw [Score2.toScore_ind, Score.ge_ind]
    split
    · exact h.top
    · split
      · exact hx
      · exact h.bot

theorem repack (hx : Test p X) {y} (hy : p y) :
    ∃ Z : Score2 L, Test p Z ∧
      Retains d Z ⊥ ∧ Retains d Z ⊤ ∧ Retains d Z y ∧
      ∀ t, Retains d Z (X.ge t) := by
  obtain ⟨A,hx',hy'⟩ := Pocket.exists_holds h hx (test_ind h hy)
  have hyr : y ∈ A.bag := by simpa [Score.ge_ind, not_le.mpr (zero_lt_one' ℝ)] using hy' 1
  obtain ⟨Z,hz,r⟩ := crown h A
  exact ⟨Z,hz,r _ A.bot,r _ A.top,r _ hyr,fun t => r _ (hx' t)⟩

end OAI.NumberTheory.Langlands.BlochKato.S7
