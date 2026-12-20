module

public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

variable {ι G : Type*} [Fintype ι]

/-- Nonnegative depth tuple below the hyperplane. -/
structure StairIdx (ι : Type*) [Fintype ι] (v : ℝ) where
  d : ι → ℝ
  hd : ∀ i, 0 ≤ d i
  bound : ∑ i, d i ≤ v

section

variable {L : Type*} [CompleteLattice L]

/-- Lower staircase in one grid, by total depth. -/
def stairCut (pkt : ι → G → ℝ → L) (g : ι → G) (v : ℝ) : L :=
  ⨆ j : StairIdx ι v, ⨅ i, pkt i (g i) (j.d i)

variable {pkt : ι → G → ℝ → L} {g : ι → G} {v w : ℝ}

theorem stairCut_le {x : L}
    (h : ∀ j : StairIdx ι v, (⨅ i, pkt i (g i) (j.d i)) ≤ x) :
    stairCut pkt g v ≤ x :=
  iSup_le h

theorem le_stairCut {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i ≤ v) :
    (⨅ i, pkt i (g i) (d i)) ≤ stairCut pkt g v :=
  le_iSup_of_le ⟨d, hd, hs⟩ le_rfl

theorem stairCut_mono (h : v ≤ w) :
    stairCut pkt g v ≤ stairCut pkt g w :=
  stairCut_le fun j => le_stairCut j.hd (j.bound.trans h)

theorem stairCut_congr {pkt' : ι → G → ℝ → L} {g' : ι → G}
    (h : ∀ i, pkt i (g i) = pkt' i (g' i)) :
    stairCut pkt g v = stairCut pkt' g' v := by
  simp [stairCut, h]

theorem stairCut_of_neg (h : v < 0) :
    stairCut pkt g v = ⊥ :=
  le_bot_iff.mp (stairCut_le fun j =>
    (h.not_ge ((Finset.sum_nonneg fun i _ => j.hd i).trans j.bound)).elim)

theorem stairCut_le_packet (i : ι) (h : Monotone (pkt i (g i))) :
    stairCut pkt g v ≤ pkt i (g i) v :=
  stairCut_le fun j => iInf_le_of_le i <|
    h ((Finset.single_le_sum (fun i _ => j.hd i) (Finset.mem_univ i)).trans j.bound)

theorem stairCut_unique [Subsingleton ι] (i : ι)
    (h : Monotone (pkt i (g i))) (hv : 0 ≤ v) :
    stairCut pkt g v = pkt i (g i) v := by
  refine (stairCut_le_packet i h).antisymm <|
    le_trans (le_iInf ?_) (le_stairCut (d := fun _ => v) (fun _ => hv) ?_)
  · intro j
    rw [Subsingleton.elim j i]
  · rw [Fintype.sum_eq_single i]
    exact fun j h' => (h' (Subsingleton.elim _ _)).elim

end

open ShaFiniteness

variable {C : Stage} [C.Full] [C.Tensor] {B K : C.Obj} {τ : Type*}

/-- Join with tests. -/
def testedJoin (xs : τ → B.DCut) (k : τ → K.DCut) :
    (B ⊗ₒ K).DCut :=
  ⨆ j, xs j ⊗ᵈ k j

/-- Horizontal tester statistic $B(v)$. -/
def statistic (pkt : ι → G → ℝ → B.DCut) (tag : τ → ι → G) (k : τ → K.DCut) (v : ℝ) :
    (B ⊗ₒ K).DCut :=
  testedJoin (fun j => stairCut pkt (tag j) v) k

variable {xs : τ → B.DCut} {k : τ → K.DCut}

theorem testedJoin_le {y : (B ⊗ₒ K).DCut} (h : ∀ j, xs j ⊗ᵈ k j ≤ y) :
    testedJoin xs k ≤ y :=
  iSup_le h

theorem le_testedJoin (j : τ) : xs j ⊗ᵈ k j ≤ testedJoin xs k :=
  le_iSup (fun i => xs i ⊗ᵈ k i) j

variable {pkt : ι → G → ℝ → B.DCut} {tag : τ → ι → G} {v : ℝ}

theorem statistic_le {y : (B ⊗ₒ K).DCut} (h : ∀ j, stairCut pkt (tag j) v ⊗ᵈ k j ≤ y) :
    statistic pkt tag k v ≤ y :=
  testedJoin_le h

theorem le_statistic (j : τ) :
    stairCut pkt (tag j) v ⊗ᵈ k j ≤ statistic pkt tag k v :=
  le_testedJoin (xs := fun j => stairCut pkt (tag j) v) j

end OAI.NumberTheory.BSD.C07
