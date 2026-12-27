module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rename

/-!
# Fork inequalities

Suppose A restricts to B and is not changing the physical pole or
the wire base twist here. Source spoke i runs to A.root; the target
has spokes i and A.root running to B.root. This file gives the exact
triangular inequality on each seam window and detects empty stars.
-/
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aster

variable {ι G : Type} [Group G]
variable (B : Aster ι G)

/-- Positivity with arbitrary assignment of admissible labels and offsets. -/
lemma positive_extend (ne : B.mask.Nonempty) (s : Set ι) (t : ι → ℝ) (g : ι → G)
    (ok : ∀ i ∈ s, 0 < B.wind i (g i) (t i)) :
    ∃ u k, B.Positive u k ∧ u B.root = 0 ∧ k B.root = 1 ∧
      ∀ i ∈ s, i ≠ B.root → u i = t i ∧ k i = g i := by
  classical
  obtain ⟨x,hx⟩ := ne
  refine ⟨fun i => if i = B.root then 0 else if i ∈ s then t i else x.t i - x.t B.root,
    fun i => if i = B.root then 1 else if i ∈ s then g i else x.g i * (x.g B.root)⁻¹,
    ?_, by simp, by simp, fun _ hi n => by simp [hi,n]⟩
  intro i hi
  by_cases h : i ∈ s
  · simpa [hi.2,h] using ok i h
  · simpa [hi.2,h] using B.positive hx i hi

lemma exists_zero_wind (h : ¬ B.mask.Nonempty) :
    ∃ i, B.Leaf i ∧ B.wind i = 0 := by
  classical
  by_contra! n
  have pos (i) (hi : B.Leaf i) : ∃ t g, 0 < B.wind i g t := by
    by_contra! z
    apply n i hi
    funext g; ext t
    exact le_antisymm (z t g) ((B.wind i g).nonneg t)
  choose! t g ok using pos
  have p : B.Positive
      (fun i => if i = B.root then 0 else t i)
      (fun i => if i = B.root then 1 else g i) := by
    intro i hi
    simpa [hi.2] using ok i hi
  obtain ⟨x,hx,_⟩ := B.positive_iff.mp p
  exact h ⟨x,hx⟩

lemma mask_iff_alive :
    B.mask.Nonempty ↔ ∀ i, B.Leaf i → B.wind i ≠ 0 := by
  constructor
  · rintro ⟨x,hx⟩ i hi e
    have p := B.positive hx i hi
    rw [e] at p
    exact (lt_irrefl 0) p
  · intro n
    by_contra h
    obtain ⟨i,hi,e⟩ := B.exists_zero_wind h
    exact n i hi e

variable {A B : Aster ι G}
variable (ne : B.mask.Nonempty) (le : A ≤ B) (r : A.root ≠ B.root)
include ne le

lemma reverse_le (hi : A.Leaf B.root) (y : ℝ) (h : G) :
    Real.exp y * B.wind A.root h y ≤ A.wind B.root h⁻¹ (-y) := by
  by_cases p : 0 < B.wind A.root h y
  swap
  · exact le_trans
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.mp p))
      ((A.wind _ _).nonneg _)
  obtain ⟨u,k,P,u₀,k₀,H⟩ :=
    B.positive_extend ne {A.root} (fun _ => y) (fun _ => h) (by simpa)
  obtain ⟨uy,kh⟩ := H A.root rfl hi.2.symm
  have hj : B.Leaf A.root := ⟨le.1 A.root_mem,hi.2.symm⟩
  simpa [edge_leaf _ _ _ hi,edge_leaf _ _ _ hj,u₀,k₀,uy,kh] using
    ((A.le_iff_edge B).mp le).2 u k P B.root hi

include r in
lemma fork_le {i} (hi : A.Leaf i) (bi : i ≠ B.root)
    {x y : ℝ} {g h : G}
    (p : 0 < B.wind i g x) (q : 0 < B.wind A.root h y) :
    B.wind i g x + Real.exp (y - x) * B.wind A.root h y ≤
    A.wind i (g * h⁻¹) (x - y) := by
  classical
  obtain ⟨u,k,P,u₀,k₀,H⟩ :=
    B.positive_extend ne {i,A.root}
      (fun j => if j = A.root then y else x)
      (fun j => if j = A.root then h else g)
      (by simp [hi.2,p,q])
  obtain ⟨ux,kg⟩ := H i (by simp) bi
  obtain ⟨uy,kh⟩ := H A.root (by simp) r
  have i' : B.Leaf i := ⟨le.1 hi.1,bi⟩
  have j' : B.Leaf A.root := ⟨le.1 A.root_mem,r⟩
  simpa [edge_leaf _ _ _ hi,edge_leaf _ _ _ i',edge_leaf _ _ _ j',
    u₀,k₀,ux,kg,uy,kh,hi.2] using ((A.le_iff_edge B).mp le).2 u k P i hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aster
