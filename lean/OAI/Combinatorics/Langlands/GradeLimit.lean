module

public import OAI.NumberTheory.Langlands.RankStair
public import OAI.NumberTheory.Langlands.RankLimit

/-!
# Grade, then take a limit

A structure combining grading in each ranked lattice of a family with rank
ultralimit of their products of graded pieces. E.g. realizing velocity flags in
P8 chamber L7 by layer presentations.
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

/-- A ranked limit of the graded pieces of varying staircases. -/
structure GradeLimit {I : Type*} (U : UFrame I) (n : I → ℕ)
    (L : I → Type*) (c : I → ℝ) (M : Type*)
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    [CompleteLattice M] [Ranked M] where
  stair (i : I) : RankStair (n i) (L i)
  lim : RankLimit U (fun i => (stair i).Gr) c M

namespace GradeLimit

open Filter

variable {I : Type*} {U : UFrame I} {n : I → ℕ}
  {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [CompleteLattice M] [Ranked M]
  (G : GradeLimit U n L c M)

/-- Grade then limit. -/
def cut (x : ∀ i, L i) : M := G.lim (fun i => (G.stair i).grade (x i))

@[simp] theorem cut_top : G.cut ⊤ = ⊤ := by
  simp [cut]
  exact G.lim.map_top'

@[simp] theorem cut_bot : G.cut ⊥ = ⊥ := by
  simp [cut]
  exact G.lim.map_bot'

theorem tendsto_rk (x : ∀ i, L i) :
    Tendsto (fun i => c i * rk (x i)) U.f (nhds (rk (G.cut x))) := by
  simpa [cut] using G.lim.tendsto_rk (fun i => (G.stair i).grade (x i))

variable {x y : ∀ i, L i}

theorem mono (h : ∀ᶠ i in U.f, x i ≤ y i) : G.cut x ≤ G.cut y :=
  G.lim.mono (h.mono fun i hi => (G.stair i).grade.monotone hi)

theorem congr (h : ∀ᶠ i in U.f, x i = y i) : G.cut x = G.cut y :=
  G.lim.congr (h.mono fun i => congrArg (G.stair i).grade)

theorem gap_le {b : ℝ} (h : Tendsto (fun i => c i * gap (x i) (y i)) U.f (nhds b)) :
    gap (G.cut x) (G.cut y) ≤ b := by
  unfold cut
  apply le_of_tendsto_of_tendsto (G.lim.tendsto_gap _ _) h
  filter_upwards [G.lim.nonneg] with i hi
  apply mul_le_mul_of_nonneg_left _ hi
  simpa using (G.stair i).grade.gap_le (x i) (y i)

theorem rdist_le {b : ℝ} (h : Tendsto (fun i => c i * rdist (x i) (y i)) U.f (nhds b)) :
    rdist (G.cut x) (G.cut y) ≤ b := by
  unfold cut
  apply le_of_tendsto_of_tendsto (G.lim.tendsto_rdist _ _) h
  filter_upwards [G.lim.nonneg] with i hi
  apply mul_le_mul_of_nonneg_left _ hi
  simpa using (G.stair i).grade.rdist_le (x i) (y i)

end GradeLimit

end OAI.Combinatorics.Langlands
