module

public import OAI.NumberTheory.Langlands.Bose.Columns.Book
import OAI.NumberTheory.Langlands.Bose.Columns.Book.Rows

/-!
# Adding the coordinate taps
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Columns.Book

open _root_.MeasureTheory Tensor

variable {E K I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field K] [Fintype I] [DecidableEq I] [Fintype J] (B : Book E K I J)

open Classical

private abbrev Slot := J ⊕ {p : J × I // B.L p.1 p.2 ≠ 0}
private def col : B.Slot → I → K :=
  Sum.elim B.L (fun p => coord p.val.2)
private def down : (I ⊕ B.Slot) → I ⊕ J :=
  Sum.elim Sum.inl (Sum.elim Sum.inr (fun p => Sum.inl p.val.2))

private def full : Book E K I B.Slot where
  σ := B.σ
  R := B.R
  a := Sum.elim B.a (fun p => B.a p.val.1)
  L := B.col
  euc := B.euc
  cut := B.cut
  gap := by
    rintro hq (j|p) i h
    · exact B.gap hq j i h
    · obtain rfl : i = p.val.2 := by simpa [col, coord] using h
      exact B.gap hq _ _ p.property
  units := by
    intro D h
    have e : matrix B.col D = matrix B.L (B.down ∘ D) := by
      ext k i
      simp only [matrix, Matrix.of_apply, Function.comp_apply]
      rcases D i with _|(_|_) <;> rfl
    rw [mem_bases, e, ← mem_bases] at h
    rw [e]
    exact B.units _ h

private theorem complete (j i) (h : B.full.L j i ≠ 0) :
    ∃ k, B.full.a k = B.full.a j ∧ B.full.L k = coord i := by
  rcases j with j|p
  · exact ⟨.inr ⟨(j,i), h⟩, rfl, rfl⟩
  · obtain rfl : i = p.val.2 := by simpa [full, col, coord] using h
    exact ⟨.inr p, rfl, rfl⟩

private def up : I ⊕ J → I ⊕ B.Slot :=
  Sum.elim Sum.inl (fun j => Sum.inr (.inl j))

private def middle : Finset B.Slot := Finset.univ.map .inl

private theorem mid :
    B.full.potential B.middle = integrand B.R.o B.a B.L := by
  ext z
  let w (D : I → I ⊕ J) := ∑ i, aff (B.pt (D i)) z
  have lift (D) :
      (B.up ∘ D ∈ B.full.lists B.middle ↔ D ∈ bases B.L) ∧
      B.full.weight (B.up ∘ D) z = w D - ∑ i, aff (B.R.o i) z := by
    have e : matrix B.full.L (B.up ∘ D) = matrix B.L D := by
      ext k i
      simp only [matrix, Matrix.of_apply, Function.comp_apply]
      cases D i <;> rfl
    have en (c) : enabled B.middle (B.up c) := by
      cases c
      · trivial
      · exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
    rw [lists_iff, e, mem_bases]
    refine ⟨and_iff_left (fun i => en (D i)), congrArg (· - ∑ i, aff (B.R.o i) z)
      (Finset.sum_congr rfl fun i _ => ?_)⟩
    rw [Function.comp_apply]; cases D i <;> rfl
  unfold integrand
  apply le_antisymm
  · obtain ⟨d,hd,e⟩ := B.full.best B.middle z
    have pre (c) (h : enabled B.middle c) : ∃ c', B.up c' = c := by
      rcases c with i|s
      · exact ⟨.inl i, rfl⟩
      · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
        exact ⟨.inr j, rfl⟩
    choose D hD using fun i => pre _ ((B.full.lists_iff.mp hd).2 i)
    obtain rfl : d = B.up ∘ D := (funext hD).symm
    rw [e, (lift D).2]
    exact sub_le_sub (Finset.le_sup' w ((lift D).1.mp hd)) le_rfl
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun D h => sub_le_iff_le_add.mp ?_
    exact ((lift D).2.ge.trans (B.full.upper ((lift D).1.mpr h) z))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

public theorem result :
    Integrable (integrand B.R.o B.a B.L) B.μ ∧
    B.cost Finset.univ = ↑(∫ z, integrand B.R.o B.a B.L z ∂B.μ) := by
  rw [← B.mid]
  refine ⟨B.full.integrable _, Eq.trans ?_ (B.full.tight B.complete B.middle)⟩
  symm
  rw [cost, probe, middle, Finset.prod_map]
  rfl

end OAI.NumberTheory.Langlands.Bose.Columns.Book
