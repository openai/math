module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

/-!
# Integral bases for coordinate decompositions

If a matrix-split epimorphism is compatible with coordinate
decompositions, an integral basis descends under an integral
projection hypothesis on coordinates. We use columns sending a source vector exactly
to its projected column. The splitting need not respect coordinates.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
open CategoryTheory Module

variable {K R V W ι κ : Type*} [Field K]
    [Ring R] [Algebra K R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

variable {S X Y : Raw R}

structure IntegralAt (c : Columns K V S X) (s : Subring R) (b : Basis ι K V) : Prop where
  col i : (c.col (b i)).over s
  row i : (c.row (b.coord i)).over s

namespace IntegralAt

variable {s : Subring R}

private lemma overSum {f : ι → (X ⟶ Y)} (h : ∀ i, (f i).over s) (a : Finset ι) :
    (∑ i ∈ a, f i).over s := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ _ => s.zero_mem
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi]
    exact fun _ _ => s.add_mem (h i _ _) (ih _ _)

private lemma overSmul {k : K} (hk : algebraMap K R k ∈ s)
    {f : X ⟶ Y} (hf : f.over s) :
    (k • f).over s := by
  intro i j
  rw [Proj.Hom.matrix_smul, Matrix.smul_apply, Algebra.smul_def]
  exact s.mul_mem hk (hf i j)

variable [Fintype ι]
    {c : Columns K V S X} {b : Basis ι K V}
    (h : c.IntegralAt s b)
include h

lemma col_of_repr {v : V} (hv : ∀ i, algebraMap K R (b.repr v i) ∈ s) :
    (c.col v).over s := by
  rw [← c.sum_col b v]
  exact overSum (fun i => overSmul (hv i) (h.col i)) _

lemma row_of_eval {u : Dual K V} (hu : ∀ i, algebraMap K R (u (b i)) ∈ s) :
    (c.row u).over s := by
  rw [← c.sum_row b u]
  exact overSum (fun i => overSmul (hu i) (h.row i)) _

lemma quotient
    (f : V →ₗ[K] W) (d : Columns K W S Y) (b' : Basis κ K W)
    (hv : ∀ j, ∃ i, f (b i) = b' j)
    (hu : ∀ j i, algebraMap K R (b'.coord j (f (b i))) ∈ s)
    {p : X ⟶ Y} {r : Y ⟶ X}
    (hrp : r ≫ p = 𝟙 _) (hp : p.over s) (hr : r.over s)
    (hc : ∀ v, c.col v ≫ p = d.col (f v)) :
    d.IntegralAt s b' where
  col j := by
    obtain ⟨i,e⟩ := hv j
    rw [← e, ← hc]
    exact (h.col i).comp hp
  row j := by
    have e : p ≫ d.row (b'.coord j) = c.row ((b'.coord j).comp f) := by
      apply c.col_ext
      intro v
      rw [← Category.assoc,hc,d.col_row,c.col_row]; rfl
    rw [← Category.id_comp (d.row _), ← hrp, Category.assoc, e]
    exact hr.comp (h.row_of_eval (hu j))

end IntegralAt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
