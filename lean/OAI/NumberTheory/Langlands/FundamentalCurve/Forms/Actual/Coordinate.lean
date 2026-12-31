module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
public import OAI.NumberTheory.Langlands.AG.QC.Generated
public import OAI.NumberTheory.Langlands.AG.SpaceBase
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Line coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open CategoryTheory AG Space

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}
  {X : Space k} {L : QC.Line X} {x : X R}

variable {ι : Type*}

/-- Coordinates from a system of sections in a given frame. -/
def vec (e : L.Frame x) (s : ι → L.sheaf.Sec) : ι → R :=
  fun i => e.coeff ((s i).eval x)

lemma span_vec (e : L.Frame x) {s : ι → L.sheaf.Sec} (hs : QC.Generates s) :
    Ideal.span (Set.range (vec e s)) = ⊤ := by
  change Submodule.span R (Set.range (e.coeffL.toLinearMap ∘ fun i => (s i).eval x)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, hs x]
  refine top_unique fun y _ => ?_
  obtain ⟨z, rfl⟩ := e.coeffL.surjective y
  exact ⟨z, trivial, rfl⟩

lemma vec_map (e : L.Frame x) (s : ι → L.sheaf.Sec) (f : R ⟶ S)
    {y : X S} (h : X.map f x = y) :
    vec (e.map f h) s = fun i => f (vec e s i) := by
  ext i
  dsimp [vec]
  rw [← (s i).naturality f h, e.coeff_map]

section Basis

variable [Finite ι]

lemma generates_basis {M : QC X} (b : Module.Basis ι k M.Sec)
    (hg : M.Generated) : QC.Generates b := by
  cases nonempty_fintype ι
  intro R x
  rw [eq_top_iff, ← hg.generates x, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  change t.eval x ∈ Submodule.span R _
  rw [← b.sum_repr t, QC.Sec.eval_sum]
  apply Submodule.sum_mem
  intro i _
  rw [QC.Sec.eval_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- Rebase via any spanning system of the same length. -/
lemma exists_rebasis (b : Module.Basis ι k V) (v : ι → V)
    (hv : ∀ i, b i ∈ Submodule.span k (Set.range v)) :
    ∃ c : Module.Basis ι k V, ⇑c = v := by
  cases nonempty_fintype ι
  have h : ⊤ ≤ Submodule.span k (Set.range v) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact hv i
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v h (Module.finrank_eq_card_basis b).symm,
    coe_basisOfTopLeSpanOfCardEqFinrank ..⟩

lemma exists_basis_eval_one (b : Module.Basis ι k V) (f : V →ₗ[k] k)
    (j : ι) (hj : f (b j) ≠ 0) :
    ∃ c : Module.Basis ι k V, ∀ i, f (c i) = 1 := by
  let v (i) := b i + ((1 - f (b i)) / f (b j)) • b j
  have he : f (b j) • v j = b j := by
    dsimp only [v]
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hj, ← add_smul]
    simp
  have hv (i) : v i ∈ Submodule.span k (Set.range v) := Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := exists_rebasis b v (fun i => by
    have hm := hv i
    unfold v at hm
    refine (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ ?_)).mp hm
    exact he ▸ Submodule.smul_mem _ _ (hv j))
  refine ⟨c, fun i => ?_⟩
  rw [hc]
  dsimp only [v]
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hj]
  simp

lemma basis_vec_one {x : X (baseAlg k)} (b : Module.Basis ι k L.sheaf.Sec)
    (hg : L.sheaf.Generated) (e : L.Frame x) :
    ∃ c : Module.Basis ι k L.sheaf.Sec, vec e c = fun _ => 1 := by
  have : ∃ j, vec e b j ≠ 0 := by
    by_contra! h
    have hbot : (⊤ : Ideal (baseAlg k)) ≤ ⊥ := by
      rw [← span_vec e (generates_basis b hg), Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    exact (show (1 : k) ≠ 0 from one_ne_zero)
      (hbot (show (1 : baseAlg k) ∈ (⊤ : Ideal _) from trivial))
  obtain ⟨j, hj⟩ := this
  let f : L.sheaf.Sec →ₗ[k] k := {
    toFun s := e.coeff (s.eval x)
    map_add' _ _ := e.coeff_add ..
    map_smul' c s := e.coeff_smul (s.eval x) (algebraMap k (baseAlg k) c)
  }
  obtain ⟨c, hc⟩ := exists_basis_eval_one b f j hj
  exact ⟨c, funext hc⟩

end Basis

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
