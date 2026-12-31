module

public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.AG.AbsBox
public import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! Scalar orientations and deformation of local degree. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [Good (Space.pt k)] {X Y : Space k} {f : Y ⟶ X}

variable (k) in
class OpenSurjAPI : Prop where
  point (x : CH (Space.pt k)) : ∃ c : ℚ, x = c • ptClass k
  res {X Y : Space k} [Good X] [Good Y] {f : Y ⟶ X} :
    OpenImm f → Function.Surjective (flatOp f).eval

/-- Oriented absolute space with scalar Chow groups. -/
structure Op.Cyclic (α : AbsOp X) : Prop where
  strong : ∃ d, α.Strong d
  gen (x : CH X) : ∃ c : ℚ, x = c • α.eval (ptClass k)

variable [Good X] [Good Y]
variable {α : AbsOp X} {d : ℤ}

omit [Good X] in
lemma Op.Homotopy.cyclic [OpenSurjAPI k] (ha : α.Homotopy d) :
    α.Cyclic := by
  refine ⟨⟨_,ha.toStrong⟩,fun x => ?_⟩
  obtain ⟨c,rfl⟩ := ha.bijective.eval.2 x
  obtain ⟨c,rfl⟩ := OpenSurjAPI.point c
  exact ⟨_, map_smul _ _ _⟩

lemma Op.Cyclic.restrict [FlatAPI k] [OpenSurjAPI k] (ha : α.Cyclic) (hf : OpenImm f) :
    (α.chain (flatOp f)).Cyclic := by
  obtain ⟨d,h⟩ := ha.strong
  refine ⟨⟨_, h.thenAs hf.bsmooth.strong _⟩,fun x => ?_⟩
  obtain ⟨x,rfl⟩ := OpenSurjAPI.res hf x
  obtain ⟨c,rfl⟩ := ha.gen x
  refine ⟨c,?_⟩
  rw [chain,thenAs_eval _ _ _ (.of_good _),map_smul]

lemma Op.Cyclic.scalar [ChowPointAPI k] [FlatAPI k] [OpenSurjAPI k]
    (ha : α.Cyclic) (hf : OpenImm f) (β : Op f) :
    ∃ c : ℚ, β = c • flatOp f := by
  obtain ⟨d,h⟩ := ha.strong
  obtain ⟨c,hc⟩ := (ha.restrict hf).gen (β.eval (α.eval (ptClass k)))
  refine ⟨c, ((pt_duality k).strong h).ext ?_⟩
  rw [hc,chain,thenAs_eval _ _ _ (.of_good _)]
  simp [eval]

omit [Good X] [Good Y] in
lemma Op.localDegree_scalar (c : ℚ) (β : Op f) (y : Space.pt k ⟶ Y) :
    (c • β).localDegree y = c * β.localDegree y := by
  unfold localDegree
  simp

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Good (Space.pt k)] [Good X] [Good Y] in
lemma OpenImm.isolatedAt (hf : OpenImm f) (y : Space.pt k ⟶ Y) :
    IsolatedAt f y :=
  ⟨_, isOpen_univ,trivial,fun _ _ e => hf.injective e⟩

variable [ChowPointAPI k] [FlatAPI k] [OpenSurjAPI k] [LocalDegreeAPI k]

/-- Along any patch open in both source and target, any relative
operation has constant local degree when the target is cyclic. -/
lemma Op.Cyclic.constant (ha : α.Cyclic) (β : Op f)
    {Z : Space k} [Good Z] (i : Z ⟶ Y) (hi : OpenImm i) (he : OpenImm (i ≫ f)) :
    ∃ c : ℚ, ∀ z : Space.pt k ⟶ Z, IsolatedAt f (z ≫ i) ∧ β.localDegree (z ≫ i) = c := by
  obtain ⟨c,hc⟩ := ha.scalar he (β.thenOp (flatOp i))
  refine ⟨c,fun z => ?_⟩
  have n := LocalDegreeAPI.degree_open hi z
  have hy := LocalDegreeAPI.isolated_descent (he.isolatedAt z) (n.symm ▸ one_ne_zero)
  refine ⟨hy,?_⟩
  have t := LocalDegreeAPI.degree_comp (flatOp i) β (hi.isolatedAt z) hy
  rwa [hc,localDegree_scalar, LocalDegreeAPI.degree_open he,mul_one,n,one_mul,eq_comm] at t

end OAI.NumberTheory.Langlands.AG
