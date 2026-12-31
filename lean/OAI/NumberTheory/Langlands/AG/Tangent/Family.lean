module

public import OAI.NumberTheory.Langlands.AG.Tangent.Block

/-!
# Families of blocks, including the neutral rank-one block
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

variable {M : Span G}

namespace Test

lemma base_id (G : GD X) : RealCoeff.map (EPic.pull (GD.refl G)) = LinearMap.id :=
  RealCoeff.ext (by simp)

def identity (M : Span G) : Test M M where
  f := 𝟙 _
  g := GD.refl _
  mem x h := by rw [base_id]; exact h

@[simp] lemma lin_identity (x : M) : (identity M).lin x = x :=
  Subtype.ext (DFunLike.congr_fun (base_id _) x.1)

@[simp] lemma pull_identity (x : Chars M) : (identity M).pull x = x := by
  suffices (identity M).pull = AlgHom.id _ _ from DFunLike.congr_fun this x
  ext; simp

end Test

lemma CoordinateRule.prod (rule : CoordinateRule k)
    {ι : Type} (s : Finset ι) (r : ι → ℕ) (x y : ι → M) (E : ι → EQC G)
    (m : ι → ℕ) (L : ι → ELine G)
    (c : ∀ j, EQC.word E (List.replicate (m j) j) ⟶ (L j).sheaf)
    (h : ∀ j ∈ s, Block (r j) (x j) (E j))
    (hm : ∀ j ∈ s, 0 < m j)
    (hl : ∀ j ∈ s, wt (L j) = m j • (y j).val)
    (hc : ∀ j ∈ s, FiberPure (c j))
    {z : Chars M}
    (hz : ∀ {Y : Space k} {H : GD Y} {N : Span H}
      (i : Test M N), (∀ j ∈ s, ((EQC.pull i.g).map (c j)).hom = 0) →
      Dzero N (i.pull z)) :
    Dzero M ((∏ j ∈ s, poly (r j) (SymmetricAlgebra.ι ℝ M (x j))
      (SymmetricAlgebra.ι ℝ M (y j))) * z) := by
  classical
  induction s using Finset.induction_on generalizing X G M z with
  | empty =>
    simp only [Finset.prod_empty, one_mul]
    simpa using hz (Test.identity M) (by simp)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_assoc]
    have ma : a ∈ insert a s := Finset.mem_insert_self ..
    apply rule (h a ma) (hm a ma) _ (hl a ma) (c a) (hc a ma)
    intro Y H N i _ he
    simp only [map_mul, map_prod, map_poly, Test.pull_ι]
    have sub : ∀ j ∈ s, j ∈ insert a s := fun _ => Finset.mem_insert_of_mem
    apply ih _ _ (fun j => (EQC.pull i.g).obj (E j)) (fun j => (L j).pull i.g)
      (fun j => (EQC.pull i.g).map (c j)) (fun j hj => (h j (sub j hj)).pull i)
      (fun j hj => hm j (sub j hj)) _ (fun j hj => FiberPure.pull (hc j (sub j hj)) i.g)
    · intro Z I O k h'
      rw [← Test.pull_comp]
      apply hz
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact (congrArg (QC.pull k.f).map he).trans (Functor.map_zero (QC.pull k.f) _ _)
      · exact h' j h
    · intro j hj
      have : RealCoeff.map (EPic.pull i.g) (wt (L j)) = wt ((L j).pull i.g) :=
        RealCoeff.map_of _ _
      rw [← this,hl j (sub j hj),map_nsmul]
      rfl

lemma poly_one_zero {R : Type*} [CommSemiring R] (y : R) : poly 1 0 y = y := by
  simp [poly, Finset.sum_range_succ]

lemma Block.unit (M : Span G) : Block 1 (0 : M) (EQC.unit G) where
  rank := QC.unit_isLine _
  pow := by rw [map_zero, zero_pow (by decide)]; exact .zero
  quot {Y H N} i L hl q hq := by
    change (ELine.one H).sheaf ⟶ _ at q
    have : IsIso q.hom :=
      (QC.isIso_iff_surjective_rank q.hom (QC.unit_isLine _).isBundle L.isLine.isBundle).mpr
        ⟨hq,fun _ => ((QC.unit_isLine _).fiberRank _).trans (L.isLine.fiberRank _).symm⟩
    have e : (ELine.one H).cls = L.cls := ELine.cls_eq (EQC.mkIso (asIso q.hom) q.app_act)
    have z : (⟨wt L,hl⟩ : N) = 0 := Subtype.ext (by change wt L = 0; simp [wt, ← e])
    rw [map_zero, map_zero, poly_one_zero, charLine, z, map_zero]
    exact .zero

end OAI.NumberTheory.Langlands.AG.Tangent
