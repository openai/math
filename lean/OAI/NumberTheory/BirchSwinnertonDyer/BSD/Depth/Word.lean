module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Itinerary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Runs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MatChain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Chain


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P4

universe w

variable {R : Type} [AddCommMonoid R] [SemilatticeSup R] [RunTag R]

lemma RunTag.sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (amt (∑ i ∈ s, a i) (∑ i ∈ s, b i) : R) = ∑ i ∈ s, amt (a i) (b i) := by
  classical
  induction s using Finset.induction_on <;> simp [*, RunTag.zero, RunTag.add]

variable {C : Type*} [Category* C] [Preadditive C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [IsTopCat C]
    {S : WSys.{w} C R} [S.Law]
    {O : Type*} {M : MatSystem C O} [M.Law]
    {I : Type w} {u v : I → ℝ}

section

variable {n : I → ℕ} {X : ∀ i, Fin (n i+1) → DSeq C}
    {F : ∀ i k, Mat (X i (src k)) (X i (tgt k))}
    {a b : ∀ i, Fin (n i) → ℝ}

/-- Budget-controlled version of the chain estimate. -/
lemma DRuns.chain
    (hn : Poly u (fun i => n i))
    (hX : Format u (fun i => (X i fstV).toShape))
    (hpref : ExpLin (fun p : Σ i, Fin (n i) => v p.1)
      (fun p => Real.exp (-(∑ j ∈ Finset.univ.filter (· < p.2), a p.1 j))))
    (h : DRuns S (fun p : Σ i, Fin (n i) => u p.1) (fun p => v p.1)
      (fun p => a p.1 p.2) (fun p => b p.1 p.2) (fun p => F p.1 p.2)) :
    DRuns S u v (fun i => ∑ k, a i k) (fun i => ∑ k, b i k)
      (fun i => Mat.chain (F i)) := by
  obtain ⟨l,hl,hF⟩ := h
  refine ⟨_,hl.chain (l := fun i k => l ⟨i,k⟩) hpref,?_⟩
  simpa only [RunTag.sum, Finset.sum_const_zero] using
    hF.chain (X := X) (F := F) (l := fun i k => l ⟨i,k⟩)
      (r := fun i k => RunTag.amt (a i k) (b i k)) (w := fun _ _ => 0) hn hX

lemma DRuns.chain_neg
    (hn : Poly u (fun i => n i))
    (hX : Format u (fun i => (X i fstV).toShape))
    {cost : I → ℝ} (hc : Lin v cost)
    (hneg : ∀ i, ∑ k, max (-a i k) 0 ≤ cost i)
    (h : DRuns S (fun p : Σ i, Fin (n i) => u p.1) (fun p => v p.1)
      (fun p => a p.1 p.2) (fun p => b p.1 p.2) (fun p => F p.1 p.2)) :
    DRuns S u v (fun i => ∑ k, a i k) (fun i => ∑ k, b i k)
      (fun i => Mat.chain (F i)) := by
  refine DRuns.chain hn hX ?_ h
  refine (hc.exp.comp Sigma.fst).of_le' fun p => ?_
  rw [Real.abs_exp, Real.exp_le_exp, ← Finset.sum_neg_distrib]
  exact (Finset.sum_le_sum (fun _ _ => le_max_left _ (0:ℝ))).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => le_max_right ..)).trans (hneg p.1))

end

variable {α : I → Type*} {E : ∀ i, α i → α i → Type*}
    {x y : ∀ i, α i}

/-- Word estimate in any valuation into a depth matrix category.
Typically valuation has identity units; then hunit via `DRuns.id`.

The edge estimates are required after arbitrary base change to a family of
occurring edges (family index universe w; usually 0). -/
lemma DRuns.word
    (F : ∀ i, Word.Val (E i) M.Cat)
    (low high : ∀ i {a b}, E i a b → ℝ)
    (p : ∀ i, Word (E i) (x i) (y i))
    (hl : Poly u fun i => (p i).length)
    {cost : I → ℝ} (hc : Lin v cost)
    (hneg : ∀ i, (p i).weight (fun e => max (-low i e) 0) ≤ cost i)
    (hunit : DRuns S u v (fun _ => 0) (fun _ => 0)
      (fun i => ((F i).unit (x i)).mat))
    (hs : ∀ {J : Type w} (t : J → I) {a b : ∀ j, α (t j)}
      (e : ∀ j, E (t j) (a j) (b j)), (∀ j, (p (t j)).Uses (e j)) →
      DRuns S (fun j => u (t j)) (fun j => v (t j))
        (fun j => low _ (e j)) (fun j => high _ (e j))
        (fun j => ((F _).step (e j)).mat)) :
    DRuns S u v (fun i => (p i).weight (low i)) (fun i => (p i).weight (high i))
      (fun i => ((p i).eval (F i)).mat) := by
  induction x,y,p using Word.family_chain with
  | chains n x f =>
    simp only [Word.length_ofChain,Word.weight_ofChain] at hl hneg
    simp only [Word.weight_ofChain, Word.eval_ofChain,
      MatSystem.mat_comp, MatSystem.mat_chain]
    apply hunit.pre
    exact DRuns.chain_neg
      (X := fun i j => ((F i).X (x i j)).seq)
      (F := fun i k => ((F i).step (f i k)).mat)
      (a := fun i k => low i (f i k))
      (b := fun i k => high i (f i k))
      hl hunit.source hc hneg
      (hs Sigma.fst (fun p : Σ i, Fin (n i) => f p.1 p.2) fun p => Word.ofChain_uses _ _)

variable {d D : I → ℝ}

omit [IsTopCat C] in
lemma DRuns.sign {X Y : I → M.Cat} {F : ∀ i, X i ⟶ Y i}
    (h : DRuns S u v d D (fun i => (F i).mat)) (s : I → Bool) :
    DRuns S u v d D (fun i => (Expr.sign (s i) (F i)).mat) := by
  apply DRuns.glue (fun i => s i)
  · exact (h.reindex Subtype.val).congr fun i => by rw [i.property]; rfl
  · exact (h.neg.reindex Subtype.val).congr fun i => by
      rw [Bool.eq_false_iff.mpr i.property]; rfl

lemma msum_fin {A B : Type*} [AddCommMonoid B] (s : Multiset A) (f : A → B) :
    (s.map f).sum = ∑ j, f (s.toList.get j) := by
  have : (List.ofFn s.toList.get : Multiset A) = s := by rw [List.ofFn_get, Multiset.coe_toList]
  conv_lhs => rw [← this]
  change ((List.ofFn _).map f).sum = _
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

omit [IsTopCat C] in
lemma DRuns.multiset_sum
    {A : I → Type*} (p : ∀ i, Multiset (A i)) {X Y : I → M.Cat}
    (F : ∀ i, A i → (X i ⟶ Y i))
    (hX : Format u (fun i => (X i).seq.toShape))
    (hY : Format u (fun i => (Y i).seq.toShape))
    (hd : Poly u d) (hD : Poly u D) (hdD : ∀ i, d i ≤ D i)
    (hc : Moderate u fun i => (p i).card)
    (h : ∀ {J : Type w} (t : J → I) (s : ∀ j, A (t j)),
      (∀ j, s j ∈ p (t j)) →
      DRuns S (fun j => u (t j)) (fun j => v (t j)) (fun j => d (t j)) (fun j => D (t j))
        (fun j => (F (t j) (s j)).mat)) :
    DRuns S u v d D (fun i => ((p i).map (F i)).sum.mat) := by
  simp only [msum_fin, MatSystem.mat_sum]
  refine DRuns.sum hX hY hd hD hdD ?_ ?_
  · simpa only [Nat.card_fin, Multiset.length_toList]
  · exact h Sigma.fst
      (fun j : Σ i, Fin (p i).toList.length => (p j.1).toList.get j.2)
      (fun _ => Multiset.mem_toList.mp (List.get_mem ..))

lemma count_moderate {l n : I → ℕ} (hl : Poly u fun i => l i)
    (hn : ∀ i, n i ≤ 2^l i) :
    Moderate u fun i => n i := by
  refine (hl.mul (.const _ (Real.log 2))).exp.of_le' fun i => ?_
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Nat.abs_cast]
  exact_mod_cast hn i

lemma DRuns.expr
    (F : ∀ i, Word.Val (E i) M.Cat)
    (low high : ∀ i {a b}, E i a b → ℝ)
    (p : ∀ i, Expr (E i) (x i) (y i))
    {l : I → ℕ} (hl : Poly u fun i => l i)
    {cost : I → ℝ} (hc : Lin v cost)
    (hd : Poly u d) (hD : Poly u D) (hdD : ∀ i, d i ≤ D i)
    (hp : ∀ i, (p i).Bounds (low i) (high i) (l i) (cost i) (d i) (D i))
    (hunit : DRuns S u v (fun _ => 0) (fun _ => 0)
      (fun i => ((F i).unit (x i)).mat))
    (hy : Format u (fun i => ((F i).X (y i)).seq.toShape))
    (hs : ∀ {J : Type w} (t : J → I) {a b : ∀ j, α (t j)}
      (e : ∀ j, E (t j) (a j) (b j)), (∀ j, (p (t j)).Uses (e j)) →
      DRuns S (fun j => u (t j)) (fun j => v (t j))
        (fun j => low _ (e j)) (fun j => high _ (e j))
        (fun j => ((F _).step (e j)).mat)) :
    DRuns S u v d D (fun i => ((p i).eval (F i)).mat) := by
  refine DRuns.multiset_sum p (fun i z => Expr.sign z.1 (z.2.eval (F i)))
    hunit.source hy hd hD hdD (count_moderate hl fun i => (hp i).card) ?_
  intro J t z hz
  have hw (j) := (hp (t j)).all _ (hz j)
  apply DRuns.sign
  refine (DRuns.word (fun j => F (t j)) (fun j => low (t j)) (fun j => high (t j))
    (fun j => (z j).2) ?_ (hc.comp t) (fun j => (hw j).neg)
    (hunit.reindex t) ?_).widen (hd.comp t) (hD.comp t) (fun j => (hw j).lo) (fun j => (hw j).hi)
  · exact (hl.comp t).of_le' fun j => by rw [Nat.abs_cast]; exact_mod_cast (hw j).length
  · exact fun s _ _ e he => hs (fun k => t (s k)) e fun k => ⟨_, hz _, he k⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
