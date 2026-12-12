import OAI.CategoryTheory.GroupoidCoefficients.Coproducts

/-!
Coproducts indexed by vertices and edges allow separate restriction and reindexing of the two
families of factors.
-/

/-! Two-sorted coproducts. Partial support, disjoint partitions, and isolating a single
vertex-edge pair. Used before taking the differential. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct
open _root_.CategoryTheory Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG SuperAlgebra

variable {I J : Type} {Q H A B C : SuperAlgebra}

abbrev vertexEdgeFamily (I J : Type) (Q H : SuperAlgebra) : I ⊕ J → SuperAlgebra :=
  Sum.elim (fun _ => Q) (fun _ => H)

def legs (f : I → (Q ⟶ A)) (g : J → (H ⟶ A)) :
    ∀ t, vertexEdgeFamily I J Q H t ⟶ A
  | .inl i => f i
  | .inr j => g j

structure VertexEdgeFactors (I J : Type) (Q H A : SuperAlgebra) where
  vertexInclusion : I → (Q ⟶ A)
  edgeInclusion : J → (H ⟶ A)
  coproductData : CoproductData (vertexEdgeFamily I J Q H) A (legs vertexInclusion edgeInclusion)

namespace VertexEdgeFactors

variable (L : VertexEdgeFactors I J Q H A)

def lift (f : I → (Q ⟶ B)) (g : J → (H ⟶ B)) : A ⟶ B :=
  L.coproductData.lift (legs f g)

theorem lift_vertexInclusion (f : I → (Q ⟶ B)) (g : J → (H ⟶ B)) i x :
    L.lift f g (L.vertexInclusion i x) = f i x :=
  L.coproductData.lift_gen (legs f g) (.inl i) x

theorem lift_edgeInclusion (f : I → (Q ⟶ B)) (g : J → (H ⟶ B)) j x :
    L.lift f g (L.edgeInclusion j x) = g j x :=
  L.coproductData.lift_gen (legs f g) (.inr j) x

theorem regular_vertexInclusion (i) : (L.vertexInclusion i).Regular :=
  L.coproductData.regular (.inl i)

theorem regular_edgeInclusion (j) : (L.edgeInclusion j).Regular := L.coproductData.regular (.inr j)

theorem induction (a : A) {motive : A → Prop}
    (dot : ∀ i x, motive (L.vertexInclusion i x))
    (rope : ∀ j x, motive (L.edgeInclusion j x))
    (scalar : ∀ c, motive (algebraMap ℂ A c))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (mul : ∀ x y, motive x → motive y → motive (x*y)) :
    motive a := by
  refine L.coproductData.induction a ?_ scalar add mul
  rintro (i|j)
  · exact dot i
  · exact rope j

theorem ext {f g : A ⟶ B}
    (dot : ∀ i x, f (L.vertexInclusion i x) = g (L.vertexInclusion i x))
    (rope : ∀ j x, f (L.edgeInclusion j x) = g (L.edgeInclusion j x)) :
    f = g := by
  apply L.coproductData.ext_apply
  rintro (i|j)
  · exact dot i
  · exact rope j

def block (S : Set I) (T : Set J) : Subalgebra ℂ A :=
  Algebra.adjoin ℂ ((⋃ i ∈ S, Set.range (L.vertexInclusion i)) ∪
    (⋃ j ∈ T, Set.range (L.edgeInclusion j)))

variable {S : Set I} {T : Set J}

theorem vertexInclusion_mem {i} (hi : i ∈ S) (x) : L.vertexInclusion i x ∈ L.block S T :=
  Algebra.subset_adjoin (.inl (Set.mem_iUnion₂.mpr ⟨i, hi, x, rfl⟩))

theorem edgeInclusion_mem {j} (hj : j ∈ T) (x) : L.edgeInclusion j x ∈ L.block S T :=
  Algebra.subset_adjoin (.inr (Set.mem_iUnion₂.mpr ⟨j, hj, x, rfl⟩))

theorem block_induction {a} (ha : a ∈ L.block S T) {motive : A → Prop}
    (dot : ∀ i ∈ S, ∀ x, motive (L.vertexInclusion i x))
    (rope : ∀ j ∈ T, ∀ x, motive (L.edgeInclusion j x))
    (scalar : ∀ c, motive (algebraMap ℂ A c))
    (add : ∀ x y, x ∈ L.block S T → y ∈ L.block S T →
      motive x → motive y → motive (x+y))
    (mul : ∀ x y, x ∈ L.block S T → y ∈ L.block S T →
      motive x → motive y → motive (x*y)) :
    motive a := by
  refine Algebra.adjoin_induction ?_ scalar add mul ha
  rintro a (hx | hx)
  · obtain ⟨i, h, x, rfl⟩ := Set.mem_iUnion₂.mp hx
    exact dot i h x
  · obtain ⟨j, h, x, rfl⟩ := Set.mem_iUnion₂.mp hx
    exact rope j h x

theorem block_le {W : Subalgebra ℂ A}
    (dot : ∀ i ∈ S, ∀ x, L.vertexInclusion i x ∈ W)
    (rope : ∀ j ∈ T, ∀ x, L.edgeInclusion j x ∈ W) :
    L.block S T ≤ W :=
  fun _ ha => L.block_induction ha dot rope W.algebraMap_mem
    (fun _ _ _ _ => W.add_mem) (fun _ _ _ _ => W.mul_mem)

theorem block_mono {S' T'} (hs : S ⊆ S') (ht : T ⊆ T') :
    L.block S T ≤ L.block S' T' :=
  L.block_le (fun _ hi => L.vertexInclusion_mem (hs hi)) (fun _ hj => L.edgeInclusion_mem (ht hj))

theorem block_grade (S T) : (scale A.L).Stable (L.block S T).toSubmodule := by
  intro z a ha
  let W := (L.block S T)
  change A.auto z a ∈ W
  exact L.block_le (W := W.comap (A.auto z).alg)
    (fun i hi x => by
      show scale A.L z (L.vertexInclusion i x) ∈ W
      rw [← (L.regular_vertexInclusion i).scale]
      exact L.vertexInclusion_mem hi _)
    (fun j hj x => by
      show scale A.L z (L.edgeInclusion j x) ∈ W
      rw [← (L.regular_edgeInclusion j).scale]
      exact L.edgeInclusion_mem hj _) ha

/-- Additive generation after adjoining a single factor. -/
private theorem insert_induction {a} (ha : a ∈ L.block S T) {motive : A → Prop}
    (f : B ⟶ A) (W : Subalgebra ℂ A)
    (dot : ∀ i ∈ S, Set.range (L.vertexInclusion i) ⊆ Set.range f ∨ ∀ x, L.vertexInclusion i x ∈ W)
    (rope : ∀ j ∈ T, Set.range (L.edgeInclusion j) ⊆ Set.range f ∨ ∀ x, L.edgeInclusion j x ∈ W)
    (atom : ∀ x y, y ∈ W → motive (f x * y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) :
    motive a := by
  let close (p : A → Prop) :=
    (∀ x y, p x → p y → p (x+y)) ∧ (∀ x y, y ∈ W → p (f x * y))
  let left (a : A) := ∀ p, close p → close (fun x => p (a * x))
  suffices left a by
    simpa using (this motive ⟨add, atom⟩).2 1 1 W.one_mem
  have ok {a : A} (h : ∀ p, close p → ∀ x y, y ∈ W → p (a * (f x * y))) : left a :=
    fun p hp => ⟨fun x y hx hy => by dsimp only; rw [mul_add]; exact hp.1 _ _ hx hy, h p hp⟩
  have join (a b) (ha : left a) (hb : left b) : left (a+b) :=
    ok (fun p hp x y hy => by
      rw [add_mul]
      exact hp.1 _ _ ((ha p hp).2 x y hy) ((hb p hp).2 x y hy))
  have gen (X : SuperAlgebra) (u : X ⟶ A)
      (h : Set.range u ⊆ Set.range f ∨ ∀ x, u x ∈ W) (x : X) :
      left (u x) := by
    rcases h with h|h
    · obtain ⟨b, e⟩ := h ⟨x, rfl⟩
      rw [← e]
      refine ok (fun p hp x y hy => ?_)
      rw [← mul_assoc, ← map_mul]
      exact hp.2 _ _ hy
    · induction x using X.L.induction with
      | A _ _ hx hy => rw [map_add]; exact join _ _ hx hy
      | H i v hv =>
        refine ok (fun p hp x y hy => ?_)
        rw [← mul_assoc, show u v * f x = scale A.L (signElement i) (f x) * u v from
          u.even.gradedComm A.super hv (f x), ← f.commutes_parity, mul_assoc]
        exact hp.2 _ _ (W.mul_mem (h v) hy)
  refine L.block_induction ha (fun i hi => gen _ _ (dot i hi))
    (fun j hj => gen _ _ (rope j hj)) ?_ (fun x y _ _ => join x y) ?_
  · refine fun c => ok (fun p hp x y hy => ?_)
    rw [← mul_assoc, ← (AlgHomClass.commutes f c), ← map_mul]
    exact hp.2 _ _ hy
  · intro a b _ _ ha hb p hp
    have h := hb _ (ha p hp)
    simpa only [← mul_assoc] using h

theorem vertexInclusion_induction {i a} (ha : a ∈ L.block (insert i S) T) {motive : A → Prop}
    (atom : ∀ q y, y ∈ L.block S T → motive (L.vertexInclusion i q * y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) :
    motive a := by
  refine L.insert_induction ha _ _ ?_ ?_ atom add
  · rintro _ (rfl|h)
    · exact .inl le_rfl
    · exact .inr (L.vertexInclusion_mem h)
  · exact fun _ h => .inr (L.edgeInclusion_mem h)

theorem edgeInclusion_induction {j a} (ha : a ∈ L.block S (insert j T)) {motive : A → Prop}
    (atom : ∀ h y, y ∈ L.block S T → motive (L.edgeInclusion j h * y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) :
    motive a := by
  refine L.insert_induction ha _ _ ?_ ?_ atom add
  · exact fun _ h => .inr (L.vertexInclusion_mem h)
  · rintro _ (rfl|h)
    · exact .inl le_rfl
    · exact .inr (L.edgeInclusion_mem h)

def splitPair (i : I) (j : J) : A ⟶ signedTensor Q (signedTensor H A) :=
  L.lift
    (fun k => if k = i then left _ _ else L.vertexInclusion k ≫ right _ _ ≫ right _ _)
    (fun k => if k = j then left _ _ ≫ right _ _ else L.edgeInclusion k ≫ right _ _ ≫ right _ _)

theorem splitPair_block {i j} (hi : i ∉ S) (hj : j ∉ T) (q h)
    {a} (ha : a ∈ L.block S T) :
    L.splitPair i j (L.vertexInclusion i q * (L.edgeInclusion j h * a)) =
      tmul Q (signedTensor H A) q (tmul H A h a) := by
  have e : L.splitPair i j a = (right H A ≫ right Q _) a := by
    refine L.block_induction ha (motive := fun a => L.splitPair i j a = (right H A ≫ right Q _) a)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk x
      rw [splitPair, lift_vertexInclusion, ite_eq_right (show k ≠ i by rintro rfl; exact hi hk)]
      rfl
    · intro k hk x
      rw [splitPair, lift_edgeInclusion, ite_eq_right (show k ≠ j by rintro rfl; exact hj hk)]
      rfl
    · intro c; rw [AlgHomClass.commutes, AlgHomClass.commutes]
    · intros; rw [map_add, map_add]; congr
    · intros; rw [map_mul, map_mul]; congr
  rw [map_mul, map_mul, e, splitPair, lift_vertexInclusion, lift_edgeInclusion,
    ite_eq_left rfl, ite_eq_left rfl, SuperAlgebra.comp_apply, SuperAlgebra.comp_apply, ← map_mul, left_right, left_right]

/-- Extend an arbitrary bilinear operation on a pair, to a linear operator that leaves all other
generators alone. -/
def twin (i : I) (j : J) (b : Q →ₗ[ℂ] H →ₗ[ℂ] A) : A →ₗ[ℂ] A :=
  TensorProduct.lift (LinearMap.mul ℂ A) ∘ₗ
    (TensorProduct.lift b).rTensor A ∘ₗ
    (TensorProduct.assoc ℂ Q H A).symm.toLinearMap ∘ₗ
    LinearMap.lTensor Q (toTensor H A).toLinearMap ∘ₗ
    (toTensor Q _).toLinearMap ∘ₗ (L.splitPair i j).lin

theorem twin_apply {i j} (hi : i ∉ S) (hj : j ∉ T) (b : Q →ₗ[ℂ] H →ₗ[ℂ] A) (q h)
    {a} (ha : a ∈ L.block S T) :
    L.twin i j b (L.vertexInclusion i q * (L.edgeInclusion j h * a)) = b q h * a := by
  simp only [twin, LinearMap.comp_apply, Hom.lin_apply, LinearEquiv.coe_coe]
  rw [L.splitPair_block hi hj _ _ ha, toTensor_tmul, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, toTensor_tmul, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  rfl

/-! Maps induced by wiring of generators. -/

variable {I' J' : Type}

def reindex (M : VertexEdgeFactors I' J' Q H B) (d : I → I') (r : J → J') : A ⟶ B :=
  L.lift (M.vertexInclusion ∘ d) (M.edgeInclusion ∘ r)

section
variable (M : VertexEdgeFactors I' J' Q H B) (d : I → I') (r : J → J')

theorem reindex_vertexInclusion (i x) :
    L.reindex M d r (L.vertexInclusion i x) = M.vertexInclusion (d i) x :=
  L.lift_vertexInclusion (M.vertexInclusion ∘ d) (M.edgeInclusion ∘ r) i x

theorem reindex_edgeInclusion (j x) :
    L.reindex M d r (L.edgeInclusion j x) = M.edgeInclusion (r j) x :=
  L.lift_edgeInclusion (M.vertexInclusion ∘ d) (M.edgeInclusion ∘ r) j x

theorem reindex_range :
    (L.reindex M d r).alg.range = M.block (Set.range d) (Set.range r) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change L.reindex M d r x ∈ _
    induction x using L.induction with
    | dot => rw [reindex_vertexInclusion]; exact M.vertexInclusion_mem (S:=Set.range d) (T:=Set.range r) ⟨_,rfl⟩ _
    | rope => rw [reindex_edgeInclusion]; exact M.edgeInclusion_mem (S:=Set.range d) (T:=Set.range r) ⟨_,rfl⟩ _
    | scalar => rw [AlgHomClass.commutes]; exact Subalgebra.algebraMap_mem ..
    | add => rw [map_add]; exact Subalgebra.add_mem _ ‹_› ‹_›
    | mul => rw [map_mul]; exact Subalgebra.mul_mem _ ‹_› ‹_›
  · refine M.block_le ?_ ?_
    · rintro _ ⟨i, rfl⟩ x; exact ⟨_, L.reindex_vertexInclusion M d r i x⟩
    · rintro _ ⟨j, rfl⟩ x; exact ⟨_, L.reindex_edgeInclusion M d r j x⟩

theorem reindex_injective (hd : Injective d) (hr : Injective r)
    (hB : Injective (algebraMap ℂ B)) :
    Injective (L.reindex M d r) := by
  let f := Function.extend d (fun i => L.vertexInclusion i ≫ left A B)
    (fun i => M.vertexInclusion i ≫ right A B)
  let g := Function.extend r (fun j => L.edgeInclusion j ≫ left A B)
    (fun j => M.edgeInclusion j ≫ right A B)
  have e : L.reindex M d r ≫ M.lift f g = left A B := by
    refine L.ext ?_ ?_
    · intro i x
      rw [SuperAlgebra.comp_apply, reindex_vertexInclusion, lift_vertexInclusion]
      unfold f; rw [hd.extend_apply]; rfl
    · intro j x
      rw [SuperAlgebra.comp_apply, reindex_edgeInclusion, lift_edgeInclusion]
      unfold g; rw [hr.extend_apply]; rfl
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℂ B).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hB)
  have h : l 1 = 1 := by
    simpa using DFunLike.congr_fun hl 1
  apply LeftInverse.injective (g := fun t =>
    TensorProduct.rid ℂ A (l.lTensor A (toTensor A B (M.lift f g t))))
  intro a
  dsimp only
  rw [← SuperAlgebra.comp_apply, e, left_apply, toTensor_tmul, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, h, one_smul]

theorem reindex_comp {I'' J'' : Type} (R : VertexEdgeFactors I'' J'' Q H C)
    (d' : I' → I'') (r' : J' → J'') :
    L.reindex M d r ≫ M.reindex R d' r' =
      L.reindex R (d' ∘ d) (r' ∘ r) :=
  L.ext (by intros; rw [SuperAlgebra.comp_apply, reindex_vertexInclusion, reindex_vertexInclusion, reindex_vertexInclusion]; rfl)
    (by intros; rw [SuperAlgebra.comp_apply, reindex_edgeInclusion, reindex_edgeInclusion, reindex_edgeInclusion]; rfl)

end

private theorem combine {I J K Z : Type} {d : I → K} {r : J → K}
    (h : Bijective (Sum.elim d r)) (f : I → Z) (g : J → Z) :
    ∃ u : K → Z, (∀ i, u (d i) = f i) ∧ (∀ j, u (r j) = g j) :=
  ⟨Sum.elim f g ∘ (Equiv.ofBijective _ h).symm,
    fun i => congrArg (Sum.elim f g) ((Equiv.ofBijective _ h).symm_apply_apply (.inl i)),
    fun j => congrArg (Sum.elim f g) ((Equiv.ofBijective _ h).symm_apply_apply (.inr j))⟩

theorem mapFactors_tensor {I'' J'' : Type} (M : VertexEdgeFactors I' J' Q H B)
    (R : VertexEdgeFactors I'' J'' Q H C)
    {d : I → I''} {r : J → J''}
    {d' : I' → I''} {r' : J' → J''}
    (hd : Bijective (Sum.elim d d')) (hr : Bijective (Sum.elim r r')) :
    Bijective (pair (L.reindex R d r) (M.reindex R d' r')) := by
  obtain ⟨f, f₁, f₂⟩ := combine hd (fun i => L.vertexInclusion i ≫ left A B)
    (fun i => M.vertexInclusion i ≫ right A B)
  obtain ⟨g, g₁, g₂⟩ := combine hr (fun j => L.edgeInclusion j ≫ left A B)
    (fun j => M.edgeInclusion j ≫ right A B)
  rw [← SuperAlgebra.isIso_iff_bijective]
  refine ⟨R.lift f g, ?_, ?_⟩
  · apply signedTensor_ext
    · rw [← Category.assoc, left_pair, Category.comp_id]
      refine L.ext ?_ ?_ <;> intros <;>
        simp only [SuperAlgebra.comp_apply, reindex_vertexInclusion, lift_vertexInclusion,
            reindex_edgeInclusion, lift_edgeInclusion, f₁, g₁]
    · rw [← Category.assoc, right_pair, Category.comp_id]
      refine M.ext ?_ ?_ <;> intros <;>
        simp only [SuperAlgebra.comp_apply, reindex_vertexInclusion, lift_vertexInclusion,
            reindex_edgeInclusion, lift_edgeInclusion, f₂, g₂]
  · refine R.ext ?_ ?_
    · intro i x
      rw [SuperAlgebra.id_apply, SuperAlgebra.comp_apply, lift_vertexInclusion]
      obtain ⟨i|i,rfl⟩ := hd.surjective i
      · rw [Sum.elim_inl, f₁, ← SuperAlgebra.comp_apply, Category.assoc, left_pair,
          SuperAlgebra.comp_apply, reindex_vertexInclusion]
      · rw [Sum.elim_inr, f₂, ← SuperAlgebra.comp_apply, Category.assoc, right_pair,
          SuperAlgebra.comp_apply, reindex_vertexInclusion]
    · intro j x
      rw [SuperAlgebra.id_apply, SuperAlgebra.comp_apply, lift_edgeInclusion]
      obtain ⟨j|j,rfl⟩ := hr.surjective j
      · rw [Sum.elim_inl, g₁, ← SuperAlgebra.comp_apply, Category.assoc, left_pair,
          SuperAlgebra.comp_apply, reindex_edgeInclusion]
      · rw [Sum.elim_inr, g₂, ← SuperAlgebra.comp_apply, Category.assoc, right_pair,
          SuperAlgebra.comp_apply, reindex_edgeInclusion]

include L in
theorem scalar_bijective [IsEmpty I] [IsEmpty J] :
    Bijective (algebraMap ℂ A) :=
  L.coproductData.scalar_bijective

abbrev freeProduct (I J : Type) (Q H : SuperAlgebra) := coproduct (vertexEdgeFamily I J Q H)

def free (I J : Type) (Q H : SuperAlgebra) :
    VertexEdgeFactors I J Q H (freeProduct I J Q H) where
  vertexInclusion i := inj (vertexEdgeFamily I J Q H) (.inl i)
  edgeInclusion j := inj (vertexEdgeFamily I J Q H) (.inr j)
  coproductData := by
    let Z := vertexEdgeFamily I J Q H
    have e : legs (fun i => inj Z (.inl i)) (fun j => inj Z (.inr j)) =
        inj Z := by funext t; cases t <;> rfl
    rw [e]
    exact SuperAlgebra.coproductData _

end VertexEdgeFactors

end

end OAI.CategoryTheory.GroupoidCoefficients
