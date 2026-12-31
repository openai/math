module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Elementary
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! # Working componentwise (even for total spaces over nonnoetherian bases) -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace Fall

open NumberTheory.Langlands
open AG Space _root_.CategoryTheory Function

variable {X Y : Spc}

/-- A morphism whose image meets every nonempty closed subset.
For example the special fiber of a proper morphism over a local base. -/
def Sees (f : Y ⟶ X) : Prop :=
  ∀ s : Set X.Pt, IsClosed s → s.Nonempty → ∃ y, ptMap f y ∈ s

lemma Sees.base {T W : Spc} {f : Y ⟶ X} {u : W ⟶ T} {a : X ⟶ T} {b : Y ⟶ W}
    (h : Sees u) (ha : IsClosedMap (ptMap a)) (sq : IsPullback f b a u) :
    Sees f := by
  intro s hs ne
  obtain ⟨w, x, hx, e⟩ := h _ (ha s hs) (ne.image _)
  have : x ∈ Set.range (ptMap f) := by
    rw [sq.range_ptMap]
    exact ⟨w, e.symm⟩
  obtain ⟨y, rfl⟩ := this
  exact ⟨y, hx⟩

lemma Sees.finite {f : Y ⟶ X} (h : Sees f)
    [Finite (ConnectedComponents Y.Pt)] : Finite (ConnectedComponents X.Pt) := by
  apply Finite.of_surjective (continuous_ptMap f).connectedComponentsMap
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, hy⟩ := h _ isClosed_connectedComponent ⟨x, mem_connectedComponent⟩
  exact ⟨.mk y, ConnectedComponents.coe_eq_coe'.mpr hy⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {Z : Spc}

abbrev H (ℓ : ℕ) [Fact ℓ.Prime] := RAdic.alg etale ℓ
abbrev pull (ℓ : ℕ) [Fact ℓ.Prime] (f : X ⟶ Y) : (H ℓ Y).Hom (H ℓ X) :=
  RAdic.pull etale ℓ f

lemma pull_pull (f : X ⟶ Y) (g : Y ⟶ Z) {i} (x) :
    pull ℓ f i (pull ℓ g i x) = pull ℓ (f ≫ g) i x := by
  unfold pull
  rw [RAdic.pull_comp]
  rfl

/-- Check the pullback isomorphism on connected components. -/
lemma glue [Concrete] [Finite (ConnectedComponents X.Pt)] (f : Y ⟶ X) (n)
    (h : ∀ {W V : Spc} {i : W ⟶ X} {j : V ⟶ Y} {g : V ⟶ W},
      OpenImm i → ClosedImm i → ConnectedSpace W.Pt →
      IsPullback g j i f → Bijective (pull ℓ g n)) :
    Bijective (pull ℓ f n) := by
  -- component decomposition as in HTheory.Geo.GeoSmooth, here for
  -- arbitrary spaces rather than smooth proper over field.
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents X.Pt)
  have : T1Space (ConnectedComponents X.Pt) := by
    constructor
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [ConnectedComponents.isQuotientMap_coe.isClosed_preimage.symm,
      connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  let u (i : Fin m) := ConnectedComponents.mk ⁻¹' {e.symm i}
  have ou i : IsClopen (u i) :=
    ⟨(isClosed_discrete _).preimage ConnectedComponents.continuous_coe,
     (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  let a i := (X.onSet (u i)).ι
  have r i : Set.range (ptMap (a i)) = u i := range_ptMap_onSet _
  have op i : OpenImm (a i) := openImm_onSet (ou i).isOpen
  have cl i : ClosedImm (a i) :=
    (op i).immersion.closedImm (by rw [r]; exact (ou i).isClosed)
  have sep :
      Pairwise (fun i j => Disjoint (Set.range (ptMap (a i))) (Set.range (ptMap (a j)))) := by
    intro i j hij
    rw [r, r]
    exact Set.disjoint_left.mpr fun _ hi hj =>
      hij (e.symm.injective (Eq.trans (Eq.symm hi) hj))
  have cover (x) : ∃ i, x ∈ Set.range (ptMap (a i)) := by
    refine ⟨e (ConnectedComponents.mk x), ?_⟩
    rw [r]
    exact (e.symm_apply_apply _).symm
  have conn i : ConnectedSpace (X.onSet (u i)).space.Pt := by
    obtain ⟨x, ex⟩ := ConnectedComponents.surjective_coe (e.symm i)
    have c : _root_.IsConnected (Set.range (ptMap (a i))) := by
      rw [r]
      unfold u
      rw [← ex, connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    refine connectedSpace_iff_univ.mpr ?_
    simpa using c.preimage_of_isOpenMap (op i).pt.injective (op i).pt.isOpenMap subset_rfl
  let b i := pb.snd (a i) f
  let g i := pb.fst (a i) f
  have sq i : IsPullback (g i) (b i) (a i) f := pb.isPullback ..
  have va : Bijective (fun x i => pull ℓ (a i) n x) :=
    RAdic.pieces ℓ a op sep cover n
  have vb : Bijective (fun x i => pull ℓ (b i) n x) := by
    refine RAdic.pieces ℓ b (fun i => (op i).base (sq i)) ?_ ?_ n
    · intro i j hij
      rw [(sq i).flip.range_ptMap, (sq j).flip.range_ptMap]
      exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (sep hij) hx hy
    · intro y
      obtain ⟨i, hi⟩ := cover (ptMap f y)
      refine ⟨i, ?_⟩
      rw [(sq i).flip.range_ptMap]
      exact hi
  let c i := Equiv.ofBijective _ (h (op i) (cl i) (conn i) (sq i))
  rw [← vb.of_comp_iff']
  convert (Equiv.piCongrRight c).bijective.comp va using 1
  funext x i
  change pull ℓ (b i) n (pull ℓ f n x) = pull ℓ (g i) n (pull ℓ (a i) n x)
  rw [pull_pull, pull_pull, (sq i).w]

end Fall
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
